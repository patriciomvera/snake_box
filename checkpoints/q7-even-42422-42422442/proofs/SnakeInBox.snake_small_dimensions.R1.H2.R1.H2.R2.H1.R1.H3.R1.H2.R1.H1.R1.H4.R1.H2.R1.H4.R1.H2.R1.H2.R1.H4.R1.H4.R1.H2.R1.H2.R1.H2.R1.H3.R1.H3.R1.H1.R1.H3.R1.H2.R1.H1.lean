import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s33395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 127557845188696) (lf 57349)) (node (lf 1351717) (lf 95668450738216) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 963864888726962220) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345441489) (lf 972886381565771846) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13356032135) (lf 3522881) (lf 1153051258119880742) (lf 13356032135)) (node (lf 130303739125925) (lf 963880277192015939) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 8855247890182446678046) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 8560262102494514708488) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 3228023) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 6641611572038928285712) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513271052884049936) (lf 7084369473998944649260) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1657386792662171728) (lf 7674674275065304383502) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 47830836387863) (lf 117660831105048) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542185) (lf 900814488306286616) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 8855392018564662329398) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001689) (lf 91270471270436) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1597575) (lf 3359007) (lf 17181884534) (lf 1597575)) (node (lf 8412526040113556504708) (lf 963864884029186092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901296) (lf 1080962877085319220) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876163) (lf 101164197019656) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209028) (lf 3211601) (lf 972891880533196880) (lf 79791760605869320014209028)) (node (lf 25841409253391) (lf 711647907975200784) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 7896161313535881281566) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388489) (lf 108861046964236) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361882121) (lf 13087506467) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 7379562399781945344016) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206673) (lf 6715425586424339398702) (lf 15101206673) (lf 15101206673)) (node (lf 141303419314353) (lf 127553281785876) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 963870386419851398) (lf 107214464581684) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516147) (lf 963869282075574296) (lf 516147) (lf 516147)) (node (lf 48933972287513) (lf 8855392028460266979400) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153056760913526968) (lf 114360350015526) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 7305793448880598712356) (lf 4630683653)) (node (lf 22542605918217) (lf 864790088998453300) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369576645) (lf 963886878959517780) (lf 15369576645) (lf 15369576645)) (node (lf 7315693637) (lf 1153011673687425032) (lf 7315693637) (lf 7315693637))) (node (node (lf 1206973497100812292) (lf 3318163) (lf 1153055657374416952) (lf 1206973497100812292)) (node (lf 131403384971407) (lf 819740903752515600) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 900818886352863272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429734148749317144620) (lf 7674674273965792755724) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 936845489248256136) (lf 963849490866135056) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 30239992635415) (lf 94568469331992) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632900) (lf 7822320302841473335342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564565) (lf 7674737328758622568468) (lf 7852564565) (lf 7852564565))) (node (node (lf 253979) (lf 123156242333792) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 1080973869248479256) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 747682760227078164) (lf 761931) (lf 761931)) (node (lf 140753999085758) (lf 16510222454) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4764803079) (lf 3473719) (lf 1153051257985663012) (lf 4764803079)) (node (lf 15772000427) (lf 963877534855512118) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 7084324430306089467934) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 7969822176946659196936) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 3342697) (lf 8560262136579375169606) (lf 11610988677)) (node (lf 864788446912544912) (lf 8855148803294062952464) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 129757137633420) (lf 1080980466318344232) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194343) (lf 118756785979406) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136283283) (lf 94562496643096) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418967) (lf 900806791724777496) (lf 135801968418967) (lf 135801968418967)) (node (lf 9002984002601856041108) (lf 8855301945472603127860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023667) (lf 792723704437309462) (lf 2023667) (lf 2023667))) (node (node (lf 10551960965571011592206) (lf 878301993499017246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 1008893188419354654) (lf 4362592287) (lf 4362592287)) (node (lf 1810645) (lf 14496784472) (lf 1810645) (lf 1810645)) (node (lf 3195139) (lf 134153572876356) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3244303) (lf 17181638744) (lf 548871)) (node (lf 88255274414894044227608610) (lf 109962102112296) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223011896) (lf 864786796436258862) (lf 175926223011896) (lf 175926223011896)) (node (lf 140752589652176) (lf 78074452492296) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 22541129293831) (lf 3227973) (lf 1062950678941237304) (lf 22541129293831)) (node (lf 103915728511117) (lf 1080973869248479299) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745221) (lf 7896026205547059920926) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1153055654153191432) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3342711) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 7895990169053459496976) (lf 31339638464533) (lf 31339638464533)) (node (lf 1974481) (lf 7822284272944942678060) (lf 1974481) (lf 1974481)) (node (lf 141303419363565) (lf 1153029266276384782) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84023517546408279781031942) (lf 131948912074776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11511025036863824265240) (lf 1080958476085461016) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108004270019068054) (lf 7822320312737077985344) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577667257) (lf 108862657576996) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1335443) (lf 3490079) (lf 7969741127546529169444) (lf 1335443)) (node (lf 56628540203047) (lf 819750794189783086) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 963870386285101110) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 118756383326216) (lf 1892515) (lf 1892515))) (node (node (lf 900799099506311300) (lf 3539285) (lf 140751985311832) (lf 900799099506311300)) (node (lf 11142328842320922066958) (lf 810727101253746704) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311039013061) (lf 8855401012569777553438) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 135249326424076) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 89620667826192) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 8855301925681393827856) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 8855247898978539700270) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107209818288) (lf 135249863294996) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48929945346069) (lf 105564056289344) (lf 48929945346069) (lf 48929945346069)) (node (lf 11584834534455200006170) (lf 900819985864507416) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12691792317210438467608) (lf 8265105231896812109908) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153055660596461752) (lf 130853024677926) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 8781532974780047196196) (lf 11074084997)) (node (lf 57727112241161) (lf 963869282075697204) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571875973) (lf 1080981568782991446) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 9002758780282980319240) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940491) (lf 3473761) (lf 1153030369411907652) (lf 9731940491)) (node (lf 8781505959783715651726) (lf 963856091828633616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1486246156182241290) (lf 1008906378532012072) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175177957) (lf 1153029266142167052) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422740499) (lf 1008885487811190800) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855654) (lf 105563585773592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 7896161322331974303790) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662517) (lf 101165136543766) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269899) (lf 131951865233475) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 1008923970718318616) (lf 499765) (lf 499765)) (node (lf 12765570287955020955674) (lf 972862741730230294) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2105585) (lf 114361557975096) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2617434119) (lf 3277113) (lf 972874287676063782) (lf 2617434119)) (node (lf 1417261) (lf 1080963977066709046) (lf 1417261) (lf 1417261)) (node (lf 14430036103) (lf 8264916051025648255006) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603766799) (lf 3244397) (lf 8560262142076933308496) (lf 25840603766799)) (node (lf 1080969475564880016) (lf 900799095143464976) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16040648847) (lf 6641611587432091074604) (lf 16040648847) (lf 16040648847)) (node (lf 1958123) (lf 17181032462) (lf 1958123) (lf 1958123))) (node (node (lf 117110136283269) (lf 98960543219736) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 1080950779503951896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 8855392017465150701620) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 8560027923010472411158) (lf 2023639) (lf 2023639))) (node (node (lf 855771350710796430) (lf 900806791724818462) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 100066027552808) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 2097179) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 118760544075846) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 17181769832) (lf 1106053)) (node (lf 99517413499013) (lf 123151745310760) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728441) (lf 1008901984512376878) (lf 141300197728441) (lf 141300197728441)) (node (lf 942183) (lf 7674512142180183867400) (lf 942183) (lf 942183))) (node (node (lf 40133852274697) (lf 3162439) (lf 891820490170613828) (lf 40133852274697)) (node (lf 130303739076749) (lf 1080980466318344259) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852041) (lf 7822284265248361283614) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807456308923179341512744) (lf 6051198665889813790732) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671480967) (lf 3375485) (lf 10671480967) (lf 10671480967)) (node (lf 93089501971846011145191444) (lf 7084360451406527102992) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027399313) (lf 7896107278036934131756) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074417) (lf 90169885884436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615985488007) (lf 107212988186654) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 900815587817930776) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 7896161332227578953792) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580633) (lf 129753378816036) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 872488965) (lf 3227941) (lf 972874287541846052) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 963865983540813870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 954868684588482624) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 134149546344456) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3490135) (lf 9002893914660080746552) (lf 1138699)) (node (lf 105015240155303) (lf 954842291477086224) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502109321) (lf 954857684640038952) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 7231862344203410636812) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559503) (lf 89619861667856) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002857884217955877012) (lf 7896161305839299887120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 7896026214343152943150) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 7231862348601457147924) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759285257) (lf 109961632350275) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 900825483422728216) (lf 1548443) (lf 1548443)) (node (lf 15101272279) (lf 10402988040) (lf 15101272279) (lf 15101272279)) (node (lf 208914994659388) (lf 13154779204) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 8560181053094384680996) (lf 13221601413)) (node (lf 57728185999369) (lf 1080962877555081268) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 864777994169024542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 891809492369981448) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720901) (lf 3162467) (lf 8560262135479863541828) (lf 86321394720901)) (node (lf 132503030849709) (lf 6420178585559972954128) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832771213) (lf 1008911876090232872) (lf 14832771213) (lf 14832771213)) (node (lf 1080994218402152620) (lf 6051207674188580175886) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013723795) (lf 10469531672) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 123155772080152) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237781) (lf 8855446057362144362542) (lf 121510599237781) (lf 121510599237781)) (node (lf 134705544077493) (lf 118757322850326) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 990878240020267148) (lf 774706001822973982) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 774706007795662878) (lf 12953559197) (lf 12953559197)) (node (lf 14765670554) (lf 1441947) (lf 14765670554) (lf 14765670554)) (node (lf 17248952513) (lf 130854232637496) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 8560118003799113007142) (lf 10134560903)) (node (lf 59926403915789) (lf 963875884313002048) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 7822203200455068467230) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 1153029265873731592) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448974183116652550) (lf 3285391) (lf 1153052360986968152) (lf 9961448974183116652550)) (node (lf 7717969971) (lf 6420241635954756255760) (lf 7717969971) (lf 7717969971)) (node (lf 15973613710) (lf 7895990184446622285868) (lf 15973613710) (lf 15973613710)) (node (lf 16040911023) (lf 7231862345302922264590) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087049461892) (lf 105557613084696) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 109955994943512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 7379562420672666271798) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 1153012774138593302) (lf 16577650871) (lf 16577650871))) (node (node (lf 303139) (lf 954849988058832926) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 123155772080168) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 972867689868099620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3482023) (lf 17181491270) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 135255903092846) (lf 1597573)) (node (lf 810742502000967812) (lf 864785690951942188) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9445602264933595545776) (lf 900818891990171700) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106994141370981130044981282) (lf 1153003977105915912) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760533807327459983364) (lf 3293511) (lf 140750643134532) (lf 79791760533807327459983364)) (node (lf 8707709976289488486540) (lf 1080981565829988419) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125765) (lf 7822320294045380313118) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175145191) (lf 91268860657676) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 7084369458605781860368) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 8855392013067104190508) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856689) (lf 107762072190996) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 819742003734659206) (lf 95668451639342) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516157) (lf 1080959575597105176) (lf 516157) (lf 516157)) (node (lf 53332287348761) (lf 8855401031261475225664) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248886969) (lf 17181212708) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 7969822192339821985828) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1008913530592428078) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940559313576148996) (lf 954873082634993736) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 792723703497785352) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3359067) (lf 1153035866164822072) (lf 11476787339)) (node (lf 131404458762415) (lf 711654512695427088) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035209) (lf 819750793317302312) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 9076536751577721241612) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559497) (lf 878301992559493136) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638441930791) (lf 8855401004873196158992) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327403610181) (lf 7822284274044454305838) (lf 64327403610181) (lf 64327403610181)) (node (lf 1108019665060905138) (lf 7674674278363839266836) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10330428896601853558792) (lf 116561320050772) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466539) (lf 1080969471201902616) (lf 1466539) (lf 1466539)) (node (lf 15101272265) (lf 96767426281486) (lf 15101272265) (lf 15101272265)) (node (lf 17249001663) (lf 15570698344) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1105927) (lf 3424565) (lf 1153040262869221412) (lf 1105927)) (node (lf 7181033515) (lf 900827140072210486) (lf 7181033515) (lf 7181033515)) (node (lf 12027736542807803314182) (lf 1008893184392364062) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 140749300629512) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537279629) (lf 3211625) (lf 1153055658179723332) (lf 10537279629)) (node (lf 106114751766673) (lf 7379409277394614468624) (lf 106114751766673) (lf 106114751766673)) (node (lf 129757137731780) (lf 1008916274136809512) (lf 129757137731780) (lf 129757137731780)) (node (lf 1648378493627318318) (lf 101164599672846) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 46732801155093) (lf 10939072536) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 783713199668314136) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 8855256909476329340980) (lf 134704470204565) (lf 134704470204565)) (node (lf 1684411689229664310) (lf 134150485868566) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 1302559) (lf 810734798842003486) (lf 1302559) (lf 1302559)) (node (lf 864795044384964764) (lf 864778000343236638) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 761941) (lf 13288128539) (lf 761941) (lf 761941)) (node (lf 17248821441) (lf 108864805060676) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 1153030367398641702) (lf 11208351879)) (node (lf 97318390292645) (lf 1008911876090257472) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 6715425577628246376478) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 9002902895471056437256) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387275) (lf 3539313) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 7379472327789397770256) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 7822230229749414133804) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946257) (lf 8707601871202370748430) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 17044108140563) (lf 109964249595928) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772813337) (lf 783720896249823256) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 7896107283534492270646) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896681) (lf 1153029266813255702) (lf 16577896681) (lf 16577896681))) (node (node (lf 1351843) (lf 1008893184392585246) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 819749700650844204) (lf 1564847) (lf 1564847)) (node (lf 1585320401323098192) (lf 101166881374235) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260681) (lf 130855843250256) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 129756868477016) (lf 90117)) (node (lf 29140078370853) (lf 98966985670696) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 1008900885000749100) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214430691536) (lf 1044943975603830854) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7305658333200028598407) (lf 3547567) (lf 1153055656166457382) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 963880284506996808) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933703852101) (lf 7084369466302363254814) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 1153040260990173192) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938927759) (lf 3252619) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864371) (lf 6715398548333900709904) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513271053890756624) (lf 8264961094718503436332) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1657386792662138960) (lf 7969822180245194080270) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47832447000599) (lf 123156241842200) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 954857684640038936) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 8265105215404137693238) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001657) (lf 11812503588) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1204363) (lf 3408159) (lf 792724804888477732) (lf 1204363)) (node (lf 1368103) (lf 1008900880973979692) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 864791194482769974) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 107761266884616) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499207) (lf 3244369) (lf 1044953872617767000) (lf 110510650499207)) (node (lf 61026049777679) (lf 79167521751056) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 8265096195010743402526) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 114358605185036) (lf 15638241481) (lf 15638241481))) (node (node (lf 1225023080250851340) (lf 89619861536784) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702591025301) (lf 7822284257551779889168) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948497) (lf 7084360467899201519662) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 129752305074196) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7896026205551422750854) (lf 100066498150454) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 1008905279020367896) (lf 516139) (lf 516139)) (node (lf 53332287234073) (lf 8265105225299742343240) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153056760913395896) (lf 118758396592166) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 7969876235535350530084) (lf 4630814725)) (node (lf 57727112241189) (lf 878307492533633076) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495621) (lf 1008922875233304660) (lf 13490495621) (lf 13490495621)) (node (lf 7315693605) (lf 792724803009429512) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 7674737355146901635140) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 864776900026302480) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 1008905279020367912) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177963) (lf 7969822179145682452492) (lf 16175177963) (lf 16175177963))) (node (node (lf 936845489248239752) (lf 963859940119330832) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 65424633258023) (lf 95667980976152) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 7896107279136445759534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 1153040261795479572) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286299) (lf 123155772080195) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 963886874261880856) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 96767426330644) (lf 761883) (lf 761883)) (node (lf 17181884606) (lf 2097328) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 1543626759) (lf 3506487) (lf 1153052357497307172) (lf 1543626759)) (node (lf 11745452171) (lf 1008906383028650038) (lf 11745452171) (lf 11745452171)) (node (lf 13490512007) (lf 7379472335485979164702) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 8560117987306438590472) (lf 7449944167) (lf 7449944167))) (node (node (lf 11611119757) (lf 3391851) (lf 1153040265150922822) (lf 11611119757)) (node (lf 1080969475564880044) (lf 783705503087001616) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040730823) (lf 1008923970718318632) (lf 16040730823) (lf 16040730823)) (node (lf 1974511) (lf 127552879132686) (lf 1974511) (lf 1974511))) (node (node (lf 99516339626117) (lf 107213926793240) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 954849988058529816) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834291348) (lf 8265042163909842763828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880279) (lf 6789140491931134230550) (lf 16577880279) (lf 16577880279))) (node (node (lf 10551960982613777399830) (lf 864780749256523806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 1080950782457413662) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 15570526312) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 135253084520516) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3326223) (lf 129757942218856) (lf 155659)) (node (lf 88255274378863047984037892) (lf 109955995164712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691389105) (lf 900815593455288366) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589619408) (lf 81372987424776) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 40133315338247) (lf 3260741) (lf 1071957878195994680) (lf 40133315338247)) (node (lf 130304812916909) (lf 963886874261880899) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933166948361) (lf 8264961087021922041886) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 78074720927756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671480971) (lf 3449251) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864357) (lf 8264925050528321617936) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712273) (lf 7896071249239915102252) (lf 1712273) (lf 1712273)) (node (lf 132507192107185) (lf 82473304375316) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615985488019) (lf 131954482479128) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511056563710617518104) (lf 810743593928343576) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1108004270018969750) (lf 7896107289032050409536) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17248985321) (lf 114360215797796) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1597587) (lf 3522847) (lf 8560036937906308562980) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 878301994572759086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 680003) (lf 1008906382558887990) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 127552476479496) (lf 1990891) (lf 1990891))) (node (node (lf 109960357789828) (lf 3359063) (lf 140753327489132) (lf 109960357789828)) (node (lf 11142328850567594852366) (lf 819734300642705424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035269) (lf 8855446048566051340318) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 17181016076) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015053) (lf 85771571191824) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424759972) (lf 7822320286348798918672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 7084369475098456277038) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464106941382832) (lf 17181081620) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 31337759301641) (lf 105563585798208) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 954863182198259736) (lf 1564861) (lf 1564861)) (node (lf 123709622509781) (lf 8855401042256591503444) (lf 123709622509781) (lf 123709622509781)) (node (lf 7852630109) (lf 135251071254566) (lf 7852630109) (lf 7852630109)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 9002893903664964468772) (lf 13221568645)) (node (lf 31338833158153) (lf 963877534721294388) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369674949) (lf 1080987066341130336) (lf 15369674949) (lf 15369674949)) (node (lf 15906709733) (lf 1153012773199069192) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049483) (lf 3490145) (lf 7969930296323065118788) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 1008892088102420496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832771269) (lf 1080963973643681832) (lf 14832771269) (lf 14832771269)) (node (lf 132507057823917) (lf 1153040261258608652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5570224147) (lf 1080953530431176720) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 109961632350232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530389) (lf 8265096203806836424750) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547861) (lf 107762206408726) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914386137229) (lf 131954482839664) (lf 103914386137229) (lf 103914386137229)) (node (lf 499757) (lf 1080981565829988376) (lf 499757) (lf 499757)) (node (lf 1810643) (lf 11007123492) (lf 1810643) (lf 1810643)) (node (lf 2105569) (lf 118759604551736) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 1044931881714122790) (lf 4764917767)) (node (lf 24741897609229) (lf 900825483422728227) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 6641611579735509680158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 7674728314962298044424) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750411) (lf 3309933) (lf 1153040265822011472) (lf 25840603750411)) (node (lf 1080969475564863632) (lf 963849490866176016) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15973613766) (lf 6715398563727063498796) (lf 15973613766) (lf 15973613766)) (node (lf 16040943791) (lf 6125057700878335901710) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733704834072708) (lf 107214463729688) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 98959536488472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 8265105214304626065460) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023607) (lf 8781388851895389683734) (lf 2023607) (lf 2023607))) (node (node (lf 87421510402190) (lf 900806791725080606) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953575599) (lf 109961632350248) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 2097307) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 127556637229126) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 134156257230956) (lf 1138821)) (node (lf 125906229502117) (lf 131952334995496) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728433) (lf 1080959578550435886) (lf 141300197728433) (lf 141300197728433)) (node (lf 843843) (lf 82472499068936) (lf 843843) (lf 843843))) (node (node (lf 40134926016521) (lf 3211591) (lf 936856486444400708) (lf 40134926016521)) (node (lf 6936768500368374268044) (lf 1008923975214694486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 7896071241543333707806) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 82472767504396) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11745222791) (lf 3391869) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 7896017190651223769104) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16175079633) (lf 8265042159511796252716) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363537) (lf 91269397528596) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118208171532423) (lf 10940022824) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 954858784151683096) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 8265096213702441074752) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443580601) (lf 130852890460196) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 1044931881579905060) (lf 1409359877)) (node (lf 100617059360903) (lf 963877534318641198) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 963875883843240000) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 135249057988616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3539287) (lf 1153029269094957112) (lf 1006739467)) (node (lf 97318524477583) (lf 963849490866044944) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 963864884028997672) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 7305649320498383061004) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316510998665) (lf 774698305241579536) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002857885867424645268) (lf 8265096187314162008080) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 8264961095818015064110) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 7969732111551181389844) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945329673) (lf 109964250284104) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 954868679756480536) (lf 1564851) (lf 1564851)) (node (lf 14564384969) (lf 10403020812) (lf 14564384969) (lf 14564384969)) (node (lf 208914457788476) (lf 13288996934) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 9002902910864219226148) (lf 11074183301)) (node (lf 10920940896786378440712) (lf 864791194952532022) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630279) (lf 900806791724859422) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 936845488643768328) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3195235) (lf 1153040265016705092) (lf 95117487743109)) (node (lf 106114751783057) (lf 6641539514444890226704) (lf 106114751783057) (lf 106114751783057)) (node (lf 15906513037) (lf 1080969471201902632) (lf 15906513037) (lf 15906513037)) (node (lf 1957999) (lf 90169483231246) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 13087506456) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 131951865233432) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 7084369478396991160372) (lf 134704738771141) (lf 134704738771141)) (node (lf 1103514964915290292) (lf 127553416003606) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990895282651873428) (lf 783715955963707422) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 783713207050420254) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 12349300792) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 134152767569976) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 1153022670817132582) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 963875879145463872) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259987013) (lf 7895990176750040891422) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 7674737322161552801800) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448981879765196806) (lf 3408241) (lf 1153055659521900632) (lf 9961448981879765196806)) (node (lf 12282405043) (lf 6641602564839673528336) (lf 12282405043) (lf 12282405043)) (node (lf 15973531790) (lf 8264925065921484406828) (lf 15973531790) (lf 15973531790)) (node (lf 1958063) (lf 7305649321597894688782) (lf 1958063) (lf 1958063))) (node (node (lf 7822230220957683957892) (lf 107215269134360) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 117653515862040) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 7896071254737473241142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 140749300744214) (lf 16577880279) (lf 16577880279))) (node (node (lf 319523) (lf 963857187447791646) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 131951865233448) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 882796796832153638) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 118761215164496) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 17181818990) (lf 1138823)) (node (lf 1026919682631049378) (lf 954857689941966892) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231151800) (lf 954862087518715956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 90169080578056) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 972886382975057990) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 1080981571400237142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 7896107270340352737310) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 11812306956) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447589) (lf 7896026197850478526480) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948553) (lf 8265105209906579554348) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347121) (lf 108861583835156) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 963857191810515078) (lf 95667981148206) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499763) (lf 819754091852234776) (lf 499763) (lf 499763)) (node (lf 48934106505241) (lf 8855446067257749012544) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248755897) (lf 11812519974) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 8560118002699601379364) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1080959575597277230) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 963880281889751112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 6789140484234552836104) (lf 7047258181) (lf 7047258181))) (node (node (lf 765696608578928779) (lf 3391835) (lf 1153040264211398712) (lf 765696608578928779)) (node (lf 131403519221903) (lf 774704907478728720) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906121) (lf 864786790262095912) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584194667) (lf 1153011673955860492) (lf 7584194667) (lf 7584194667))) (node (node (lf 792713258540826760) (lf 864770297789153296) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339772698647) (lf 8855446040869469945872) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 7896071250339426730030) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 1153022669609173012) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 117658684194902) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466523) (lf 954873077803057176) (lf 1466523) (lf 1466523)) (node (lf 1008925627905638600) (lf 9932333076) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17248936127) (lf 15839133804) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 8781695104366632828964) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 954863187500105782) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821732469624815622) (lf 6420241643651337650206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 7231952413996934955016) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611021453) (lf 3228009) (lf 7969930297422576746566) (lf 11611021453)) (node (lf 132504104607917) (lf 7822131135164449013776) (lf 132504104607917) (lf 132504104607917)) (node (lf 120960239304844) (lf 1080973869248479272) (lf 120960239304844) (lf 120960239304844)) (node (lf 16175194347) (lf 107761669537806) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840614172431630340) (lf 4496621592) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 810734797835190296) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 7379562419573154644020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684411689229533238) (lf 135249997512726) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 34636696838159) (lf 878300893987373086) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 900806797362266142) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 13288824902) (lf 15101305045) (lf 15101305045)) (node (lf 141303419248833) (lf 114362363281476) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 1153035864956862502) (lf 13355835527)) (node (lf 97318390292621) (lf 1008913531800387648) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 7084360459103108497438) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1153030365385375752) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 3195253) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 7822194185559232315408) (lf 16308953267) (lf 16308953267)) (node (lf 62127843385361) (lf 7896017206044386557996) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 9076536752677232869390) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238247673875) (lf 116553870237720) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737953558569) (lf 810742494416699416) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415303) (lf 8265042165009354391606) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896665) (lf 1153035863883120662) (lf 16577896665) (lf 16577896665))) (node (node (lf 1368227) (lf 1008913529518686238) (lf 1368227) (lf 1368227)) (node (lf 1564831) (lf 864785696924631084) (lf 1564831) (lf 1564831)) (node (lf 123709890961617) (lf 108863463579718) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293449) (lf 134154378182736) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 130856380121176) (lf 155653)) (node (lf 24741763391493) (lf 100066497314856) (lf 24741763391493) (lf 24741763391493)) (node (lf 175926223028284) (lf 810743600907714606) (lf 175926223028284) (lf 175926223028284)) (node (lf 123709823844560) (lf 1044953871208480856) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1122313) (lf 3178821) (lf 936849889374634040) (lf 1122313)) (node (lf 97318390243469) (lf 1008916274136809539) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 7379517371482252951582) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1153049057083326472) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671497359) (lf 3277175) (lf 10671497359) (lf 10671497359)) (node (lf 29140480991253) (lf 7084333429808762830864) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712329) (lf 8855256905078282829868) (lf 1712329) (lf 1712329)) (node (lf 1657386792527921232) (lf 1153022669206519822) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 47832447049751) (lf 123151745310744) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638497305) (lf 963864884028997656) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108004270019068102) (lf 8855401025763917086774) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577798361) (lf 101166076067876) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1335435) (lf 3440927) (lf 6789149506826970382372) (lf 1335435)) (node (lf 30239724216359) (lf 878300895061114926) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 900819991501799478) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 108860778528776) (lf 1925351) (lf 1925351))) (node (node (lf 79174032212100) (lf 3391829) (lf 1098997068146311256) (lf 79174032212100)) (node (lf 11142112669538808283150) (lf 774698303697911824) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119310502125705) (lf 8855392005370522796062) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175145161) (lf 118756651761676) (lf 16175145161) (lf 16175145161))) (node (node (lf 1225023080250851336) (lf 79169333690384) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 103915996881045) (lf 7896071233846752313360) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178546321) (lf 7896017207143898185774) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419117745) (lf 130851816718356) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 13745439023113) (lf 100066027659318) (lf 13745439023113) (lf 13745439023113)) (node (lf 516123) (lf 1080962874132037656) (lf 516123) (lf 516123)) (node (lf 12691792317210438565960) (lf 8855401035659521736776) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1108019664322756792) (lf 127554489745446) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 8560172045895129923620) (lf 9463472261)) (node (lf 31338833174537) (lf 900818892459933748) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 1080980469271363668) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 6789149491433807593480) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720907) (lf 3408225) (lf 7969885260326791331908) (lf 86321394720907)) (node (lf 7010555477762724118670) (lf 900805697045331984) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769480) (lf 1080962874132037672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057873069) (lf 1153022669072302092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 963849490866397200) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 98966515908632) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 8265042160611307880494) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 90170020102166) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302683) (lf 123158389817440) (lf 1302683) (lf 1302683)) (node (lf 532541) (lf 1008922871206674456) (lf 532541) (lf 532541)) (node (lf 778323) (lf 1044920335634071572) (lf 778323) (lf 778323)) (node (lf 17181819070) (lf 107764488110136) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 1153055656032239652) (lf 2617368583)) (node (lf 15772016811) (lf 1008906378532118582) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 7822194193255813709854) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 9002839845076273135624) (lf 7986815079) (lf 7986815079))) (node (node (lf 6346382602072256233604) (lf 3457387) (lf 1153051260267364422) (lf 6346382602072256233604)) (node (lf 1080961229026328720) (lf 819734300642836496) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027382927) (lf 1080981565829988392) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 130851414065166) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 107214061027352) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 963857187447488536) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 8855337974269622157364) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 7231862349700968775702) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399822) (lf 864777994370547742) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 95667980976168) (lf 4228309023) (lf 4228309023)) (node (lf 1810589) (lf 16509747227) (lf 1810589) (lf 1810589)) (node (lf 3227907) (lf 17181474884) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3457297) (lf 130857453863016) (lf 548883)) (node (lf 88255274414891845003001860) (lf 116559171977256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744817) (lf 954858788983832622) (lf 141300197744817) (lf 141300197744817)) (node (lf 843877) (lf 7231790284410349322248) (lf 843877) (lf 843877))) (node (node (lf 22541666164741) (lf 3293509) (lf 1107986675215024184) (lf 22541666164741)) (node (lf 130304007577741) (lf 963886881576763476) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 8855256897381701435422) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 6051171644292049518604) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222795) (lf 3187075) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 8855220860888101011472) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 8265006130714777223212) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363561) (lf 6051207677487115059220) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171532435) (lf 89620802142238) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511056563710483300376) (lf 819750793317302296) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1108003719927611542) (lf 8265042170506912530496) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248985305) (lf 118758262374436) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 1153012775078117412) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 878307492130979886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 1080963976596946998) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315))) (node (node (lf 109960827576454) (lf 3408215) (lf 140753864360052) (lf 109960827576454)) (node (lf 11142328850567594819598) (lf 864770297587499024) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912455598217) (lf 810742494416699432) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 6125057699778824273932) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015049) (lf 107212853870608) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002857885867424759956) (lf 7896107262643771342864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 7379517380278345973806) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 6125057704176870785044) (lf 1990771) (lf 1990771))) (node (node (lf 48929945346057) (lf 107215269888064) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 1008906378532012056) (lf 1548467) (lf 1548467)) (node (lf 119311441764553) (lf 8855446078252865290324) (lf 119311441764553) (lf 119311441764553)) (node (lf 7852630077) (lf 17181229094) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 10000375941) (lf 3440941) (lf 9076680879959936892964) (lf 10000375941)) (node (lf 57728185999397) (lf 1008905279020490804) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295801989) (lf 810734797835272222) (lf 14295801989) (lf 14295801989)) (node (lf 16443580645) (lf 828759097586679816) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537246859) (lf 3514795) (lf 8560226106682844512324) (lf 10537246859)) (node (lf 106114751783085) (lf 1080949682140479504) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906513093) (lf 900825483422728232) (lf 15906513093) (lf 15906513093)) (node (lf 16175177901) (lf 81373390077966) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 1080943082922860560) (lf 10134659219) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 116558702215192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 8265105211006091182126) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 108861718052886) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506572181645) (lf 89620801191966) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 1080987063388209176) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 11141341222) (lf 1810587) (lf 1810587)) (node (lf 2105537) (lf 127555697705016) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 140749300875302) (lf 4765048839)) (node (lf 59926403964965) (lf 900825483422752832) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 6715398556030482104350) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 7969876220142187741192) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750407) (lf 3211631) (lf 1153055658985029712) (lf 25840603750407)) (node (lf 1466419) (lf 1008885487810969616) (lf 1466419) (lf 1466419)) (node (lf 13960265870) (lf 7084333445201925619756) (lf 13960265870) (lf 13960265870)) (node (lf 16040943791) (lf 792723703900438542) (lf 16040943791) (lf 16040943791))) (node (node (lf 954848892909928580) (lf 100060054863896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 100059182333976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 8855401024664405458996) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 9076536757075279380502) (lf 16577781975) (lf 16577781975))) (node (node (lf 104464276209814) (lf 900827138461597726) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953575583) (lf 116558702215208) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 882795697320525860) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 129755660517446) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 135255768875116) (lf 1204357)) (node (lf 125905692565637) (lf 783720897659125804) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197695665) (lf 819754098697355316) (lf 141300197695665) (lf 141300197695665)) (node (lf 942187) (lf 7674521149379438624776) (lf 942187) (lf 942187))) (node (node (lf 40134926082057) (lf 3227975) (lf 972885283463430212) (lf 40134926082057)) (node (lf 8707709976289488486564) (lf 1008923970718318659) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745161) (lf 8265006123018195828766) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960348811304) (lf 6051207673089068548108) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11745353871) (lf 3416479) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 8264952072126085890064) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206673) (lf 8855337969871575646252) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363505) (lf 11812372500) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118209782210711) (lf 94568940011564) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 963865983540641816) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603545) (lf 8855392024062220468288) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443449529) (lf 134151425392676) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 140749300858916) (lf 2483101701)) (node (lf 819750800901554310) (lf 1008901984982138926) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940565910847266882) (lf 1008911880117026880) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876069) (lf 17180983304) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3211609) (lf 9002902921859335503928) (lf 9597722763)) (node (lf 131403519221927) (lf 1008885487810838544) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668971721) (lf 1008900880973791272) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 7969732107153134878732) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697043081) (lf 810737552788455440) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 8855391997673941401616) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 8855256906177794457646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 8560027921910960783380) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846101) (lf 116559172567124) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 963875879145439256) (lf 1564843) (lf 1564843)) (node (lf 15101272277) (lf 96767426265100) (lf 15101272277) (lf 15101272277)) (node (lf 1711431637323710524) (lf 13960085584) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 1153030367264423972) (lf 13221666949)) (node (lf 1400875) (lf 864791188510081078) (lf 1400875) (lf 1400875)) (node (lf 12027736550504451858498) (lf 954849988058611742) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676933) (lf 972874285662797832) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940485) (lf 3260771) (lf 1153051260133146692) (lf 9731940485)) (node (lf 132504104607919) (lf 6715326490739862650896) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832672909) (lf 954873077803057192) (lf 14832672909) (lf 14832672909)) (node (lf 62129856929839) (lf 91268994875406) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7748434236364146507923) (lf 86865915133976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 86864103194648) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307415701) (lf 7379517383576880857140) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 129752439291926) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873420) (lf 783713201077731358) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 810734804814692382) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 13153894427) (lf 6510321749) (lf 6510321749)) (node (lf 17248952545) (lf 135252279214136) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1153029267886997542) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 963877535526600768) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 40136939708425) (lf 8264925058224903012382) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 7969885227341442498568) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448981879698046982) (lf 3457393) (lf 1153055660864077932) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 6715389541134645952528) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 7084360466799689891884) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 7969732108252646506510) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519248516) (lf 109962102112280) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953558581) (lf 123151745089560) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 8265006136212335362102) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7674674279463350894614) (lf 16577650871) (lf 16577650871))) (node (node (lf 352291) (lf 963877533244899358) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 783720903631814700) (lf 1564855) (lf 1564855)) (node (lf 1585320401457348688) (lf 891803996086911014) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 127557308317776) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 135256305746036) (lf 1204359)) (node (lf 1026915284114751620) (lf 954857684640227372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620231151792) (lf 963869286773473332) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869319544422404) (lf 3162443) (lf 1044943977013116998) (lf 79791760605869319544422404)) (node (lf 8707709976289488437388) (lf 1080987063388209219) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514274869385) (lf 8265042151815214858270) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 101164465455116) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898509) (lf 3539325) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447573) (lf 8264961079325340647440) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027399313) (lf 8855401020266358947884) (lf 14027399313) (lf 14027399313)) (node (lf 132507057660081) (lf 114359142055956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870386419851410) (lf 107214061928494) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499755) (lf 864790088797028376) (lf 499755) (lf 499755)) (node (lf 53332287332425) (lf 7896161336625625464904) (lf 53332287332425) (lf 53332287332425)) (node (lf 15638143161) (lf 101166210285606) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 9076626836764408348708) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 819754099167117364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565910645915652) (lf 1008916278163537992) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 8560027915313891016712) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3490139) (lf 1153051259327840312) (lf 1155085)) (node (lf 96218744414351) (lf 783712106733486096) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 900815587817930792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194661) (lf 972874285931233292) (lf 7584194661) (lf 7584194661))) (node (node (lf 936828446616682632) (lf 900809545336029200) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508519) (lf 86871887822872) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610133) (lf 8265006131814288850990) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679253) (lf 7305793440084505690132) (lf 7852679253) (lf 7852679253))) (node (node (lf 10330573028832560988168) (lf 117658213859395) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 855787295240175770) (lf 963880277192015896) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778333) (lf 10403086356) (lf 778333) (lf 778333)) (node (lf 16577847487) (lf 15973351534) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 9076843009546522525732) (lf 1543577607)) (node (lf 11745468587) (lf 954863182198366262) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 6641602572536254922782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 7305739390291907379208) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3260777) (lf 8560226107782356140102) (lf 95118293049477)) (node (lf 132503030833297) (lf 7895918111459421437968) (lf 132503030833297) (lf 132503030833297)) (node (lf 129756332327052) (lf 963886874261880872) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175194347) (lf 108861181181966) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626131) (lf 13086556184) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 819741997224149016) (lf 135802102669463) (lf 135802102669463)) (node (lf 8117540287063797563540) (lf 7896071253637961613364) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13798700558169410289718) (lf 17181098006) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 52228882882575) (lf 819744752982736926) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592311) (lf 954849992890810398) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 13959913552) (lf 1843421) (lf 1843421)) (node (lf 3162371) (lf 118760409858116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 1153040263003439142) (lf 11208417415)) (node (lf 130304007577771) (lf 1080969471201927232) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745223) (lf 7896017198347805163550) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 7969930263337716285448) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 3277173) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 7895981161854204739600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 8264952087519248678956) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 1153011674090078222) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830433718291) (lf 116561319460888) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737953558553) (lf 819749693805658136) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441649815) (lf 8855337975369133785142) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896633) (lf 1153040261929697302) (lf 16577896633) (lf 16577896633))) (node (node (lf 1400995) (lf 1080950779504255006) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 900814493943660588) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 118759068229720) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326217) (lf 135253889826896) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286727) (lf 3211535) (lf 135254426697816) (lf 286727)) (node (lf 55528894341157) (lf 105564055535656) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028280) (lf 819750800162471982) (lf 175926223028280) (lf 175926223028280)) (node (lf 140752589652184) (lf 76974940848136) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 13745036271623) (lf 3195205) (lf 1044936280431722552) (lf 13745036271623)) (node (lf 130304007577765) (lf 1080973872671359048) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 7822239229252087496734) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1153051256106614792) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 3309943) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412517) (lf 7379481334988652527632) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843409) (lf 7379562415175108132908) (lf 1843409) (lf 1843409)) (node (lf 132507192107241) (lf 7305793436785970806798) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84023517546404981246148614) (lf 131952334995480) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953443865) (lf 1008900880973791256) (lf 35737953443865) (lf 35737953443865)) (node (lf 972895731106496662) (lf 8855446061760190873654) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577798329) (lf 107763145932836) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597579) (lf 3473695) (lf 7231871364596804927524) (lf 1597579)) (node (lf 56628540153895) (lf 819750800632234030) (lf 56628540153895) (lf 56628540153895)) (node (lf 581699) (lf 954863187030343734) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 114358336749576) (lf 1892547) (lf 1892547))) (node (node (lf 900799099506311300) (lf 3424597) (lf 1108004267401068632) (lf 900799099506311300)) (node (lf 11142328850567594852390) (lf 783705503086870544) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595147913) (lf 8265105202209998159902) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 127552744914956) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023080250834952) (lf 107212047581200) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322458773) (lf 8265006115321614434320) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 8264952088618760306734) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 134150351650836) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31337759301653) (lf 107214598799414) (lf 31337759301653) (lf 31337759301653)) (node (lf 417835) (lf 864791188308672536) (lf 417835) (lf 417835)) (node (lf 12691760790363645214744) (lf 8855446071655795523656) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153056760108089528) (lf 129753513033766) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 8707745998485074772004) (lf 10000343173)) (node (lf 57728185999399) (lf 954862087988478004) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 1008923974744932438) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 8560036922513145774088) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3440993) (lf 8560181070686570725444) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 954848892573876240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443753096) (lf 900819985864507432) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 7305793435686459179020) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 963877532305375248) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 100066027552792) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726246480931749908) (lf 8855337970971087274030) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662549) (lf 11812388886) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269907) (lf 131952335356016) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 1080980466318344216) (lf 4094074925) (lf 4094074925)) (node (lf 778267) (lf 10403102742) (lf 778267) (lf 778267)) (node (lf 16510730430) (lf 108863999754296) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4764852231) (lf 3211577) (lf 828759099599945766) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 1008913531129298998) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503909063) (lf 7895981169550786134046) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 1153022668803866632) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3195245) (lf 1153055658313941062) (lf 1171471)) (node (lf 8855301943827497320592) (lf 864770297587630096) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040730767) (lf 1080987063388209192) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 135249460641806) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136348821) (lf 98966985670680) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 1008893184392282136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 8265096207105371308084) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023655) (lf 7305649325995941199894) (lf 2023655) (lf 2023655))) (node (node (lf 105014031999119) (lf 878307491057238046) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 98966515908648) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 16510050422) (lf 6510338135) (lf 6510338135)) (node (lf 3285391) (lf 114362497499206) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 135255500439656) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 123156241842216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557171377) (lf 963865988238589998) (lf 106115557171377) (lf 106115557171377)) (node (lf 827427) (lf 7305577260705321746440) (lf 827427) (lf 827427))) (node (node (lf 22541666230281) (lf 3342661) (lf 140749837828152) (lf 22541666230281)) (node (lf 130304812884133) (lf 1008922871206674499) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333810761) (lf 7379562407478526738462) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960349040680) (lf 81373255860236) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 6715425569931664982032) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 7822320301741961707564) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 7674521155976508391444) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145171) (lf 86871888125982) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 864786790262095896) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 8855337980866691924032) (lf 1777753) (lf 1777753)) (node (lf 17248985273) (lf 127554355527716) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1089541) (lf 3195173) (lf 828759099465728036) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 963865988708352046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 900825489059938368) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 130851011411976) (lf 1925283) (lf 1925283))) (node (node (lf 109960827576452) (lf 3424599) (lf 7305793459875714990136) (lf 109960827576452)) (node (lf 97318524510375) (lf 900799095143333904) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668906181) (lf 900814488306286632) (lf 128107668906181) (lf 128107668906181)) (node (lf 13355938164705535279146) (lf 6789140486433576091660) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 114908697059465) (lf 711647910458277904) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002839869819446395028) (lf 8265042144118633463824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 7822239238048180518958) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 6789140490831622602772) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846103) (lf 109962102800456) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548459) (lf 1080963973643681816) (lf 1548459) (lf 1548459)) (node (lf 14564384981) (lf 8855446079352376918102) (lf 14564384981) (lf 14564384981)) (node (lf 208914994790460) (lf 12349472824) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 1153029267752779812) (lf 11074117765)) (node (lf 57727112224777) (lf 1008913530995081268) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369543813) (lf 819741997224230942) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 882802293115224072) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988683) (lf 3539297) (lf 1153035866970128452) (lf 11610988683)) (node (lf 97318524526737) (lf 6346391609265000529936) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027366541) (lf 963875879145439272) (lf 14027366541) (lf 14027366541)) (node (lf 15906676909) (lf 82472901722126) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 10940022808) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 117658213859352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237829) (lf 8855401021365870575662) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443416757) (lf 114359276273686) (lf 16443416757) (lf 16443416757))) (node (node (lf 846763051944411276) (lf 86865915215902) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 86871887904798) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 1441819) (lf 1728667) (lf 1728667)) (node (lf 17248952545) (lf 129754720993336) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 7231952430489609371686) (lf 9597689991)) (node (lf 59927477723173) (lf 954868679756505152) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453701) (lf 7084333437505344225310) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 8560172030501967134728) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961376916589078724614) (lf 3244399) (lf 1153051261475323992) (lf 9961376916589078724614)) (node (lf 3691421747) (lf 1080943082922639376) (lf 3691421747) (lf 3691421747)) (node (lf 130855843971214) (lf 7822203208151649861676) (lf 130855843971214) (lf 130855843971214)) (node (lf 1958119) (lf 6789140487533087719438) (lf 1958119) (lf 1958119))) (node (node (lf 954862087519248530) (lf 107214597963800) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 105557411561496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 8855446060660679245876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 1153011674626949142) (lf 16577781943) (lf 16577781943))) (node (node (lf 104464276209806) (lf 954852741804097566) (lf 104464276209806) (lf 104464276209806)) (node (lf 1581247) (lf 117658213859368) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 891802896575283236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 135253218738246) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 17181802604) (lf 1335429)) (node (lf 125906229436549) (lf 810742501865848876) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 864790094971142196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942147) (lf 9002686722688942260232) (lf 942147) (lf 942147))) (node (node (lf 79790579942186610048679940) (lf 3260743) (lf 1044942877501489220) (lf 79790579942186610048679940)) (node (lf 8707655931444491223180) (lf 1008923977362178134) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 8855301933377975222302) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960214593576) (lf 90169349013516) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740197) (lf 8855247882485865283600) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948497) (lf 8265096202707324796972) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 101165002326036) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782145159) (lf 107213927710764) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897460) (lf 1008901980485435416) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348809) (lf 8265105220901695832128) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248887001) (lf 135250937036836) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 7231952429390097743908) (lf 4630585349)) (node (lf 1035927981531652258) (lf 1008901980485607470) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953868501719538221060) (lf 1080969474155085888) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315726437) (lf 6125057697579801018376) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3277145) (lf 1153030368606601272) (lf 11476770955)) (node (lf 105015240155279) (lf 1080943082922508304) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311039013001) (lf 1080958476085461032) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857723322538) (lf 8560027917512914272268) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 114910844559501) (lf 819734301515366416) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339772796967) (lf 8265105194513416765456) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 7379562416274619760686) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 9076536755975767752724) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846089) (lf 116558702215235) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 1008911876090232856) (lf 1564827) (lf 1564827)) (node (lf 14564368585) (lf 10403037198) (lf 14564368585) (lf 14564368585)) (node (lf 17249001711) (lf 14496956504) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 8560262117887677497380) (lf 13221798021)) (node (lf 3154485291) (lf 878307492667850806) (lf 3154485291) (lf 3154485291)) (node (lf 12027664485213765386246) (lf 963857187447570462) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676901) (lf 1044931879700856840) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 3178857) (lf 1153052359644790852) (lf 95118293082253)) (node (lf 132503030849681) (lf 7084261372214724771856) (lf 132503030849681) (lf 132503030849681)) (node (lf 15906414733) (lf 963880277192015912) (lf 15906414733) (lf 15906414733)) (node (lf 62129856897071) (lf 11812323342) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 107212987154456) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 774706000279355416) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 8264961099116549947444) (lf 121510330671253) (lf 121510330671253)) (node (lf 1684411689229664342) (lf 130851950936086) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 8117414155484147122316) (lf 878297595452440606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 819742004069449758) (lf 12684992669) (lf 12684992669)) (node (lf 794717) (lf 13154607172) (lf 794717) (lf 794717)) (node (lf 17248952513) (lf 17181376568) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 9002902911963730853926) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 1008911880586788928) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852103) (lf 8855220868584682405918) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 8560181037701221892104) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 3482023) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 7084324422609508073488) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 7379508371979579588652) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 8560027918612425900046) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 109955995164696) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 131948911853592) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415315) (lf 8855301946572114755638) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249001717) (lf 1153022669743390742) (lf 17249001717) (lf 17249001717))) (node (node (lf 417827) (lf 1008895937332641822) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 810742501396086828) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457315920) (lf 972868789379727398) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211529) (lf 129756331606096) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 17181868148) (lf 1335431)) (node (lf 1026919682161262724) (lf 963864889196724268) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231119024) (lf 1008905283047260212) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990885) (lf 11812274184) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209030) (lf 3178833) (lf 140750777352262) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 85771570839568) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 8855337962174994251806) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145189) (lf 107761535320076) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361898505) (lf 3383707) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973625493) (lf 8855256889685120040976) (lf 101716973625493) (lf 101716973625493)) (node (lf 16175079633) (lf 8855446056262632734764) (lf 16175079633) (lf 16175079633)) (node (lf 141303419314385) (lf 118757188632596) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 963870385950048390) (lf 98966986522676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499739) (lf 954862082686615576) (lf 499739) (lf 499739)) (node (lf 53332287332377) (lf 8265096218100487585864) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153056760913527000) (lf 108862791794726) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 1153022670682914852) (lf 2483200005)) (node (lf 31338833174565) (lf 864790095440904244) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295834821) (lf 1080973872201597000) (lf 14295834821) (lf 14295834821)) (node (lf 7852630117) (lf 9002749773083725561864) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740152582149) (lf 3539291) (lf 1153052358839484472) (lf 24740152582149)) (node (lf 131403384971431) (lf 810733704497758224) (lf 131403384971431) (lf 131403384971431)) (node (lf 7969930299079227113608) (lf 1008901980485435432) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584194605) (lf 140749300662284) (lf 7584194605) (lf 7584194605))) (node (node (lf 936845489248256140) (lf 954852740864573456) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65424767508503) (lf 10469310488) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 8855301942174068244526) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679221) (lf 7674728321559367811092) (lf 7852679221) (lf 7852679221))) (node (node (lf 10330573028832560971784) (lf 123155772080163) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548349) (lf 1008916274136809496) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 738675560972320788) (lf 761939) (lf 761939)) (node (lf 17181884654) (lf 16376004724) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 1153049058962374692) (lf 2617319431)) (node (lf 11611234443) (lf 963870381587324982) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 6715389548831227346974) (lf 14430052551) (lf 14430052551)) (node (lf 9003074085041038983332) (lf 7674674271766769500168) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10537246853) (lf 3309929) (lf 1153035867104346182) (lf 10537246853)) (node (lf 132504104607889) (lf 8264852992934283558928) (lf 132504104607889) (lf 132504104607889)) (node (lf 129757137731724) (lf 1008922871206674472) (lf 129757137731724) (lf 129757137731724)) (node (lf 16175194343) (lf 114358739402766) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670547) (lf 94568939094040) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 864777994168942616) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 8265006135112823734324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1684411688424226870) (lf 6125057705276382412822) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 10551816850382935736334) (lf 819741998096760862) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 963857192145567774) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 14496235547) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 127556503011396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 1153049059096592422) (lf 13355901063)) (node (lf 95119232770189) (lf 954873083104755784) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 8264952079822667284510) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 8560226073697495678984) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387271) (lf 3211639) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 8264916043329066860560) (lf 1482805) (lf 1482805)) (node (lf 1513262256791027728) (lf 8855247897879028072492) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1657386792662171752) (lf 972874286065451022) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 30238650343447) (lf 117653516083224) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772715033) (lf 864785690750451736) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804250415255) (lf 8265096208204882935862) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001705) (lf 1153051257046138902) (lf 17249001705) (lf 17249001705))) (node (node (lf 1466531) (lf 94568939094056) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 954857689472204844) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474257) (lf 1044942876092203076) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195149) (lf 17181573200) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p33395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18643ab88d3121e23fa914c6e30f7d45661fc9158a44f0f141e58cf48343068478b81b31f9506860d881b71e3d06760d0801d033948963b59192a447488c9128f8f04963f32912c24f04a23e12911ce2b1c42093470d5221a03e3e641878f2aa43f382c718830f1c3548760fc804f0431486e1f085e922f5486690c8f1f1f96069c7a85219a4323c5c0d78f0aa43306d40d48f48a42f05340b552158046033488b52139232213e47b884ea423199c349520f84ae0aaa906c65d0441482e2a685d0a41313f42eb9202a40f02d40725205821600b2901c6bf11e548061f88366a3ff05340cd48e190ea23828fec6552275082e0f8803b04e2082a8fdc14d02e147e605a8116a253071489485d0a3ef14cc2c2485f9216217a0f7c3f703dd07560e181d4a3eb14b439c48fb921e23ea8f9c1fd04be00b28eac06123a947c619e822ea3df0fac20b51ed8fea1f7e3ef889108b147ae00f8632a3d319cc22cc42708b1479e213806d08b5479641988fd91e223f28f1c1fb0d0218ca8f0c1530af214d28efc68100e608e28eec06f2349476e04d882f905e476648787f6a3af442c46b51d5884e116404d91d3912224343fa45418a82474648b88a79216229a8e7c6f3022e13b28e6c42d0962472e0258450a39318cc39985d0a38f003c416890d0fb947161d48877123e21aa8e1c1f12286083a8e0c3df080146fe1e287ae8873109421c44558cca109c22a51bd921a22428ddcf831f72090c7cd51b98b9a136a8dbc1f1041546d603880a6a36701d427651b195662aac0c28aa0a35f0f243d751ad884a18ec24284388e631cc42e851ab861218f401f820ca35318ec2448692a34f0e2441c890d10c9469612e80b9022d468e0a6816ca3430fec3e2517ba2f617ca8cfc5e1087e136a8cec7750f85466e0e083e502fe078a8ccc3ef0ec2465e3e687c2a30f0f7c8c35195878a175c2f3917f8bea45ee202915d9196233443f5133838a07b27cfc7d3103b0fbc3e247e38ae610863f7882482eb1ba43e283b50d6d05be0b7801502e9001600580050181107e0fc80490cb60c8410f40af88420eac20f40ad815e004405647e1801e1f8c3f0438b8ec21f0a11ac2cd2265022e485881c81130fe43e3400780ba017c030805b0232021c044812122f6022c7f38edd1e9a3ecc7cf8059056646447f581fb046a0d641b1835f1f8e001c3928ff0800f376c003800105d20b941fe8269079e0e2c1de886704f21f8c7c4882f228318f41054ff983f608e2045c12100ba016c0458f4f09ca3b3a772c1fb2281022e090806100b6022c7728edf22c23fe2772c08b00b613942718ee48117048402f805b00b2022c7da8edf1f420acc76dc1fb0d0e08e2045c089010e022c02f805b00b2457476d917f232a46442728ee2a32b0acc771849f16e13b6e02f805b1db645fc369805922ae0d941b187c69db7457404480870116017c02d8edb22fd45061ac823a9db70acc5b8849722823b6a8c9c3f50f8146460fd867b04710af605c82bd022d463e2f084dea31b1d3c3d2518b85e60da28c4c05502e1461e1e28404a30b20dc43348b7921a235a3f3c7e7116e169a8c1c14d033d21a64788868a2f745ec19a805f00c2016c02c8edd1f663e7c159918183f608d28bdc12100be016c8bd8fa122ff139476a517d899617428bdc059066a07ec8a6515d8242018402d915ca2eb10b48ba5179885a07e402b802ca2ef14ac2e851758a0a11428b9c5e10ba145c68b886928b0316042e85171906e2362446c8c1111945be39182e8906f243c41747ed8fda20da05dc1c901750abe15882af077922c647888b6904322c441047f3905617d43f988cea2cf459c410423d847a1a0434287c6a2db1a1411d516b83f608f284dc45f213545a60a68198880f177c2035167923e230a8b2c16502be00b28b1c5e10ab9458627384e91fcd457e8a485f4a2bb3ed476b84e51f65456e2828fb483df071408a81eea28f070c8a351598de61f128abc1fb0d0e08f28aac50509b5454e1e8841c9003240c40051418cc645028a2c1c3228945460ad888b102323c440848e9920623a242dc7f310b5453e4878886a29b1a1c11d514b918622ae48f88aa90972454425514992262312458c91f122122be46688b08fdf1fbc45751478bca45161e881d4a28722344608834916b169c443890f116910262f28408a2830024000863b087244fe349913d910e243c46c513b8d621b4289cc8591216245a89bc25d058d44d60478e1e91eb05a422685628fe31fc447a5133879e105a898c0df03a944be0fe81ff077944b641c890d110944461ee9110a2571fc44068122908f4464200425b8fbe211c12d512982a607b242bc91510ad449e21885d0a24b14a42b951238d7e09da890c6bf0f65447e179911d84ba0f4c1de511b82ae06ea88cc91310f1445e0ea81d107aa05c288ac3df07ba34b2889c2251f354446177834aa21f1964228510d905a442e4868838a21303a476b48818fe62202468c7df11a21862429c8f710a5214648f8850a20f05340165105838a07ba881c52b0abd23ce38087b311e6244e48a8912a20307041f0840503ca43fe43b90fd923e2082414c8cd105143ee1e68416a1f30f4c14a44098386038c203c3d703a9074e0e181d2873310241cc84068bf307042f483e103c517de2fc85bd0bed43de1be83dd080d) (ReplayFast.packedGroup 6 0x10b4228490f8902490a486c1c3222d242e33492d4920b19ac933490380da4a3a11ec1fb047923de1e5912291eb011497648f180de4ba2472c47d2581238e33a92b08c1f01a430748d58256493a466c06d2535232e0f891409183178447a41df8382077a0f2c1c103c922fe2f29130841307c4104420f83e2083a106c1f1041910d62128434886f109421b443d884a10f245ec3752221078e0e081e283c307040f0423183e608c2115c1f30455116e213845a845b07cc116445d884e1172441c489248920ae441882a903f220c40f480f9106203a439c8cd10e521d646688ca8fd721d43f5480b90ea202a3fec8750ff91fa646087e89133230444c48039182200a357c8f70d5d211647b8844901b23dc40648599216216245cc915117121c648a88708fcb24543f2489d923e227242ec91f10b922ee47889049147240c45147ff921e1ffa264c90d09911f7648687dc8d5f239435748b991c61aba30cc8d50c31172645f85c8913b22e42e44873917a1722438c8bb0b91132644e84c8875321cc1d4486f90de0ea2436c87107511f9643683a8801f1f9400747dd8fba003a3f4c7e9001d1fae3f5800ea5f718ac3685271838649c293ec06724f94be62ef8604a5ef16ac917526d80da49b21b7c42f06dd48360fc920ca3bf07ec8ef420b8c86082a8f0c43123c147a603691e8a35709348d5423587d608d2772c07d1dc90af603c82bc880f070c2034155838e0552133c1fd04cd08de0fd8236839f070c0e741d1838607420ebc1c303ad08860fc8220843f07e410f421b83f2086a10ec1f9043911ae217846a85fb07fc17e4535886214d210cc1f9043107ae0e281ea83d307140f4436580fa0d9295bc683256d49ae03e926aa4ff01e493f519d87ea46728abc08122ad4bd63349276a5e7019c0368eeaa5e30ee41da8368847300b43138238a5df14ac2c252ed82660292975c0f7005949de2449276845f19a40f9916d045d0a7603981fb056608e214bc297075e0a72974c12d01494b9e37b868ca5c317241d492e11179492609680aca48b010492448b78cca45b492248398cce20e445b9210a5cb0ba488e82eaa23f0fc488f52e3809602aa970c8cd10e54a1e17f8170908721d44214891848e4a1a41cc1f3084e20e4448822f08b60cd42b2819ea5bf011c96b52dd86a20ef2404c903101203ba96dd1d70d214b6602584b1247d49de02091a9227a49228d3c247234d206693b8818a5af01cc05552d5848e02848b6d1d70d250d960fd836522d949469288690a5a71f84449435b83f60d6c3428236847707ec11d823906a20aba90ac5e5242949a60fd9268914b24544525249884a18ec92452bd80be1a4c95e92c6a587109c96147318e6217440a98534a5a30a3417552cf829e17422abc557241510ee212843aa59b07cc117528783e619a4943526783e649f41519266a3db199c8f652cb8236026a964c66708b145360fd914ca58f00cc0d9809ca58b043401652c38ad2116a8a6c35922994b0631c9210a4d31a1493452bfa27a4842470c7fd11c21a4295ec8e10ff94aee3798088a5731d7c04e523b80fe48ea2a5c54b0ba14ade217807f0b0611aa41fc069107d4ad62f0855e88a3015422885570ba14ace19a9296a5631c4435348e7921e239a957d25f09dd4ab60ec819a900b243440248ef920623ba8ecc64f23b14aae05880f0a5531f3c30451d98aaa4762435c91f10d60ea2953c3ef0fa21072952c0e302d94a8e945927ca5434a7404c528f8ad24a3a94fc60d08b14a763fe88751136115e2138456a51f109c1228673251e4a6e19d926ca533011c053526380da498c936529783f645322b1c047014915862b085cb0ac54a160369284a4c7498c4215295879e0a4a949c04701554a462168450a51f496422d528d88b24a2e078923d112949c62f181d0910f221c487806d24e14a26020853b028e10ec0c3888510272434409460f8c1e1834943c33b045d4a169309259014149960309265013902860f980a0a5071aac36041ed83da47e2940c147030d48ee33c842f094648ea93fc2b32321496692c8898a4fb19ac22c527b8ec218ca93cc49b0d4d49d644c92750eb149de43a890891a7243c4698618a4eb2304483527383f608ea938c89323d147c69328098814319c48f8409f813e0004050526986b608ea8ecc42d24d11d7e8ec88868eb71d7c308875aa4df00dc926526980aa49a2936c1f30ce608ba935c67b1dc949a62578450a4cf226492c822ca4cb1ff4931c875113647a2930c4270cde159c22d525f856a464292ec3fb22651d76397875ca46b237c34951a786760c348d392348513004401086590aa6114213dc28904f60ef292dd14f1125496646088408fbf1f7c44252578c6e1a4a92ac5790ba1494e3499251a37a235a927c2890396481a926c4250c8a14e421d51cb885e12748e5524b8a561622924c53b0875491e32c85532399443e216910ea48b0d1491a5243a422018446f9241813a1fee46087faa47f01c4055436f8d0601d4235436d86da0ecc1b751ab83e246aa91ac1f3246948f64818808a47715f42355239802a00440cc52378022066a91ac66900d208ba41fc1f3028e069c19d822f030e20fc40bc8f1102d48ce28a860486671da43b5819c865f0ccc1d6832ea463117c2c2522f8bb618128a6c081229948b62898608a457)) (q (ReplayFast.packedGroup 6 0xebc0ea495b8c721a32404c8091f1d239631b86fd0d1920260028808916f019488591bd112247a47b34809801611b47c48f8511ca47a2002cf81000a3b4a078c353033d02860348890800b0014005807508da3e2c05088f5261e3e3c0328e9701661d7401e88851112201440088a301e2030c280829f04d21bd417187e9882a3e6234ac3230ab513fe98880a48143002c24e8f86800b3e3c0508004886f0fac20d40a1848e3e12002c00b093a01d4252846d1f16001447a80a120ae410c64d8eb4814301d447a80a11f0e3e3c33491a911b2453c3ae8e9510123ae43c18eba814301d447a806503e63e1c21280a11d6e0474059803d0d2a221444f843709fe16442cf8b728d2b20143ee80ef028a4ab2050c6690c7646a493b822f11b20cd48a791830d29001600584a51f1a3e2c005846d093a019425280a1000a1fa40998f8f0cd23d8c46c88d7229e442c96688b70eba3a5419d8eae916f3d9419d90368fd30014050807500ca02940238f8f0cd23c348eb8f62800b01d4050800502664a6c7c786691ec623648a78f8724ee1a563ae8e908143028434a836d0fd240dc81e903b101318ec45b47e9a63206bc5b640a180ea01940f9800502664a6c79689eb1012256c822905d1d6e445c05080b3007a05143f448098cd2019479689eb12b6445c0a2880918a649dc19e8f36901301940f9904d1e623ac405080b300721fa2002c06500ea029400a8045008e066c0cf81d9066a202462980051d6e04745514f0d8cd23cb44488f6524ee3c327b4c4590df649427b1c6930c7218ec8258777209d3d86443875c9ebf46f48f44f338cce116431d92529e5f18ec3494f2da07619a481c4eb38bba1362756ceb31d5a3ac48f4863b237a235c9084eed80ca02cc08e91e924c6225419a923d033a07640774005800a3bb4812903b25ea3cba002c42520523ccc75a905703e6019401c811d01661d7444288890fba20040024eed836a3cb47488f35193719a489f4c538c7608ba404d045204e3ac40328669259a0474059880893d73c447c289e9836a3e32005c00b00e602b4055804513d11f7e81d8eaf0fbe40da4f4d1112649205e0b08154900f18e4349475d807a46b21b7c3450eb9002e769800b1f050626322843a80173e04986836f00164c7c7c48067015a04cc08c91e9112622548a7923d0312201c0f588170ed60fd43e1879906d9205e40b8c9b02fe35e240bc18303023212403cbbd0ada15a47cb87851f19062674a80b301e20a8c7b588e30c6a193c7b2817d807a10e20bcc18308b5002e769930d06de002c7b091bb02f9002e7c0930d06de05e40568119100e05f40998f8913d2018c8f48895112e48f440b8f6313d603bc079800b016608940c493290ada1e2475c49eb86de3e2c8f488971176224c330842700c64c347c7817f03023a5c9938f5f008e3e1c8878f951f321e0c3ae8f9693d32ef42b6856926663e5c3c48f8c900f4c347a2417986de4c347c58075260a02b40558119005e012c022804702f105f6776933518a505e60f58f4500c6201c0bc8c9b13d605f44f480b31d2d05e60318f8f1f0205e40c08e971f0e07cc54080b32625201e03189771f023a5c7c9932701660a8c40380f098a72dc466b818118a53d8e7c791df1f093bb65b88cd70306331a1b7c36f1f163d8c98f93150c9e4c6c7764f63a6064cf4980436f86de01cc8888f6300e602ac02280ad255e04fa7b1c36f00e644447c592e325d920f67b480f086df20f41b78f831f164c747b6483d86de4a3a330c6690ce641421b7d30d1f1601d41b7891f260a11ac3308f6300c602ac056804b008a046497f930b0166416c151933f01e20d1491e883ca67f4174242904ca0b7416c24290489ec74b8c7b1533d80964cee03a80aaa6730f440e9533787da07a2999cf851f020cec999533587e607a2999cf851f1e3e04123866900ca4b34420889923d23e2281cd0371e5e40ec93b9038a6630bd40aa532f808a02a2996c07301514a3e9478f8aa48b4914817532b8bca0742989d3132359477e1238f8093d303bc4f48f689edb3e242378f869ed348f40074f639ed212147b24f5f807a199c8d6925b08b51f7e01e91ad0cce1f7a485c2b523bd1a5e45188888d2b3da47b18f651eda3d7c31d80651215183634b860d0d294ca674a85691d694c9e03281f31e223a5c7a28147007202cc3f05325a48604fa991cf891f1a15a47a253218caa137a887c559221d4c7e03a891ea63b193c98dc8e309dd4c6619d833d1ed91fa63f48840a53f4a7c21c53178e0e1a9a98acef308de3bc2989c7dd11094c4600a9116a61f3b4c08e8e96a61b48fc00a8071222d20f641e8230a60f44f498352eda5da414424290409013202441e530b9d6e12147585309a1fa078a983c63b0d214c1633f846aa6073bdc23c8ef2a6033bdc2428ef0a5ff40ac2429026a4b3496493652fd86ca3e02976c47908de4112942d1411f0523961239285237a3e5c46b88e51f321ddc7ca52e98a7610da96ac0390fc14b066be8bc106f2359294dc14d222d4a3e7c784791f114a2638a82e2818b031401647db8fb602ba89fc03d0c7644fc8d652678bbe0742927c5dd0c11491681982472045490e2779141856a44c63408ff8a2470fec88251178336067c1f99104a2231a1c235491f8cf211aa48ac1a925111cc6893873088a3) (ReplayFast.packedGroup 6 0x18229a2c91b10ea17ba9a1c395015d4d0603f9168a67f0fa41c9841aa27344e418a533d87720a52999c52b0ab54ca61da8294a64f059c0e953258b62181a991c3eb05914c663ec9318a63f0c1c435531d85de21aa98cc5b5262b176c30353138cf608da988c0d703a943ee1f4838f21f54c3e0298218a61b194410d530b8436086430d80111ff14c1e2ef81d4a607017c23f8673013a474c22d48b5836a14ec02088b508754c0632892ff8092087297ac4a7263d4bce898830b20994bb60d88f95105e027a436c0432262450c92641cd809a05cc0e181cd0ba10ce619c886ca20f01dc88352eb8ce608b2451c07911454ba631e80350fee1fd441b910b119608345b683c704ae4b8a003c09d000e027a971c66900be2db496682ef07c621b6155885310d94ae601b81b7257249320c4c53f03114b5608c91d4912b01e444a52d38cd21a4a965c2ff04194b0e435884904ed1c3e38786a6a57f21ac48887aea4f3193c93c52438cba490a957c82f041945ae029916a96e719245b952ad8cba015c798529f9ff2447c939432580a60c9410c83d7242d4a6e029865b064e087a947c0330362243a943c6b504cd4a16018805b2595494e0a6831f02e149462be849922210c86190821ea487015c948523d8062198c09092358df62386470809aa3bf132c8ebc5750ba13ade75b820ca35b1fec91a518584fe0ef27b4c6631ed145be02b8f34a21f0154887516b8ca244fe18f821ea2630c2c323820ca22f192421c505b8cd6416a82ec72309561a9a82dc0310242475282bc6790d4d4146179836aa09b46141c44eb79d6e056a825c66d045941267af87f4a08f04dc39182eaa08b01f479a5043a07a08ec30d821f043a0c5c13c82af077a0d548c0503d85060c6c10c503984f20ef215bc2b7081645ba814c0310236409e02d927d23a602627cac041061208327c3c4bb009248fa7b6c06906764b32768ced111b13dae17983f106d53d9e06d84dc9ecb01240398f349ec7194410e4f61808619247b08309111e1fb41064f618a7610ea7a2cf5f10593cde3a785609e6b19ec3288f31a4e63fe410f911f04393cb632e821e801f20040074f0d89723bee39186a69df3197410e4ef7850a087277ac1a90fcf1acc2b487e7112d3bc60a380b300723bc2779c07101493bc621392d30d653bbe02482189ddb46ac31e91708fd71fac44d845c9dd701cc0524ed1906e083275cc075094e02a275bc81110653ad602584b301513ac61ea85e503a53abe34888d91d5b453c21c4e958c7a1a4a748c89911be3a363348f2e98a720b41064b73808610ec1068537250d2db6334824904592a8e02f8249258d236e02092e8916f18ec95f875c91470b0c340916a913f053497591fe912b0b0c8984891a60e1d722a8c3f306d5152e2a8854a8d6701ac961436f8d660dba280c03d0a0120262f988711189140628088a1113e453c8de929e8fd305348c447df85e60ca234bc6851ff1198645d88dc84cb099431945a9a4b649f2005c0732485000e005800300e64a1422984ee8b4b1ad41b7c0b704cd002e00180731f16002c7c188f5261d002e7c1800300e645041b784ef0016129c7c744ffa27a1a321b7cf8b0016000c039914106de11b47c4849d1f263e1c331863b0d1a236c451850086df3e2c37d8f9286470fb420e400380063e0a002c6970a01000e7698f810006001400584bb1f1a3e2c005846d23d2225c458866111261ffc25384bb06460dbc0998e97016600f40604323a61e011447a801d00e23d1499184ff0b5216940d781a90a6e14e47c28f1102e20c8c7ca44ff89fa3e643908bcb035e1e647c2436f801619cc25384bb09fe0dbc7a293231f0a06bc559466189663e1a27fc07109fd03ce17f8396800b002c00184a71f11000e0058f8b000a20240018eeb1dee3bd4779866125e612c4778846d01e604cc7b08e8c828b0fd41de40f38c76221c3ae8e8d01e6235c88591bd08b623d40388ed1112215b477787891df503ce472868d24223be437a8247051a3bf46298eee80072024002800b1f162a8c25e8f8108da19847c491e9237a235c3ef800302324c3c7c78f8711ca18ec7c8868d051a1bd43f482ea800711b4330842723d2224c44d8895247a05147c7846d23d246f446b8895247a224c8a780650cc2239445b813316da03cc077829f0546000c8d6904720920a3438582e496db04cc23691e9237a235c44d884300ca2dcc7c38f450c7606040bf868d163608c437a839316d92dce55987891e8a15b47cb48b7a3d2224c8a78f870eba22da0a2c84300ca07cc03888f5261e2dcc0a280ef016622de3cd8eba828b453c03281f303b2066c0ce91ff028a0cd411880eb0fc222dc75880411d2122de3ae80391e611f7e3ef8f8f23d2226c42186611f0a019445b88911ec91f7e8f48895247a226c213806503e601c447a930f0fbe2dcc1238eed1d59326e20a871505d1314e20a82ea916f18ec123869311b2235c8a788b70eba01c447a8eac954712c47c648099da63e040028661154620225b9c07111ea3adc05980ef03b2066c8ff81451e6a00e43f54b6d853e0ba2551cf8b001611b4551836f8b1e002c2368f8926463d148f48f99112e22ec3c1878f1f2e0dbc7ca4aa380e223d49878f89084e47a44498895247a01940f98e97016603bc0ec819b23fe051496a8f1093d7))) (q (q (ReplayFast.packedGroup 6 0xfbc59083f909ea13f46c786e3278a50de8fc807b09d550d605e83ef02462c82a19c3f90dca1f0293dc76724f550c61fd91a10f861b7c93d542f874e0f741ff8337054950b632e9290869f174426584f0869b0d3c1d0834ca85700d431e890e82b714f4187815a96db017c5b64135894204d25b9d14f106e2dca973c63725cd50a697a864f239750948e554278c9e126c0409291123e50962f09176a84719ec99694218a461a9aa00c07123054e5e187820ca5db01b47b452e1887e131a96dd2db0459490619d822ea3d7375c6f084711bb5415e324804320ad24160368904a36f010c32491b6a2bf00848f550578872450c8db4f959c0606c492088349c0b19249764e038c923e526ffcabf02b22a7a6fec717280d37ee4168813030d37de31d84389beb457c3d94df38a0a13b26f8c391033923be47786d89bdf0ad42794dcb80a637026e1c0571b81156603c85589b731c6433d94068ab307240e282b3022d05ce6e88dcb02e601c40e381c50e32370c1b2867b280e36e40cd41739b9637446f7855902e6370e6e18dcc82e737b402381c70762070c1db85cd0776173c0fd80730cf65004939836b0ef21e14195855b02e537be2ac83b70776372c6e38dc31b9a07ec039867b280249cc1b58dd10e32501c3c284a703b9370e2ac8dd3047e370a6e5c5591ba6378c1268dc39b9637b46e84db5825a37422accdd11bda15640e381c51b8e01c40cd819906ba0d646e58dc31b6937b60248dc09b87173c6dc85870f3a16126dcc5cf094e12ec2c246958b7218122c3c7190c96415a2acc695015a15640228047009646e425b84a103bb173c0bb85870b9a15746ed81dd1bc11a562ac80451ba2012c2e6813909b515660bb85cd0ab21a546e888f11b7202ac47a8dc309b537160b683309b87173c25984b1280212742c381fb1b6a000a6dfc1c7039218b4317802c9b7301d46e888f10ab213b26dacdcd0486378a34acdc11ba115662ac81391ba107766de81dd1bad156626681770b9a173c05680a508da12dc25c84a100b201bc03985870d2a15742ac8dbf0cae370410e82911b6a37fc6e28e0303ba38126dac1f30cd236e46da8dfd1bf63bc46e14dbf8b9e17342ae81770b0e36fc6f68def03ba37c41218e049bdf380c1218dee9bdb37b41218dfe9b7f37141218dbe9b830a1c9cb45598b9e17342ae81770b0e37dc6fa8df31b8207762b4853b03522f0a0edc1db03ba4b82190c65b06410c9e2ac83269d6f191c1878eb69df7194477d541f905e46aa886d10d236d04d609a932ea83b071c0e481fb010200b28edd1db236d506e0e481c52833045c15d84eaa82f09440d5809ea82b090404d54138cda1bec24282431121504631b82490d21503e87f84029db7020476d540d90f20ffa91ec4930c7a093c91e540b909e21f282dc47b20b54c5e3258675262d502646185f0a80f192c35354058ed21612481c47f12054c0e0d685692605500e21784ea8f6b05643da5401838e0724216804b00591c1e32586b10e0e1b429ffc77106d54ff61c8832c8443014c110528d80ce4a32384c7090da14fee02a9216a7f3071c0e1805302d90c9e1938172a7ef1ac48f14695838e070c2e685cf02da1a540b553f58ff6237c9f9c6650d254fc61088292a7db018412593eca7df09149f6c1b701394fae37b868ea7cf4f9c10553e9a38610e2002c00508714f9e41a87fb000d4f962f493c8a503159419a805d034a4a029f1c57b06d508e60fd8238a7c3139c26f53df87c2100a956c68701024ab29eec6c30d9218ca9edc5d726c54f663b881950b114f5e2018f3790be21ea0b4c1691e6d4f560c68193005908861938220a7a70fcc0ca9132a7a30fcc0c881e8a79f17dc09193cd901e233a9e5c0df03ad4f260f293c7a2ce17ca9e2c50909e143768668e7f08ea43723dac5d90e861ed48e88544a787475c27653c18b6218122a2c5290b2a15129dfc76b07ea1f0a9dec3c326f14eee28584da8443196c11053b988d213ca9dbc3f9276b1da43e153b38f921da491453b18ed24aea9d7c07b08d54eb63e793ab8dca4eaa439c8730f654eae1fc87c4a75303640e853a790a20a929d2c685046d4e8e1f78416a74311a4276539f8fb2181a9cec07923014e6e12b8225054d4dd69ba8916a7330fac1698416a72f195c10e53958bbe48ca9c9c25725851cce3998534a7230d6403e9168a71f0f3420d538d8fa618229c5c86b109209d29c4c5df268d4e1e1ca841aa70b195c10d485590522152954c51f0bba4aa29c1c7cd22b14e061e8841aa6ff095c488891910a2213c3f882a704ea090c37f537d81b2451a9bdc3eb05aa10729bcc25704ed48b63e5860690b3177c916484d90b22132373c5170dcd4dde3e486e524491b9e373810709e14dd64538544a6e71b2c3628632a45b1f5491653718faa144c305536f87921d0c3d852a785b64a9a9b5c6e30e51034e069936aa6db097416781070de60fe4164536b818e00b29b4c0fb01754d9e179832ca6cb1954948487390e6246a454c8470f61216e18a885b11514d8e2009361a2321eca89cc3c922721ec29afc85f10494d7611b91570dde13ba9adc681046d4d662ef81d2a6af1b941fc82c700f20b229a7c3d7269d4d562978154a6a709048355351846603fc162534f8bbe4c429a6c657043d4d2e2958586a69308941a453478a2a) (ReplayFast.packedGroup 6 0x3e2c1218fa084cb44bc13283bca9232d448cd8be0a4d30f841ee8c8a9307013c7b1477387be52fa350c07924e505d64c18a7b14ee05d436286cb298a1c6c93d92288d373b5c6688d3d1aea4e74889417593060dcc9348d3d19a2530464a80e90f920f9c371850f14ee29ec0ba92290f8a1c9c3aa83f50d421a6c6ba8633044a1dcc6cb85eb030a07949af834ca8db089476a498386e60f14a3686c50d965314385871d0e360b448d0922928061f141ed83f507fe21dc87e927b130627dc51a949114c5531ea1a876124f6457ca6354c99da63b8c12782431c12522c76a54c7804a045aa62c50f0dc6530e35287c90e5553063e49442a97f0f7469954bd82423a6a474d475066120c64748830a9770ef489782610c654d5ea07919aa4d30fe437282d104ba44dc9ab92690f8d51b63e486a50dc651b2a5cc3d3062e40e2a5ac023033d527e03781ea84a7094c1c88cd1176e35d404794a1293d134e2f281d509a63ed2a4fc2e91a7a0894a4bce1f1f36522e039918084a7094c35c83c506e60e441cc887710f221ec87e88511226022c3d787b30e76174c2de85d9292e1e6c3c1948b296a4aeca4f843f28fe156c2b08b5117e230ac2958157011e311c0c181b8a93f0f14a4f8d17178a35fc6a5919b07ba095c1128ca329720a9aa5ac6b9078a0dcc1cc887912261ecc2ec94970f061e6c2de887721fa0e4495d82e908122d445f88c2b1886466c047843f02d22f8470f83fb1de644caa45cc4b28fe36b2855c2e71f8521161758fc284a70f141b9839129160bac1cc8879122642aca5094bb1f861e3c12994b51f75094e1e2839910f2244ca3f949f2966023c2f2839910fa2114406887912260f146818cf31a2e08942ec82530f661bf40938505017a137aa5dc373073221dc42890fd05d6347c6738d871aa20f7412b822529223f0c1538cab0f0652e636994b787f61f1aa5ac6bf180552ce35f8fbaa93f337c65a91218bb24482a46c16703ad42ae5e68b870d7e42ac3d98b510f1e1764a3f8bc4a9175284174948b1f763f0c3cc8c4b1f721bf48ad548b87a6179407181d7063e0a5a378c6f10c6552162f09484a8c7178ca3151559abe522ca468d270d72357c1e2918710f2212c48987b30ba6176460f8d67087e102467e9379017a4552a46c6b9078a4aec3b4876b1ad6355c1ee840510f221ec489808b0f661ebc2ec873b1ace16dc21f856102ae2e8c1be81830372023c661548b9abe0f14a4f8d5f29161f245d194b307fe48a443b876921fa52346b554b397461f246af837d1aae52c63b59228a95f1f248ac549fa93e35bc67e86bf05d63eeaa37c5b728dd52b63b592baa9570f7442354a98bd60792a53c3e103c9529605e94a38a0a467aa50d2bb0f064562a4fc409183d5276071949b8a0a137aa4cc3d701c60a62a4bd159292b0ba47e1549381ce4412a48c0e902fe077aa47c6eb0d6d5236a27944318fd522e1ef83e11a4e515463f548987e60ef2a43c2610d6d3bde0278ef6a90b10fc26c532787aa4c9aa41c1850bd6078aa40c3d302ce038c0eb547f8b6e059ca37547d8882197aa3dc37d1fad51e61c38398a8ef1afc80b547587720a6a3b7c7650ede18caa39c2ab0dc3214443b46dd8dba1b84319455185e61542a38c3d503a551be21f8560a8db143c393546b88be162aa13c37d07fd1406237850082b700fc0ad54238972508a976c47925d950463349410a7b70f149ed53ef80be4fba9f6c47f27d94f9e01d93e6a547019c9514f6988f23da245bc479116d224624288909e6711cc7995215802648529fec74f27f94b9e33192e6a83b5074a1353f38c724fca9cbc647272d1ed61e487b4800f00c40034aa3892a2a8a82ec64f20b9445e01d911681e30544078425b83ea096a264c4290991469e0d391a6a8931774a24413580ea04d2a34c043222d4bae03692eaa6df17649b752798cf249e2937c48b24dd06260208188a8cf01c48ff531187ae4c42993c5e3264d494603f925091ab013446a546587da44128d7c847235d22fe0e188bea83b10bca0e4ef980ae3be2888c0812221483602b920ca8c7074c0ea80b522c951860b281d6a7fb0bcc0b393fca8bf22048c3545d8a0e13c2a2dc3c307fd51661fb811503d14c8699084daa8af1dac1b554558dca1f248d05335832a4cd2a29c5dd0a0e180a3f1c7e303c551461bd8398a89f17ac0c081e2a89b16642fb544b81ce0792a23c105220951161fd87c2a8871b8c8d0533d87a64cf419554358dde1d9c3df53c387de50d46c683f91a6e0fec6478b2101d20f6ca2194451b1617ac0f28827101a512c9e1860909ea048a9e1d44b07f60fbc64783db07f234dc59080e9288a362c2f581e5104e2034a2193c30f76511aa25c3ef28864f0ca1a8d8d017a512628384dea88b0fbca1a8d8d0f965112a23cd37191e2c84074812309ea50dc26f5445a8860fbca1a93251b19510e1f794350bba3632a20c7690f7d4f0e1f794351b1a0fe41fd85dd0a0e4f0ca2084db286e1eec3045437a86e13c2a20c3b70ba24d942a487cb0c054f0e28385dd07f20fec1db80130022045c27884ed0f764c149e18602a87b01542ab9364a86b0fec1d585ed287a50d4a1fc5e503a950f61f78c2ea85b137c02b85e1285950ee3748632a873142426f543587de323c1ed83f91a6e2c840748d8d0bd20794413880d286a)) (q (ReplayFast.packedGroup 6 0x558e29c90b29cb3023c72c5561815a387a892c5952249557e3b8819506d555760bf834aaab705dc899548d8bc65232aacc6e32a39555e1fa87752a9155569ad9157273a13caaa9c0e30a1f179426f41118d4a16cc287845f098a12f402580a5022213b2362c4090d895546047809119b13a1672082431d09509e1ee9426aa9f011c1945511aa220e1c1be8cc8aa232eb41bd8b74a943023c0498bbea3cb47943a246c58d8a528436283f92a220bcca96876b01120ad41b4551182320bfc3658b51187a524404880ad1c411b16362811905d20bfc36580ad16a244d45f8549196a20df461546c582321f24a6093b32a761b8c91483f5274a3eb436283730f0e0e64808887721fa5444a4882490e4e38d428780ac8d8b1f2491483331eba54ec1fa93a51f5a04647eb86c5067635ec0568cc9012638d2aa6c3c50f61524635c9490aa971dd43e355498dc61f1aaa3d2052209228e45184eaaa8b0e741ff5431a3421b6ca18554389c2526c92155418dd21ada9ded40b27795446a888cbeaa7f0804195553d8eaa4aeaa64c3fb04794c4ea6493131da954ee37187c4aa7303a4a685537a8b6300aa9ac6d30eaa52daa99ccbf01d23162a98c45f09dd54be2e584e0a26f0b4412e83f90dca50cca628685226d537637994dcaa5b374488f552b84c20ef2a94c3d304261d3419554d1838243f442894d110d5549e1d983ab0659549603780a8aa331dcc1e2840510ee43f46a88d871956347c0e081df04ae5464a7f55238d7e095c13a46e18dc23542a90c0e3039d547e109874d065d54763e49224aa371daca5b512ba256209a394c2e10e5154661a0886aa40b0444902551787fe545687f81e29dc72174428822506f63b8aa89d4f707fd544662c94a919c5543e43b90fd17c252a4623550d87ce0792a85c5d9258b244c3d9411382264b12a84c1c705ea4472a78c6a30e9a1e92a65c10f29e141ee83d8f7b067642e29e5c1632795531e69e8d7519a24e74a61c37f280545568aa94caa95303a41f394a8a6bb4e749ae549d9db24e747ce5403844a3e728aac6e30d4a1f2428d86cd0e4d3b8e9a483a705491b2ea4e915502ea09fc1c595090dc6143ca6182e10d8b1f2491487610a1e1b8c3528727286a500c36286cb26e6531c4fb8a3501d23b8c76c950b1dce1e9c2d9819d1d9e0cfc5d683871991542e3b38333046e3b3c76a833b048e3322a84d4c104fd541e1e986cb04260a6aa7fc3df230e095c9d3d3a710ed53ee0ae816300590e2e1fa82f30d4a1f241c592250ed653548ce86db0dbe51141b4836b22be478c015819aa9ef43fc0ef54eda1fe1012a72d0ff03c95276a57827ea91f06147a4546b87be0f8463a52a5a7aa44ca370c0e9195509fea47817522aa09fca4a86e10efe0ba4370876b0ece4a94174946a847b08f403c9104a8d708dca7d46e1878a52dc37087b70ee6101443c89130f8e0ecca3583ab05ce539c195832d00a63d8c952546b85d21024a7252a59f723ef437d915a8f6f0fd43e346e19aa232ac1ef918701d221dc87e81df03ca05dc2f58daf052316cca35427fa91e0f140ba91550da652543db87bb04fe187c351874d0f4a16cc2db949d05ce0a4422085050dc21dcca768405038a21e448992a50ba2136429a8657029e0cba370c61b05e60daca81836885230a443708223231552763a686a3042653f213fd15502ea523ca4a87bb0f6e1b4c1e2827f05ce541c3b9840510fa1fc4370949d0d121bfc9ad86bf19e6340ca7b8cb4a93b0f143b9840510f2244ca7387a50b6616dc95294ed038a5264a7183d529c9526617b82f50a6a1742952c3c50ba61ecc35f94d71f5d1b86148822329f50a4668f8d5107be095c8c386e1054d09fe3dd87b70da60f14a7f95070ee6101443c887d12261fc4a4e82910d121bfc17486b9267a0ba413f4291878a1dcc2028879122652743d285b30b6e0ba4a7681c505220f4ca79832b065e0a4c17a804d25490a461e28773080a21e448983d304fe1ae414082910f660ef42e9831903ae539213fd49904fe5394a6fc5e529355266a4c94e4a93b1ceca6f87af0f621ae42e9949caa0f0bcc1b583692a0b1a04a81c07d1ff153fe1e986d31aa20f7c8c3887710a253fc174935b29f5540639d874f0f6217646d654ff85e60da41118c4b054e070c12a83bca9fb1b3ca3e54fb9aa2361c67394f7844a0dec833548f8de645540ba948f22b24aec3c081ef05d6536ca7b54f98ba6449aa7bc76b06663ebc7db8f47035e2eb4a7acbc9030a2d9aa79c3b9075e0caaa78c109005953be8999129033d53b60ce8faf1f823d1c19f8c8b975a360c0c08c8aa9cf1cec3a794e6a9d717643d954e985ee1ce2a73c7af0f621afc2ec8d16a9cb2fc45a883871f5d538e195832d00a60872a6bcd0306fa2e1aa69cd8706fa2f32a47c6f322b2523c36386cf29a5523ea6b825d291e4564a69c5052576500c3bb876729a5538627084a909bd537e39d874f0f62176462154d387a60fe4a69927b077607e419554dd87f252dc12e811528b20d9416554db8ed20222a6cc2f50059535e10986a30e9a51f2a6ac74d0f41534e1e9911d225e0bdc31954d1854a0d040ef5491878a49a4201887710f243f448987b30b7a524461554cf82ba00b2a66c5270ae505d68aa825302ea532ea5786e30a1e0b84a6154c5858e1a8416454bf9fea) (q (ReplayFast.packedGroup 6 0x2edc6cd8d930d7e17643d9891121fa513c9d88d96909354e40ba8be1186a524495d93b10666523c62346cbaa72022417f81191a1a1b2c08c8849170e31a49ce817f1c423d2491c91b4ab3352bc0ba553982ea0fe41e69574aa2354446ba9539176d565e2828558a047408c165559589e213cc28292b6ab27098c06680baab230f741ff557f84da1ebaaa8c6510c9a0cba9ced39d170d551e0c1817f194d54662d6852b2a0310fc8b154ff84c602eaa6bc1fd03f60b1a378d2130f5d1bb637686f0a99f14ac2d685e1087e156aa62c191031600b29e5d4a104ff38ac70e82431c3505d69e5811901120b849e5827f05fe04649ff8e1f02ea02b29ffc11902ea5284aa88b74a50f02e494353cb872a09fa9ded3bd0dc14b0ea4f80a6a2ab17941ea93ca9c8b14cc2e84849a9ae3432414d1272a8d1b861e1840484ff45541ea81c304fe0fec89784d3ab020dbeac794ce84ff0464a8080891c8a0b9c13f882922aa0f540e18faf1b9e1b849ff825707961afc7dd84d30bca13d40ea9437017a0dbc3dd88f7077a212417682f32afe49a496153ff81123434634918729ae21dc17983f521fa4ffa370d5011c8a022413f8d1f0dc2366ca7f94c52a31560e412808b0375533e99383d50386179445f9215299d4ffe1f380e92952077c68d817727fd09fea80915507aa022417f811919e6354435f8e4505ce34f47dd827f2b06134aa80c7c91051533ea679470a9cf539ca80555f87e6557aac7c1c30bca449aa74c74f0bc653a232dc3290cb60cb2ac2c73b0f5154fe3718509286d54e61bf8cd0aa6f01fc0cf548985e65222a87c84b2a7e1f92414c08910520464ac74a778bd6165453b54e982ce440a414d15507aa55b21d4c8290751538e195865729c5422e842908b0df6421a8aac0890232300c6089585186a45541738faf292253a4a7f94c587ea088cab95155823256140449155298a304461a83df18060f2c5f09537080a555ca87553787be300c12b8c2b292254e443b9536ab1f0b847e1558d8cae44eaac5c077033147761f791dcab131f34ab2553f85da54fc1395585879a5612881c5af2205561e26c8051240d56161f79574ab0713ec6a2557f85da0bcc43583e31ae955be88c8404a9d3039c074912317c1531e369951ca98b0fec89986e30a1252dc95b84eaa93b039c9e2c6e3278951b62f084d8a74713ec093539d8122344a277cedb09dd4ca61f388512ade0aaa722c0891c8a046417283cd2745391e126906a9c8b0f341f793289c6f391471b824d1c8d4d4ea6380a8a6531f5c20d51dd8fa254ea819c5290fc717ac3f15023a52e13ca71cce3920664d4c72b4e399c7209241279022a26b090c7ce4419a652106271cce390486390a6f7c019005605b2362c3ed0835032e06580ba811302241fc811901120fbc17f8def02ea1b1469e83fb192a03a41fa8d7519a244d411280ad1c3a4e747044def8d8a02241f78d3d07f6325407483f51aea3344112949d176d29ee90281ea8d6f14c43b1874929d11a169b986b70c65044e074946c822308947d6408981120444a96808902220974342811294ef14a43f140898222044c15a8a770ed6022253bd297056637ba11ac6f30595044e3628235022229dc53d825d2a121bcc1658113186944d60478bb68227553c08946858de64aec34294c48d3711cc7394235872a08d215ec4e90b1508d611a8110847b0bcc1b341118d8a044415e83950d360af4abf839104791a6e69e8cd1192a03a41e981190d36374476b82f3077a2edc8ee9134aaff1b14abf8d3d057a0444ac18391222635d2ac1c6c52afe3342a4fc071293d56068998077220955fe1ca82bcaa9f0f4c0b180dd039d525e02280a4a62748140f4455988be13aa15ec6c5022215641e984171a7a04646688faf26260bcc15e836b0d0a3fe403c93d11dae03a464a42bd9f5e4c4c179807d1ff219ec7dc825105794c4e1118237292e19ec1288fb88ab30f4c20b8d3d07a6105c08c8cd122263ebc7cd8d75048a0bcc1b382bdaa9e387a088c2bd02221b141ca839119a234f4111811923024e7403e81e9192a03a42ac94b926253a167428e4a82230af41c8957f057a1b141ca8d3d1aea089408c82e9176e023c70e8111192a56040748ed4822302b48998ef300e20054088819eab0301bc08b801311e152062f19480aaff0af4362839519a155f60098116a87750d4a1d87c4aaf755ec12582451f0155ee70e823f1c350af615e83d32aeb1f3420d54c389f6049215ec6c529860af2a63c6a51f490af669e8c9501d233441e98119176e023ca6382230ab252741799575057a3822a4eccd11aea0dfca4e54c7976e0f4ca6382f306ce553c7048db1077a01dc12f8116aa9f0f4c038954f0149531e6688d3d1aea531ca365579a0e6392c125902caaef09347c054c38d8a334408c94c3047a0bccabb836b0d0a3fe403c81e8aaef0bccaba81c507a606448c89039244555d61e98eeb2a9f0844aa754c38d8a071453b8a7b07a6530c17983692a5654a43b754c38d8a34f46688bb7298635d22acc5591b6d55ce17995718ed60da2ab7c6d30f8923e6038819e901f0494381880f11f155b61f7841a857b0af41de556b80fa45028d2c07723491f069ad93a50f8155a603992729d7b3af472a811b1dfd559e0ab83308d8b0ff4362481b90ba206aab2c76b2889) (ReplayFast.packedGroup 6 0x90c1278e369cc738f412882471c6d38ee71d8249204938f671e8e63047e092c71b4e63a0e209047314e3da07640ac1228e3c91d30f4c028805511d139367da94bd1c3d390e726906720d609447214e4daa8e395c1238e4caa8f09241229086aa7f08fc7c154d987aa070c89794d90779446688c83988d9b1b342849552aa670f14ab7954ca9fb0364a1f54f586fa4f6aa5ac5e52a7e137aa50c5f522ce0792a48d40f03c94f261f393e4907f19b441f534987c64d22315c62b04cd3c0e2f483e127912b961c3837d15c92cae2cf8b2a8adf179c2b74ec39e06398408d8ec2a91f006ca5a49fb87ce07044fd53ff8e8e4ffa9e5c0db0a16463a9afc3f3288d4726082912299170eac3e14361a2b20d848af83ef277e4ed40ce8c8a90c30f9ca27436181e22bb45858b1507de1f0c3aa881d0da64efc58e837705de0f8c112934910c2214c15382a904aa095c0738aff079e0d8456f82ef22264ed459b4361838a0d840f44a35a43a1372191ca350645457e1f6944693f743f442e886b03be0a841a340f1811204647ca80f107f25252078cf9501e204648ac82e913f61f0a078cf9501e2334462c8cc307820f848af8cc906ea0ffc43b90fd29064ed4671515f998633441e08c59233a338c2f591592a664402426c84d06213e561f793bf0f8603c49da833319173d74362c6c51915371e1f295cc952f1ae4aa94a67806e3e5217ed5c105fa18ca527c06f2afa029a1b0c361077928e6011958a8d8b551ca7a40f181e23f0a0a8d4911992330c1ba8cd081e30fec07886c52b0244cc0a8873587f655949da819e82a30f5c0e18151029a09ec0e746c58d8a0464ad2436186c21cd245ec3dd11791b1607883d10d8a0e5451ad44507a21b141fd913306ba560489191a103861cd41de82c104f6073c9da918281e303c47e149fb93f602243b5839693f702247d793bf292127de74d8e1f02363b5a422c0490149008e011801d022d1df689391c885fb457c013811683bb13a427384bc81e30464078915905d103c642283ef059a03c4ab6877d04f21f0c0fc839307de4ed40ce837301121d543b087890f0e27eca1d83cf17e20fbc0448119042a19740ee95e10986131c271881c83bb523c05282fd02d601d41de81dd1b8d1df61f787c3108a0b341f7956d07261f041b980f1276a0f3c04487550ec21df43c389fb147204644fb95c1287527dea1d89f7146928e65f88a3904fe53f4a504a39823253f4056417382e60a6a4fdc9fb149e28e45338a9707ce4d7a078c3ef276a211416683cf17e204640e2944523425594a64956d0f121e1c89195812266139c274819f01e200541de80a504f213149e5556d908a0f3cab655a5ab4a0b9aaf3c3fb0d4244129afc2ef26bd1cd60a8873505f9444e1f2935e908b04644228c3522b20fbc08c82e5015e1f0c1ad811917e20b9460891132b3a30aaaf2c20319a154860e08be0a8c30f5ca9040dd8bc60f5c06e9460abc71784a4d55e1823202b4a508e34abbf0fb489955dd879e4cfaa01c377280521161fe8844abb7339c1018d1ea70b4e1490e920d04a54afe99086d084d70f1c135830b06024afaaecc2031f050c561e08314abaf19a433686feabab0a3417355d3878a1eca3b1c7630a6216128bbc5e322ed57464558570ab9f05642a255cd904a217caae55cb84ae0f1c3f2432387a20c8aaaec2ef06f25572ae4c013004605c2ae3c7af060f212c3f2830704e9571635f83cb122657142e187b2ab8b095c1e5884b0fca0c04a914829838644bc2f288bf225220a279bd5911e6e0d321a4c2ef07ba564479b8348ab8743fcac848bd86ea22f29ebc74b27ad27de89789f701d236daae0c025003e045aadfc3f52b6e1ba43e355ab8ed256aaadec76b0f8d56ee1bc834aab731f3499f531d87c64c72adbc6330ede1bbc3e355b58e6e14cc17e431385de0c4a39cc7810f1a1ce289cc7430bb2056489c55a382ee568a970c5b725c156cea1b9438ab63117c26255af82b2310aad6c4e703d155861d382ed2ac156ae2d7924aab531dd495d55a7830206eaad2d1a10576448aad1c0910371552e1fa954aab4343fca41559fa906311a962d187220221e42de92c4ab3b0fd43b59196ab371f24ab2559985de35d2943c52f0a5a0bf2160c2c1250d55861b48223054d1ea62db87a8aa730f84202545585c25154175550f8ca2087aa85c2fb23eb1d1c8fa42ad8092087a154c2ad07460aa29ebc44b0cbd22f69eb88bca9d71d2c3a386eca9cf1d2c3d454d38e224682a41c3e529053cb602b8f2ca6bf06142f5834b26be078aa48d4911aae0e046ba549186ee0dec6af548f802a007405253ff8e9618ca89ad1351f994e76218842d0ab53c061388fba9d833b0472f811b1e0121261e1827484ef0f0c13b46cb802205b20bac045265902260ba81ef0111094e2f084e0811305d4a5681192b322124365825301120bfc08c82eb27fe5582424c3950d970224a9c95990d96340c6ba8d87079649a435f8c2b080a4c9c43c950b1afd1b2ea9c95990d960f2c4249327273a32545b38cab194649a41be86bf0bb24d8a9cec849264e0f540e186cb07960224a9c959902ea0fe40e083e5273a101443b887921fa244ca7385e503aa074c05e950f04aa0ef418c948f1f0a09b43d985bd0bb2466c5e2548f8796534c1be86bf29d62f129cec3e50796))))) (q (q (q (ReplayFast.packedGroup 6 0xe0485950378e86434c858859307020ddc6cc87711aed3e56aed8d6e9c2f0eac1d692b722220d9a5f7d04109164a5c81b824120dd2be672d85391cc910663bf87850ef21e1c35186510d3e192c3278bef08323e5457c933301592be670c8af92c4214e48e18e1720ca092c8604e179c82399411f8e4906ca385c0d78bc0a3871674b134af99c3214dc9be8af92386369c2d09610a387167461f4f9588322fbc327864b0d3e194435187870ef21e143bf96171c323e548e18da115f258a46d651c3a38602bab10d6211ce13e5670c8f952c5558b63b48da4a15f13d4a365041891611fc857824b2081582eb058e41047e399ab05d5791ce244442388e7a9f2b582cb168caf1796165c7ca562d978236942cc8f95a62a3e52b15cda1166a024c7418da128a63e54b14c5970ed236aab13d4531f29585e327864b0f0e1dfcb129333ac2e4ccab12c6a301593e567ca8b3aac3304cc26e5611978e2f342ce8bc0a667137409980ae88331dfc3c380af0efe1e1c328864b17de1064b088e8726664202841c043047e5864841960f906a14e4446843c88331dfc3c287870d3e1de431a86a30ca2192c3278bef0832583ab0cc20f047e0c2c8415079a0aa41e411f90b6a3871784a36813709c1106635f84192c322be48e18d13170216642cf8d112c16343a8e1d1c3170e165c2ce8b852c162e0ab11c5e10ab5470e2d185a10b36345cb058d1a95f3148475944198d7e02b420c8af9238632bc55251c38d7e024c7388e411cce3a24725c0430a720c2cb0e4af9815a1afc5c091c315f1106605686bf0832392ca2996232c4a470cb1384e10bca2d2ab13c0e316955896595960b1659588e7ca8b2e9c970b340568e4b09165886827824b2165470e0478e711c82399c74480430a7210d41c291c29c9739c47208e6708e208fc73d8edb1c95587e7c590cf21da586c02185392c3b470c21e561b9f1643b418590b8a10342f4830823f2101585e09c80aeac23418412590bc9c3342ec70c9058ac1f2fbc32887870f0a1dfc85d9059049608fc741907d21524cce33b807324e61dc497a927f121613ca70cc24b1d0533760ba813909b9335e82c824b21752fbe3c2877f28a62fba365c01d0d9532ce2ee922c88330f3c20c4cb1815a32be65781b7091642ca657ce711cce11c40d78e7b256e38625f7c77f0f0a1de43c386a30ca21a7c325864f07fa18d4b0796172c221afcb0d8bef0a6e1da466b4bef87fa584435f961b195e32cc0718cb10bc2156c2958bef0b2e2faa659c4e10bc232c666a876919b932be6578cb10b2e17849998cb2ac373e5465a8aed2c33036c16c8296ac2f434c87996150a6e434c3a1853f217641641fe8043041a20cc41a8869111a51a41c68f432c263a0c02380ab015a00749be816cac2711d40d590e3256e3df2b07c77f0f0a1de43c386a30ca21a7c327863519b6339cb09961719c243cc3a1960f1989585e66d8ce72c26434c29b9615a0b243cc85d80432262450e8a1843cac2716742cb8ce12c163392b08d0f5217a418486a830b008621b4238913121ca20cc95b88691efe06bc1c6560f879a57d420d560d96ee33842cd85db0ab614ac672560b8bc24cca82ad05508e2413ab04c3af07561a8c272902305961dc488852a587da4a928d7c3c10d7e46bab03c17f07ca398ab02c3c50d7e4d8437056038e021fc446455738dde13aa9bad36f0e864dd284bc0792321424684b848d09024242a7fc3912ae50e2e1c8838aa857093ca15547f8e9e51fa9f6c03527d948560e1921482eb04cc0ba53fd87aa4ff29cbc03f272d043608694feac0300d47c552e384924b8a974c24925d120e6036883883b707040ed4873878a21ca778c0671de1227e03b889e922b109448a4df58bae37d25d9cbb31b12167c5d84bb38b4616745d954f587ba53d2ab7c57d2add57fe73684851d0157f61e2921a877f0efc3d955fb8bae17caafcc0e9279157de1f0944eaa1b03a4a86556f80fe11aaab6c01b00220392745ce8b0be942762498ae8965b55b4557859916592caeab78b2aa12f425c23a909c99af337466a859119ad33762ce859719b91a1631982610d0956968708e579cda56947404e51a60a01fc0f54e4f9cae393c2398e50abeb0ecc1d5832aabe717dcaf8d15d073157be0a7816c852b07e414a4f019e023e0aaf6c4c1085a1104319556d8b4655b28f7c3cd23dd52361ea948c902f14bc40b55eb812206f2af4ce1f1f7209247cd55e1891a432aa44c1c5291123a607088e909b92cae5958aaeaafb53ec0e950e1aafa434423a90e0852b07f414a55cdaafa39b4ad2c4731ce955f6240848d218955be2d1859d15613cce0308f32aadb165c55955478c9a194419554e58bae53926c8d547176616646c855478b3e16445da54e5878a45ea474c05711d152f6aa982e0a06340c483482411ca900163208004a9770f149ef41e18bd21fcc0f040d581aa00b240bc2f5102d32ee1f38cbaa5ff195c97f53c78bd24f1c0f0469780f21a5a89ad1351f09459e0098011022d41c6a5b83fb256e44ca835c3d3297540ee2c8921a8f6f0eac3e34697a6ba1a5c3db502b9db23f2408e8e9c9c1338248158ea30236389a815c11d023e381a812c0751dbf01240544e8ba2ce078a704cedf1d1604847044e638bd24f1c0f14e3d87c2539271dc2f3028938de71e8e631c76) (ReplayFast.packedGroup 6 0x8fcabc8e7b010249ca0a5c77f0f0a1de4325864f0296434c21280f502d2194431a867720b243cc87781f1047e010c18586bb0d7e42a483e820f121655a4416883521e21dc444692f5087a438c39e866b11a1052e07a81690c9e194435186350f0e1de433b877f02961afc0ed90d9209e42bc11f909920ea49fc0ba890b06ca55a47848ec921ae3de43b8806300764bd410790c9105a15a433591bd08b9076e0b4814b0d7e03d4113864f0ca21a8c31a87870ef219dc3c2877f090611c4b0f81db0ee255a483c9083205a4adc09a84e509c6164c75d8efd1ede01a4831803d06760a8c336843d225a08c20edc4710c6a4bd48378e4b21cd052e113864f0c9619443c386770efe4354840847100e649cc872877125e903d6113864f0f0e1e143bf90bb2166122c73382270efe1e143bc87870c9642ec32790b308e2120c21281690ca21a8c31a8253217242dc81f90bd2182139495b92f5026a07c402186bb0d7e1eb43d58f051eee138c3b88ec5087a018c05990bf252e22143ee9073100a13240a58149054603d412d81da8e7f3e147ce82411c411a8612e864b0ca204d427196090535164e82790650a72416211ec2711c59089e0b484190c9e192c32886a30c6a1e1c3bc86770f0a1dfc5f78a6b0ed6089c660859306f63552113c76b0efe1e1433b87790f0e1a8c328864b0c9e10640b48bef14d6089c6638375216642f481f86bf20ad089e3b581690efe1e1433b87790f0e1a8c328864b0c9e10645f78a6b0c6a0e0484790b3218242f481f84250e7e1aec0f89469110a46f446886a120e6089c536856504791a863509297274a3c1485b82b524fa42fa536c2410ce6399c97a90b694d718d43b58a6d199a356c53587551ae20ddc17790bb2166430485e903f15f21cfc35d8d8928d21784442855b11a214ac1138d8b20e6579c8898c8e97df18d45f78cd31ae2333417f859306fe2ec2669cccd0ee20bcc6c595290656341c70b86bf21de4394840856906ca3dfa5f7c2ff0c6a164c5f78cd3070e1dac5d44cd38ed6331a5f7c37b06fa2dc22c9d0b3217a40fc35f804327d1094e57c90ba847b1dac3b48d7882d3106434f86a30b2605a466d8d8f06f61dac6be41698efe193c7f285930f0e19443bc8253065e1dfc351864f02d208f45f78471091614e46698e791c7e582c11f8771252e3922669d29300e601d483b823f20a52fbe11e859304a61dfc3c287790f0e1a8c328869f083219dc5f74cc58bba4c925f7cbef0ee20bcc1958e1706560ec4afa90e31c3211bc85490eb02724b925f7d0591c3208fcab4907c847b05a43bf87850d3e08f45f74cafa1c64adc94b8f7d067641f25f7c77f0f0a402211ec59d28a6339a0b4c64f0d3e1de43c28bef090611c42458cdd0efe1e143bc87870d46194434f864f0832094c2c9816906f608f43bf87790f0e1a8c3288253065e1dc4179832b1c2e193c32890df20f239ec0398047216a427a5f7c77f0f0a1de43c386a30ca21a7c325864f0832094c2c981692bea18d45f7823d0ee20bcca94832b076258541c38b8920de43bc85482711c324b940998eca97df0dec1be8b76847b332c1c38bae82d357d46698d9502d22ee404a837f1aee1dc46cc859b1d0602ac03880730479164e2c9877f0ef21e1c32787850d461a7c85d8cd71b422be6ab190c08b27094c3bc87870ca20cbc3bf86a30d3e193c3c290bb19ae33842c98bc7216632bc0238cc48b27164c2d08bcb0ee22fbc57c8047198a42ca670cce10b422dda66ecb772c1a168c6734cd78f0a193c12981690ef21e1c328832f02ce1dfc351869f217642cc61f8cc588e2122c85b933b1ccd094e34f841919ca3584662825306f61dac6ac42538f0a193c66b869f0d4633946b2877f0f0e192c85d90b3090611c424590b9216e399c09a825299af1a7c6728cc5083235843bf87850f0e1a8c328864b0c9e35a47328cd72ac642ea66bcd691aca0dec6ac87711ada164c869905919ae14fc11f8e831e8642a483e804719ba4cb2732c69f0d4633946b28cc5083235843bf87850ef241041bd8d590ee2470c6b64ce58efe1e143bc87870d461a7c20c8ce519b6363c1c08e651b421d0c8604e65870242ecb168e650b322f02732d3151b4d33963bf87850ef21e1c34f864b0c9e106467290371e7642c473250b5827202a2858c77f0f0e194432787850d4642bc8589333217542c63bf87850d3e10641bb830b1aee1dc483750afa1660c2c8274e659cca0ddc6bb87711b3243cc2cb93151b35399685d90b108e2122c2f0946d216a399409a84e09e7740dc3bf87790f0e0e04860877f0f0a1e1c32586a30ca2193c81b83811e7540de3c2864f0efe1e1c35186510d3e192c20c8cd3206e576c66583751e7742ec85990af1e75576e3bf87850f0e1a8c328864f0ee241bc18590bb21664cce2418f3b88e2122c79d506f8c9e194482c904f20aa122c97a8e40a06f1a7c20c8cd320820dd43b58cca99cb1dfc3c287790d3e106481b8cd319c21d0c6728ccb06ea4102672c7712386339281bc77f0f0a1de43c3869f083240dc6ca874320de0ddc6bb87711b32470e2c990f2a0df42ec2ce94531b3540de3bf87850ef21e1c34f864f08321a8c3289037070242ec241847109163cec820c77f0ef21e1c8604f3b9cce42e481f90b7061e01d479d80470a1602a281bd0371b2a)) (q (ReplayFast.packedGroup 6 0xbcc1bf89a68bff17944e545fd8bca14662828519138a272c2fe842f085a12fc25e8689010a10bc27584ed0da6039c2ff880f125917fe0968fb48bfb174c21784fd125a17846f98f43020e26e40738953132226742cf93c88a3317742fe85190bfe16e491645ff8bfa26cc2ef91268a33070c4d985190b9a1a522fec42f085a3c242fe91eb1bb611bc2fd45fd9e0a3c2421885ff1cf217f42e84e79885e414c82a8e788bff10c42ff85d09e0b3c242178ff11e0a11c42fd90089e133c24217842d1fca3f646eb84771eda3f7282ac46d0c4e188421790551fce41047f85055a0aa11b4010801908ea41640558e34a0b34154238846d0c4e18843cb90411fe5415623686270c4210b47f290411fb5414e241846f1fd1413e217842d209e3f6423c8fdea09f11bc2428fea9e0b10bc2168fe508de3fc2739cf05085e10b4739469b891a1a6a739ce731cd211dc7354e73890611c47394f0589163c12820c71f0d4d40de0fa81f70fc940d651589d70f9a520c9da8a328fbb0f9c3ee45fb8bf637747b68ffe9fc30b4c87d4f7f885a178428e84da9e8714447a14f7b885e10c4a0289f49ef317849ce4f099ef23c2421685ff1bae449a7bcc42d1fb53db62fe91269e8710bc08284ec883b0f3420e4a9b8be6179c2f484f5085e27d427584ed0dc6041454d84fd128d25f64be8a8d0b3e26024bec5910b3225f279dc42f0862501278cc6e309d517ee3008deb0bf6449a784c42d1fc93c16217842d092211fc861443d8a7e10f277ecf8b2c0244c23aec75d090a13fa47dc35525b9185646c88e711f61b0430a874497db05645f64edf80b6047c249809a9d7f017475f4179a21646f40bc92cc9d971bf466d4ec980c200d48ed4ec58c7a1a4275fc0350356092c04e4ebb8166046c9514eb38a7e062418691509d130f449bd4e4fa122393a743c3cb0d7e175c3d9464187a2518a0bec64102f939e673c90011fe611e47f445678ace3d342b58fee8acf15a42b38f5a9d073a0c78c85391e4d3a0e29e853b1fc139ee0a391c69cf339e47fa847d1fcd39e624784771fd539c67dc824d1f5d399e2378887910e51a221ac435229e23644724a6b8492017c5354df791b2453c6fb4e65a49a44f48d44e4b894204e4812450180ce04742804e4980ce4b22000c8d911ae453c8de80009c8306bc3f34e3f80c200cc0d8809c99ab221c0c44cc199aa1d0c6604e1980a644fa70bc1390159362627f84388e1f19d43874d5b8d561bdc3604d55a52e4f8c8884ce5a53a02723f0c05324a505ee0bd87e099c341249634cdda4b2076a66bc637121d0c9e02b832699a700c4090809a996318dc9f54caf8eda161221ac63f0a7210d25f7c0731dbd15b631d847324211166035856d08b90006237864108b2000421c4af98df21aac13886c094db10549444a6b8cd24b6a4c1c27f049e09247c0488d87c20f0417783ff13f621da433d15d2b210e761ef8405073a0aaa3eec4fd01d21f72432c3e10bd245fa417c3cb0d7e37d23eec5e90bae52823d6c3ef232d1eae324961c8cdb01c494945a78b4e19b473d46a1906e44c21c4c82f2261094e19d838910ca094c885860e84a7219c43288fb2216094a308c6110e8919b6864848b21c5169e2d38e8308ea434a2d3c47108fe39c22c9c4711fc9106606c84dc84b7281450383751405089e01a9414841f06b42b485a684130a144c141db8ce6479a0b4c77f0f0e3f5a07ac7870efe193c113820f02d203d485b8471216503d60b481db041e052c07a82270832193c34f86510d4618d43c387790cee1dfc82a859304b604e417482eb19620a7c134820908e2010c8db960f21cd082686490d9061608244168833221621a49758389099241d22c9c48308ee432212dd0cf08e2437a0b4c20f029603d411381690c9e192c32886a30f0e1de433b877f256e4bd412d87712ad2164c2418f8b008619b483d8f7b21da06bc979466d844e083c3bf87870c96193c0b480f50d464adc12d814b25ea1dc433b95690b26120c85c45939ef241d42c9833b2165164e86784f71d663322264c3352ad1096e0ed814b08321a7c09c82e90d420baa0edc0f50c9e192c32887870ef21dfc12d8867106e132485e906121aa076c87a44c982961dfc3bc87870c6a1944327822701ea083c12d8867106e164c84c84830991164e82a909908e2010c85b913121cd096e12d820f01ea089c32786510c6a1e1c3bc877f20aa3f942388043216e439cb079130899340d4021820b041a3afc09a961a84b719dc0a592f50ee255a435192b7041e03d432887870ef21dfc8368f73211e40d485681af06760c2c1c442538e8a18447b6420f8f0a1dfc854864b0c9e052c10781392c31083e0a5820f0832193c325869f05d20bac75c86a1008a1372107c20f0efe1e14871420f8efe1e1432782270296434c23790a9041e04e47f9420fac4a052a0edc0432261052e32787850efe052c869877f0f0a052c741877f0f0a1e1c3518227029642ec07a86510ef200dc23a90592c2643cc9798335195d052e07a822702d2193c32586510d4618d43c387790efe052c743848b21a9052e0a5847f091642cc0db90c921b2413c95b80351ef24bcc19a833b252e41d20a5c6bf1c823a247388539236e010c8a140f5844e193c32886a30f0e19dc3c2877f01ea052cb108e19091611c4b058e410ee2) (ReplayFast.packedGroup 6 0xf7c2f3859922f50066a56802b004218840cd876b0ad2189c21680190f363fe41b6401988ee00644bc81811505006601580210032009c4a3879904720db2216c5e90ae652b401580210c42066c3b583f50ad210bc3a090fd118622dc23b89390bae17d44be84f509da10b44938978885b13d4217842d097e04a47bf49399b9253e42f948b78b1e1e6c2f9836b0ba60eec89347418bd217e40f183e71459188679d87970b6615a4ac789b30a16413c217842d1fb63f9c2398ff48bfb189c310802b004200643a083ab07620f542fe876b072239cc8c5819b1e7646742d7878d02da3cc419745fd8e820f544a9802b004206644b285fd1bdd1d0649c87410bfa563c4a947418c4e1884015802100320fd43b583911ce6462c179819b1e7616bc3c6832d06564fe479845fd8ae615a4217802b004210b40cc896514ea1d044ae85fd0f2e22dc4b18f4d1e9611cc7a948b7885e10b428884c109da04a47498f4d1e963d247a98f4f070e22da2fec117085e10b423b89630a2212fc2768db50bfa449a4b1ca5913da2984541495d8ae60084015819912ca29d42b4879b0f321e0c23b89972576251c88a898a928f10bc2168511097924e62b9802b004224e41c8819912ca2574010802b033225944a3495d92e6255c4b7895d13025684a284939805600844b18a3307ea066449c8965885e10c454649638ae615a408b842f00560084218896507b60fd40cc896313c229d4546c7690b192786546947b13c12a362f4898b8bae0f148bd95330b1e167c2cc873b1e763de4546496387b610b44c5897312ae175c83195332c0a13d439d89632bea0a1c7b34965805600849da819b1ce615cc8ac8ecf12e6255c4c0896f12ca520c76ed0ff230d3b3e9da802b0042066c7398def8e823d7253ac9e714ea295c530c5991497175cb034a33a76a0084015819b1ce624e649c89478e8200ac010819b1eb924e601580210336255c4c0896f030a3dca3a0c74114c206044f045f1a33617c41f08a568ae7008401587cd07de4ed40cd959d0ae6255c4f087411eb915ce3e691592b3a0fbc9da89390ae60f947ee4939930225bc2dfc1851eb915ce2f487ad0eaa1f341f793b50be2209487e885f0fde230c6f789390b3206042b985bf0be524e6530955d1495249e2cc8a828be3466ca278a608ad326442f4906d20c241941f787cd103a56743d693b509ce1d542f883e70ad2249c49c8947233605fc2cc87e321fa16fca0445f1a0ca1eb43aa87cd22b20fbc9da959d20da26442f4903512ca28cc51590fd0b3206041f288c30be216fc3f14569a0da17a407483e703ca43f44618021005606642178db71dba3b3c89385d30be215a44c0874114c1419683690650b2541b627a9060a0cb2644831c5d7078a219281ac3ef277e456481a4a9b953617da830c42f0042009c8e784ea9323563c4c85059a3421e04a5b5055890239aa3c2c7970f0a511208bc7c9022d414e39a9132a0831cd492e4e8187f23a0208bd3ab085e008401381169e33457420141178dc613cc78c9443022d3fae0e291269fbf0fec9da4f198a2e3c627eec3e714553c662178f189f8f080c8174f7ba6ee44da7b6c7431e4d3d0e1ea8e789e130364a464f058d721382745c17f1e153a0637282c8938b563c4e24e798bca03640eb4e758bca4ea2739c2f307ea515a736cfc71c4212047e648a9878a22a2423c3c9108e4dba1c7c2f3071e0fa41b34e5787da4e1a6f7c395271d32c62168fe5005600640b689b90a7e3caa4d6ce3504823eb22c9c593135a070c893462daaf61cfa146c62d0c4210b426c84db051a1b424e5c8c512264dba4bec97d0be5265e2f485e71ef51c7e1fa94fe8b2717944d644778e3e32c423b89cb0b2641544cb45938e3e32c423e89cb0b2611b43138621085a41047ef4cb1885a272c2178fd893971c7c2388489090610bc82a8fea8b271c7c217842d0b263fc2303c5df0c0d265e217842d132e431c24790c2932f11f423b90cc90cf198c658471f885e3fa400c802108da1c7c054842d10ce265c09c90a308e64252433c019004211b438f80a90c4e188421686a7139611b4310862710ce1a9a4e5c9cb025a1c4427849cba14211bc84a499d879e4a9a433c0190042219c38f4997932e432c23990e8932f11e423790d090cf145c05444598cde11623a0c17f030627d238fc42d085e219c496846d0c4e1884353842f085a1d04433892d0b4f1c7c2d3492da1c211fc24a848b218d219e3a08867133a1c7c4cb842f085a24b44d0c47108fa39ba4cec42f085a169a3a0ce730e811eae02187aa932f10bc2168e5690cf219c216842f2b9a3a0423686210c4e1a9a433c6210c4e11b4217899708e2219a4cbc42d085e11b431386211cd239b423e86a71cdd24b67348921891239da433c4890d4e39da407cfdd1fd211d47144741885e10b43a08e6d1cea11bc73e4741885e10b43a0847b090e43123a0c42f085a432c23a90da8d2b17a41f28e8a8bff4ed479d87c90f9a163c2d989cb135a26cc27b837d078a219c2fb44238a6e1e5c21684231fbe14fc2ff8f20884714dc3cd842d0d2a108c7e2853f0bfe3c5a34ac537085e10b47ec853f1e3617fe2f28dee88471e343cd84230f9217fa211c6670e7a1d0c3a0846d0a6e108c01580190d761afc2f2892112a605b44d0899711a20f4c46b832d24ae))) (q (q (ReplayFast.packedGroup 6 0x166473142a5854a323453485e501be0fec89191291b690a9605e85291b0e134c2f4860101b22c7c074950d104e214c15284091a09180669a84091a0a134c6bb83c30a52361c2f483e1080a21dc87e81e501ce1bcc27884f520c514a62948cb28a8b177c91645298b6a36045d785451ab20564294454589a635dc2dc8baf0c122c7c6be80910a8a18043cd87410bbe0f54a38930725323fe48d94741a0d638822a2c4d31aee18242a28baf163e16e46be80910b6a36042d88d850bbe38d480f8ccb0e863d746ac818107aa51c464693071ff207aa2a2c5b51b0217645d78b1f0b7235f404885b11b0a1cec3c687951c6a3f5caa68ccb122e3d7445381a70a8918269ca8e7529fa055c1ea8d590a53163c2d885b51b0a14a46c044d38f9a2ebc2698d870bbe4e2458f86090a1a35f404880ad1c69134e269937d163d134e2698c8d0bd21d0483f88c321fa54348ac8d348e83134c64681c314d213d49be8b1f0bca0fbc40e86ef22b21f0c3748d350efa1d0499080e31a0942662958d80a12b4f3409250918b3217ca3a0c5e907ce03a4a868257104e43f442988c3055641fc36984f509f235f42ac8d850bae1d02847c5070c113d2e07b801889a729a483d8d871e962314489908f1b020fb49b784d31ab141ee1e885df260e41ec0e9508f87da0f4453490829e970fb41e88a691e963604841d1052b022fb27a5cbaf07a229a429b859f117e48547a58d852103179c7ed507f8bae17d283ec533031a1622665c8f9002a46d2152c25707ce0aac36982a503b209a408c829f1aee0b9c66581e50bd2361c74d8507286d332e1e1882321fa212c43b827328b608fc665507babbe413ca325079878a4d84202507787da20a283ac7d307de1f0a2adc55f27f6156a839c52b246141be0f78d34a0db0f84ac181e2a0d70e1c6654a77830229da832c6ef0dd218ca830c4870ebd1ac61ac948a851f00d4120805f221a4b32140c281051e0ef219cd26d06724baa15dc6750c964c5c3588f0d094e418415d801f20ca44bc14586d0a0cb506c27642bb8d6218cc8cc82bb05d1418615c83ef05d10aee15d84ec88e7199c31d84730d1910ee01e843aa0a7091c97e504f816a013400c5035a20a0eac0ea4ff980de04a494c4fed9df24bfc26e4feb8d6219fc3194fe79ffa3b9c08f8e329fbb0f14a9c4fdb8baa17ca7bfc44301be136a4c5c50725f2070c2ee85b90b62262c2e8910509da07ac0a983f32a6d3de62ee93469ee71ba42784f4d8d020ad447d8236803300648834641803219027a5c01925493cee00c957c9e6b0064835468580321a12798c01929b13c1600c94fa9da300649ff4ecf80325312749c0192b6d391e00c95be94f7006453d46ed80321bb2712c01929d51b7600c86dc9bdf0064a1d4dc980324c4a6dac019240932c600c94ca84cb00641324cad803250c25f6c01928c52a6e00c927a951b00649fb4a8780324dca3b7c0190edd2a0e00c93d494eb00649ee4a6780324592069c01901a5227e00c889e94c300648f94a598032478a319c0190c6500b600c802c94af19a402f863d049600d452b92cd14b202741bc8ed125a5296631e91ac94af19a431e824b22d9290e38c92d09467017c9748226825f04bca924a2d80ea12748e5846a8c2318e430888069457047c8ea47e9829a15f4a9b807f23fe0fcc92887e90722462a512c0531e6927d603e81e706c645a24f6c9ed1c4a11c471149ed891611fc7ec47e98aaa1fa24f3c555231114a629489e18bb24dd24edc03500ba02724ebd14f28d127161388cac93730dd4ac849b38d7e2a1a4d6c6590f491d7e88b875f19a5089e02f8226934f04cc0564997ab9621e24c5c0190a0e177c0e185d11316037c9028991829e44a41d581d29317177c0e184df09b650f4933497d8bbe070c06c897d1ce926061c1802692fb142c4bcc4df12e750f426d496f89fa45fa33bc3ef0f8d052e33b814b0d4d25ae05992a281ab006406480d4818b006406880c492cb3d2471081a51e2d258e5f68be692af36444ab495d802a48da4abcd931b2e16545db49538a22131a4a3c4f522fd24e627e95f2924f13f42fb48b787820e0c20147418b324f92313c24b14cd18860718f048bff023c09245fd9f5640641518ee68bf7035c14945f19d0a0904127907e8b2726b47cc4021a48a008411f8e468ae71e5c81045699d423e241388fec8a334d1474344bf8e3a1b4223bc479092639a2146c0db09b5045e2ec852902b24dd2010d0670486421a00cc1170032008427a828c88631f2c304428d8bba0a346e89126885f0f843704021804217ec00c442d87be101211cd6030bed00ae1e88416804332cc00cc9c50056008400c83fb04721f3482942398b26563c00c823908ee3fac08b85191365108e08191228473563c00c82391fd6178400c8feb0ba6163c54d88c512260f143d88cb10bc2244c2e985ed0b7626e41e287b108461eca11cc01907f610bc21887690b1a0654ac789530bfe269a00cc02b004215a42b985fd003206644b28991085a08e44b9442d932217a421785f1104e43f442988770a1613b427580e7020e1b4c25f842d14ae0e7451544bf94860e74512442d86f229d41e09590847325bc4b5898103370dd41e095c32905006600c93be804f57dc87f93de803318842fe8573295a00644ab89d713b6279c4fa85d70792) (ReplayFast.packedGroup 6 0x146e28d86031e82121c79e460388ea11ec79f451b9c1e38342378e108a1b487c3ca8e20897f0ddc1c08a5286cf1434301430983f607e471b8992847b247444088b6840f005c01481ff03f20cac194874f02d9072e18491ab036a41320a2c8770b7a4c22043c119047a021c0a289ff0726257c0478d7c828b27fc0fd8017003e07e4012814501ca17940e591350e7e3ebc1b390471d6a290c26c41cb93fe07ec00f81f9292e55ea043c207010e281c1b38992810f08f404381cb023207ec0ff83fd097e3a6a132c7cf141d072e1038087023218a431181fb002e07f400f863103fe07e401280e50386146c7c28faf06ce0b841f8826506d23cc40e58a031e2e0c3c7e987771fad146e08c8017004a03940e18207010e18a431181fd003e18c40ff81f906ce281c28d8f830e3a16dc1f882651e62072c50183091e291c7600b81fd003e00941f98f3112b20e0c50145b794020464ae091091399146e00b802501ca0d9c0fd81ff097f0b841f8957086cf070c6c04207810e08f408c8017004a051407281c3060a360410343059cbe3eba103c017004a03942f281fb003e07fc0fc82e105d60fc49008369040e3e14abd905301523e3c28d8eb50e321362103c2eb002e07ec00f81f9040e55ec11f824d26a5081e0fd81f9226a1c847eb414583f607e474b8e99047e3a72043c23d023218a431181fb002e007c0fc81451d2e3a640438f0f048609047538e071d723ad47868ea11d3e399c7514087872207ec11e81451d3207e474b8119002e007c19a8a03040e0e4c05289591c0e3a6c048808705d6282411786a51d4d051608c8017004a03941c9814503960f541828a0306ce081c5018119002e007c0fc80a5097e487c3c78e34897f256408c81fb066a02440438a09097e16dc0d98f131e2a08bc17586a51e4116de7db8fa305d608bc3529000897f07e43ca879b24410d9e5018119002e007c0fc8f11014a256470d8159012206cc5068a090b6e3e32182c1190726007c0fc8f0f05d60c141b388f51c350d9e0fc81fb1f0209247c787211f310c1608c83931e1e0bac0fd8367060a09047d287211f590d9e0fd801f03f21a2447a8982860b04646be41458232005c01280e50726070c31486230c6207fc0a28f0f060a0b820a2c1c3028a18a4311863103fe2804182c3f104c905161c98119002e009411e829f06ce03940e1825706e607f40ff82e11e1e373c50383c307be516c43b886b028a07e47c181cb07aa3c541828a0286cf36cc74d8ff905c108f608c862f0c46005c00f81f9017a08f41b384bf295a264c70a8a0107a20b845038e2f1e020f7c9ed86d1141e147c0528e4c8e2f38f41cc45698aae138225fc23d13fd0d9e11e89ff06e608f405e81fb002e00a40ff81f9066a3ce41b48367097e1c742b489b304e2146c7c584dd024210fc70d871702da12c44a789e91e2126ce05e80170052146c7fb84dd024210fc716871702da12c44a78f23036a400a2b4c1f91e0202f408c8017003e029c95b8569136609c471681211fee1c8c7ba49b383f2386c0908f8b0e4638747c7471d83f202fc05e8119002e007c38e80a7256e15a47c882711c36261c04889b2930f1afc4c34f9183f607e47c88fa71c5a49b441d8841106e1fec89893ed2026400c3c88f75a01638762408a088e3b1c7470e4e2f84e23e0a70ec0bd29be271c35f85051fed1c7605e84f50242137421f8717138e1afc27e8e2d138212c46594717802e00a42f2890c897f3dd411e81fb097e048427a80bd0c5e188c00b802903f2386c70e8db11c9a1b4438587191c5e38ac4c994130bca4cac711920b121912fe05e81fb03f23dd425f901f0e2e39347d08f8b0e3240ac7fa471783f607e438e87171f363e0c7dc902b92b2024452b501f8c5e188c36844bf8c5e188c71384bf1c3d3dd608c8017003e029279cc23d0756385605e943f132508f670a823c9b030fa41e8912e847b04647878d810c5e188c0fd81f9047a3e1489a82711f9e1c64368423d8232005c00f80a5047a0fa42078f39011e36c48974f39817a451c4a7423d8232005c00f80a503f607e4175823d0242024c04789750a361a94a5f423d83f607e413f8e1b0e3208f26c0c119002e007c79c8f751b0202944af808f1b6235f47fcc3e9081e44ba6bec017003e02946be8e349eeb04640fd8017003e07e47ba80a50e7d3dd61f981c5023244bc20794549e730464787c1fb1f3607e47c18017003e09040528e1e9c2b397c15dc119002e007c0fc81fb2af602a405e8e150232005c00f81f903f655ec05480bd047e093415d8fa49cbf07ec0fc953f1f3538567c082471f1e0aee75c8eb50972137438c82bb09d5360605e811903f6005c00f81f9004a44d439f8eb901523ebc25c9419205535f60fd81f91c3e09fc39082ea9aef0bbcadd4d358ede464a682c6e50f8d2a365468e151eea06c47874a8d951a38440d58f38951b069c0d28e5e85930b2454682c4999702245974c8d934239a2534c2c929ae32c248bc45f1be5229e2ec88708efb0f84a76950c8a531f2c66244d38a16137a152c5291b0e175c2698d77078a1df464682a503861794453840520f221fc35c887509be526c27a8d7d0bee46542e8859d21323612453c3df20dd1df62698d7707c214a46c382a50bae418c83c84f50d72143a3a0c5970c1313e42fb46018302)) (q (ReplayFast.packedGroup 6 0x405a0d1c3fd053e1bd415c81a3288e07f46f581ff077a3f0c1fe82e707ae0c220d1c6f503f63eb40fc8f99003e00a415c93b5277e1f0c0d187bd1eba273415085e90bd62a4c10385df211d0a861e2918710ee43f40fd8fad1bd20f7c0f282a110d60d04502471783fa37ac0ff83bd07a2266215cc2b90da6007c014871707f60fd4a2089e314a629c40d185be8e2f1ee414f87168f730ae436987b88f7b090c11f816920211eee37b90788f730fe41fd83f528821ed651389d3003e00a40d185bf145d1c5e7e182e3067b102418442b98572406c15c833d081a3ef219ec3f9067a0ae41d58fbd081253f4173433d85721ee480c83f507f607ec7d483db0e2e3f4419e89a28e2f0dcc3e587991246281c4ac89cd140a283c1e2817f13d90ae63dd8fc305721ef41fa83fb07de1ed480883db03f23e640fd8fad0c52188c38b89b304820ba43538e35094e04b42764717a04207ec7d68de905d23de45038a05139a267c19e87168f6b3f0c0fc8f9903f63eb412183db05720fbc1fd83f50f7a40844d78e35006a1ed44c1811905ce57041348ee91196047c4168fff1ebe138c7f849af85d240840fd8fad1bd204b4774899f940e280450282a106860f148e29186930707e47cc863d00be00d43da93f501351ed624084931fe2138c7ff4717873221dc87e871703be17a41a28a62862b0dd4177831487d70fac16687b4897f12fc51f837b1479257e2058ed8929f105c074912a9253036c14d492383f607e47d48f93048640323eac40d08120c244d4477b83f607e413f87990c591cfe1bd84028c0b0f844f642bd857a52da286c3e12c09081e1fe850d19661f2c3028c8b040d181600b802903f216d40b68604840f081c00b802903fe07e42da87951b8918163c4877b065d180e3e7944286130f141848605138e1f544e085d71382253c00f80290f92180c4c683fb288a1cd4ab293b5134626ec1be81830b323ddc3c48f7c8c071f244e0894f002e007c01481d907c2180439f89bb02d63cac8ce8603033256aa3eac7d51ef11cfe0fd871f13460df4013873e8c0b0ff44c1850d061224a41cc8879122614842ee892312be574c2ec89b50b6a1812491c929073221e4489887721fa253c0fe81f907a6036c103829b07221ae44d195d30b7a466c491898c930727042eb8309129e260c4cf8383047a0e644da88791226574c35c93cb12bd260e4e085d7061207f40fc8929073221e448995d30d72257c06d83d3053524a64a7838713250c264a781fb12520c244e38983138226bc467888121ee0e644d183830e3e267a4c1c30913060ff43178623002e0094286820707a61b440729448930724a44e3894f0c52188c1b9839910fe21d44d789c10bba264c4c186a70f321e741b349af89fa17dca26858f0b46167c4dd89af136a286e3b4907286130c2400b801f014a07ec0fc827f13250c26184894f002e007c3ce86a5135e029c4c980951c524dc42d189c0861307ec00b801f03f20c2435280a70c5a264a184c017003e0294184430583f607e418291bb0f323f0a50bc3750f630f14a5587b093df0dd442349ed8bd2545a4f4c59122f526567178e9a847b08f41d09138930f0bbc89c49758bd2466a4b3c5d72a99248e0e28922820707ec0fe83f70205252e3c49444928713f48ca493f8b3e3f6a49ec5d72a65248e1fd912e8e1318bc31187088c07180c4a7475387be45ea20bc5e92a190b161f782c488230e5420b42c583f607e41628411124624f43a983cd07a224fc3c991bb132524fe0fd81f9132646ec00f8017015624fc3ce86a509663c544c385610c07180c4da475383fa07fc3a9493d83fa07fc49e8752927f005c014816a927b0f444ca49238f9a02ba208cfc3058a07f40ff8753082207ec0fc862d13fe1afc3eb8a12858b3744491912e8207040c1624935890a3aba491c92303f207ec8dd862f0c46005c00f89351f763e6c36882410d4a02ac70f493583f23e0a491c3d113251ed60fe81ff079e1d4e6e883bc8a3714343ec851b27121ed228dc50d0c46005c00f80290c62146c1e8816b124616d42dc8753014e25d494889ed129e024449449238a1a1f64a29451b8a1a07f428d85cd0a3f07fc1f783bc8a37146c9cf850c8a37005c01485b50a3605c49ac451b8052005c0b5850d0fb2188c00f863103f216d42dc875312ea4a4405389ed12ce24a2286c01700521ed428f81711cea1ed4286851b12451ed63118017005218c40b5851f0ea6253c4cf87b502b226d23dac01f00523c9c3a187cb277e27a40cc8a5b1d1627ba28fc5db0b6a48b228dc5df002e00a465985b502e2074c1eb85b90b62163c3da851b126a250c528451b803e18a42358623002e4a4473a894b127e029c49e81590a3e146a4a1c7d527111ed63da8a171436045c50f47b58d7e39d449a893f0f6a250a4b3c0912442259a4f6c1f91c46382c90f8e310a7e291a4bac017005205c431186310ea625d45228a7f02b23db2407c9ed101d1436506811903f6005c00f802903f232cc2da85b90f2e05c4053827f140e280c504895907060244286429785d20a5a506c507249d27a600f80292081260e00b801f014a07ec0fc827f930609fc7d282411f1d26ce314862303f607e47cc8fad048609048088fc31e1a38d24afc6bf13291cfe9d989ba8e3b1f2c7ef423d847a4dba301c159133d) (q (ReplayFast.packedGroup 6 0x20fe80a84cd1ff90a261448fc08fd7409c80c42898ae60a22387c47b14550a261448ee70c9e3ca46f390070e1e38cca14804b0966238c7f79019084e019c335872d099e508c09c8ea91f5602a401c80b303e601c47ad8567028e1faa396cde72852193c259931a8e1f401c1448f29006606cc3968ee70c9e20fc39184cf09561c3c93c8ea920323fbc23f9028907f3b9c0428ffd1fce12444188fef24f21c84810483180b602643fa91bd23d2409c7d5925f20311cb67949007036600cc1448ee700b602143968f5b00fe01f47f78fab08fe20c47f391f09063193c26784ab0e1e3aa481490188e5b3ca480381b300660a240bb8085200e0a3c7cb82b71f56020c120867909362dc482e84911ff90ade773805b010a19ec040905d1fde159c7f3847f25410a3e0088085200e3b9c1048ea902360a3c041858b0ace19ec559905d02790a3e1048dc10cf2126c82e942c85133ca4147801100ee01bc03d80791eb638cc7f78fab034a00cc1448f971f823d8ca878573200e381c23f82b723a6076a147c28f0b0f15cc803428f9bce0a3c7cb86431fde45bc7d580571e52161c7198033036611fc7e08f632a1e412415bc2091d52017c6f393ef01323f5408c812129720adc7fe46438936247ca1292428b0f09bc7e0428f9e520a3c7d5840ba4fe3f02147cfc104de38cc120828f1fde126c27484e520323ff4205812b1d5220c42c39014851f3f041378e33048200fc0f8864f1bce109c33984af1ffa133c2558ea909ce406441f886f08fe401c3ce8fd5099a4054321827104161aac147882d11a20cec3968f5b1b6611348f0917c90df0904932483f836206cc70a8fd4895f19cc7e0826f1c660904205847b25a90a267e0826f1c66090401a864f002201dc03d8f5b1fde4c0c80384af23b20a249488f29203a14dc0d281471d6d13567af8fee88173f040f6900f04de38cc120803500be102c26a849b095e3fbc80393031eb620fc7948055029a21bc2b28cdd03b60cd444d91690ffa079c66985851d5214ac46a882902d921be7e081ed201e09bc7198241006a135424d8fef095e401c9818f5b081620fc794814d00be379c43787f519a602747548e0511aa47fc0cf83f3225d21be7e081ed201e09bc719824109aa126c7f7840b1ebd20fe7e081ed201e09bc7198241200e017c67044d583da403c7e0826f1c660904205864f1bce2ba450481211d52014405a84d5252200b434dc52f0ba1102e236847b09223fbc80384e9123e48ec8ec879d203215947ad8f29107e3f52137c06f025a3ad20f6cfc114663aa4028812b09ae405437e81ed1c6601bc137846d015109be0378fc10256014412186690c7a1a4446b8f5f0d363fba0f6ca331d523f0409584d7202a1bf412186690c7a039c6f28de700be00d42498a57282229ac7ea88d911ae237c14f883722161fec465820d259a0274137826d05de0f8c43787e525c6135442f887925da35dc1ff8fef02ee06b40c1807b03da401c205849923ae362a519c0e71bca38bc719805f0926048491e8a329c5f3f0402588f09c5b13947f74e1d9d52135c80a4e158f3a401a708c4e31ff9383e89887e78f22407234dc49d015111ce1288e328003242c80c86631faa09347cb8ded202a1bdc34d84b1094a12dc7f18fef1ffa0004239469b849a3e5c6f6901508da242c80c84351df24b9c13488d911ce1a6a21ad0070d1211b47f184351fde12f433381390fce3eac48590191c1e3f541268f971bda405497388d911ae453c8de88830d663ca45388f5a9c1f242c80c86671dd6011c7948883110a46f4359927d1eb63b9c15986b09c1b01cc02490428fcf199c12182471f2e3f540248ded083e3bcc80a901d1eb614e435987e7112606a48a78f2902fa0c7c75482851ddd10d623684a11ffa38347d586690486091c7cb8fd51bda107c80a84352039383603a863b1216406437d86630eba23d4754456d8cce15b493b88d71e5246f453886b31eb51d7e3af86271d52413c7944e0780ee01ec2b34e05836606b4794904f1eb51d963b282fb06d514b629691729b8b03d4a734db3a522132c2a4c5490ba12dae24592b8861b0c340d88b6a802b0054008819e9b03012496b4d7d8cea194495848318c86082c4188af89ab70f2c88c87b2828b0f8437081452c0934169b78bdc997713f48314cad878a53b220cc5230831289e128928e86930f041a4406980d2289a645c3e31dc530b62f28f7e95270f044c04a7f879a395a21ec0410879268623f89a08d3718dc6ad44bf890a1a6a12dc4bf04b529c60238ef28b5716ac9774a6387f2341252dc4bb25bd294e1c88e7294a311e47244a47854a30b2522c7cb277d0ab632882ac94871b1ca434307878e0c1a135c27104d528fe1f194d0947b5604a774a2f80be4ba21d0c3a12ac10e6e1cd942e86930dd41a44a27848e490250fc3df277927b61ea8f3a8d0b1b7434249e38776526245ec3c11179274e1fa8e92938f0f2ca9149c1849638124ddc3e52ab926d63e48cac935f142ca1284ed0392071c23480d5005a11348dc499f8a1613c24c1c877116d25661f787cd2769248e8998f4b22451ef63aa87ac8f733c642f945fb87c232ea28fc1fd0a3d0ae61fc83bc85430f5c2fd413183f63eb40fc8f9905463f0c77482dd025a04ac0988e351d563ffc120805f247a27fc80882710e32) (ReplayFast.packedGroup 6 0x17c334803500a200cc887901d0c723ff40f686fd1fce2382097c0571c6601440198055003a04bc7f7807b00fe3d6c0bc90070aaa279c09b816d063a3ff47f394fd213905e624a81ad16e104de02a855513ce05b418e84cf09960752097c01d00be19a401a80510066443c80e863909022dc40978ffd026e3b9c03b8f5b035a05e4803882d2596279a09bcfc1026e2ba408d88d4826f046409b8ec91d5209c4504412f8cd200d42a7405783e20144019805525be48fc9498fab1eb601640378075015a3b9c7f78fc1084e385c0998ffd1d5211e452880b300762dc4449817b24c5014601980511faa00fc7cb824f048638cc96f8faa807f197470c40338512403c0198fd5039600fc028c251049a091c7198f971b023eaa01fc03f1fde072c0288f5b00d6015c0198fd51f820a248078f29025e407451391a71c663eac025890b265a406409c8f691ff904be0e5803f1fde00cc7ea812f0512403c79492470aa638cc92184811c7e507c7cb41cb807e3fbc0198fd5025e0a248078f2908da12c4719825100c20e32028c05100af04bc144900f0c7a18e47cb886f2039014601f8fef00663f540978289201e3ca451392d91c6500fe0978de7093200fc0f38f96807f04bc24c805100663f547e08289201e3ca401f863d2356093441b88d900ae38cc0259247203a1a3c0e58f5b234e069c7d592f30d0e13220e5d1b52ade04e433f8ffd0df6406202bc05100663f54144900f00ae3eac1908a5680af00cc7ea8f2903620a2480791ab105a204c097849924a244447ad856500ba051c959818680a300cc7ea812f1f820a248078f291bce199c33486631fde3eac80c8499255a4944888890b056a3e5c7ad85651c66455c8d5805d034a051c19a8dfa80673f04144900f006600e6333853d1fdd00ce0978fc10512403c7948de700723eac0e58e3300a200cc7cb80570cba40f495690431dee08747f7807900fa3aa413c84811dce3d6c7a6811b034a1faa028c0391f5604bc0e58e330512403c12780508397012c25892d680a304bc0288795203901467e080391f560a248078f29272e20b44098051039611b42408fef229a4a5c88892811eb501467949397106e23641448e95201d00e6144900f1e5207cc01c8f9704860ce42a48e3300be08b40288ea90c2a40749cb882d106a1fec66992851ffa3b9c7af8e2c8c2b1e54097422d83e600e47cb8289201e090c19c85491c66017c794803f025e379430a8ea9045a407432c8553252212642548fef1ffa416c3878a2f19a508b602f8289201e090c7949397105a20d43fd8cd31ffa08b426a461583e600e47cb8289201e090c19c85491c6618f47948615203a45c49cb46158512403c1218f29007e04bc32c85532522133c24c8ffd1fde153e0f6870f1dcd1526794803f025e3f0402584b1248e492496c80ab134e282c80e8ee71eb601647549397016639ea19cc0391f2e3f04144900f0642072e719804b03950c86144900f00be12042498fef1ffa08b62669015045a09c446a422d8512403c1218f29007e088c465882d221608b427184e50bf900e60978de7007211b40f3d2430a9e15220e5c46d0156385c03a8ffd08f23fba01cc0571f82370432e821d025e0a248078039049238cc25891cd279602b201ccfc100ae197410e8de7043e52e46e090151dee3aa4190901d025e0a248078f29007238cc25880ad1c2e0b747658ffc807318e402f80390d2608bc46b88df066a442c3fd822d013a026c942829f034a04647738f5b03ce28e2097cfc10512403c7948de7200e04bc719849506723fbc0e58fd50a7a18547cb805706424ab480e8fab0c72092495e46158512403c7e083391fde14f4803812f1c661254794863d049e185495e8faa8c2b0a24807812f1c66093c31e8fc106723fbc0e58fd50a7a3ca480381b3092a00cc8a680811eb645045b88edb00ba406424b82b31ffa3f9c91a453d8cd2198c7d59019010245020e5c3391fde0a248079007025e38cc24a8fc11e52094429e8f9714ae3bb40e58fab0cc60cd480c82b522ad14f6144900f200e04bc719825106723fbc24a8fc11e52379c9568fab0cd22a8c3fd88df24ae183480a86f5050e13347fe86fb23fa406219ccf29200e04bc7198289201e125403083391faa09441c6d1ed1c7d0ce6144900f0cce3ca4803812f1c6606cc24a80331f82379c19c8f9700ae0c8480e86390a7a243c77a82491eb63eac03e9042867306cca15412fa00e04bc7cb838d1fde0a248078667067218f47e086151132237c349868d04863eac48590190df64b9c41f46158512403c333804b1f821acc7ad923f1de612b4096847d9ffa2944773438d8096127499d433980963f04144900f08da11f42478fef1ffa01d485a412fa00e3f04144900f025e11f42478fef1c963ff2097d0071f8204bc7f78e4b093a28ca097cfc11bda405432e804b043e0bfc10e82690512403c31b8f290cce04bc7fe86fd06723f5420f901d0a7a18544ad43398dfa199c31b8de5036a1a3446c88d711ba239c88591bd10d21b049418a510d5a406477388951f56091c936838d066e0f1419c4a339f8237b432e8ef7285904be144900f0cce19747e08ef71d52012c79484ad027204bc5f780a91dce3eac03881f31de23d6a515d1e91f552826266901491c718dc70e48d5899e3aa2437c5532485)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a42888ab280630064719806108da001c7f18de7006201e444a8a2520323e5c335800b08b500c67ea80191c6600d42368033006100d66f3824b1f2e3f040298f632a1e0ac418c911c80670064719806108da3f540038fe3096a401c22b88931136453c3fe926f27da407494d8f96806338cc03080071fc600dc7f3929d013500660fd8073008e464414f80190cda0534538846d094e00b408c80f91fde02c477380672516115a00ccde71eca3e5c7ad92df08da129c7f7806b000e3f8c22b800b93ae224a003c00b201e001c71984b31f8209bc70b872c8017001c7198051095a006401a8fc10062002c7d5403180a200cc44c88df00623e5c31e846d04864b4a01ac0071c5e38ca019c0071c6601442568ffd0962401c23680191fde199c01986b314a23d6c7738a71025a3f02018c05108da00647f78667000e38cc258900700623d6c359889911be12b47fe88e5202a370c7e040318cba001c719805108da00647f78667006601546f3814d00e245e405880311f56029410e821f064a04645308319077a0d8c4fa948b1dce0a7c9464031800e38cc0288033029a05ec80e863900e211b400c8fef1072091c01f8fd48033001c7198de728521274028900e800f379c034900f006a3e5c04f8f5b000e3fbc03f8642800f00cc034900f006a3e5c8b58fd51bce015404f8f5b208a3eac12291d9200e06dc0fc847f025e3b9c82780191d5202c401880070fee1ffc2ab924309563ff409080c0825f00d47cb8069201e379c0198055013e3d6c8228fab0ce64764803847f22d63f541228905203219d47e0820920ba3aa47fe80310e1d027e0198069201e476480380351f2e45ac7ea81b71bce05dc04f8fef12063eac5128079051e3f0204fc03300d2403c8ec80351f2e45ac8038fd5036e193c02a8de70936190ca0e910f252200747d5901d0a6e091412982ff241a10240b54035806601a4807864f00aa379c01a8fef093604da01ac035006601a480791d9200e021423f809f0482092c7e08fab1faa49fc33d926b1dce41747ad8fe7035a0adc418409f806601a480791d9200e11fc0308453006a027c7ad8567035a339204fc12f1f5600cc034900f23b2401c23f8035010a49ac03e8fd5036e027c80e910f0956102c7738fe710623f02097c03300d2403c32780551bce04bc7fe84ab026f155c948412f806a00cc034900f23b2401c98186731eb61c3c7738077095d027e323803527da0c2c12592ae80d301a47d5812f1fde014423680850066110404f8ffd02f23e5c09b8e1900f201f47ea8ee71fce3d6c52891d3282d05e60348fab025e3fbc333824f006a1c3c7738079026d027e26584cf00a210fc0348fab0066015409b801d121a05b2034c05108da00cc334824900d2027c3fb87f5106e46f421f81790952125c26784cd200e3fbc75490150d66082c7ad87e11f2d05e6028844100d200cc0bc8e191f2d05e67fe809f0fea442c5b6829f0ff6237c3fb883700d20924334805108da021401a88cb1d8a07b47e082690dea1bf48109015082a135c09e82e6813f017c124805108da0214019809f1f2e00d4113809d02f212a480381ad1eb6053402a843f099e132c48691a282f33ff40f68fe6813f01a401f803280d30924334805108da00cc7ea8a571f823e5c0fc81cb02f23aa41428221203a18e4403806911ae3d6c8de904f099e11b40428fe723d2027c7f781b70932401a0e5c66900a211b401987f50ff6442c46f80a1100e3d6c80e814d02f70884204832682f300c402f846d19a64fbc0bc412f810204ba0bccffd0952401a09bcfc1006601546f3813704a2093c7ea90431f2d04de09b9141203104de0978fef0cce0214028846d0d1200cc02a8de702f2401c26281371faa410c7cb84cf1d5205ec7ad81ad0d66474c4ed417b83f600cc02a814d27220d648c0829f19623aec773417980c201442548ffd1ed2416c4714137806606dca158f970cba3bdc6e58ea9202a00c466b412f80a211b46f384971ffa015c80c86630df63f049568f97049e00d476288df0ff63b7c77382b31db503ce8278ea880af45047e0405180660154887901d0c72014402b80f31c6604bc7cb8035226220dc46c813726ca4054433901902f6183490886fd02f105ee240849302f338447f74137825e3e5c02b8033221e407402880f31c6600d4898883711b220cc47e830b0a6e15543088495200d04be019910f00ae0dcc34492430aaa1e92079c0f325be00ca079c033221e407402b86391f5604bc2aa92431f2e04dc0348a571eb603cc7194137806604bc2aa92431f2e3eac02b8051221e407409b8e33090200d47f791310fd220b47ad910b014104de7d58033025e15549218f971f8201549b2901500ae01440798f5b014220ec41b820b134e3aa2079c0552522188c0a6807101e600b2097c05706e61a24019910f0f49015e0198fd500ae00fc7cb405780ae3f52079c055242a468a02bc0f31f56015c719812f0f364082097c0510066015480381791eb64534772807d06b2186c8c192910a9a32ba079cfc100ae38cc02f803500a200cc887901d0c721a240979007092a4b4c11788d9066a1e7c41b841501e60832097c12f00ae38cc01980551bce1554948861b026e12042498fef1ffa477c2354137806601542aa9365202a015c6f3817b026e132c967417b9c66) (ReplayFast.packedGroup 6 0x401c8de84bb00a2025a019c033200e1e7402d405f8b52406202dc03f1c6600cc8038f871eb6016c7948147000e3f8c02080531faa069c75987e680b700fc7198033200e3e1c7ad84bb2602014c00c8fab22d63f541b680ad06762ea466383871ae20b647e04033807e38cc02d8fef260207e402980191f56001c7f1858f00663ca48b5929b00be40742b2858b0c8a14e40ed8071029a29c444980d3229e0212019c03300a6001c7f180611faa407432288b50aca01a2030c03f1c66016c7f7805300323eac0038fe3083e0182042c43b1d5101a601f8e3300323eac02d8fef00a6001c7f1805f1e5200cc030ccd52039017e7ea80191f5600fc719805b1fde19cc98082ad07a6014c0038fe32536407429c8e411eb65004a3392f12911016e15693010ca207e497a8679094e1a9c35b868480a700fc71980071fc611b42b99007090611c47fe8fef0cf2014c7cb865128424092029c03f1c66001c7f18573200e11c47f784831ffa04d4754846d0cf237f480a82711f8204e47868eb90c9a011c80e8e831e520c3c3d54051800e3f8c02180191f5608fc01f8e3300ea48ec94987911eb63ca480e81a7028e14fc75b403f80c200647d5805f000e3f8c01b824500a200fc42087fb11324fbc04e900703563d6c91d809680a301447cb80071fc611b423a84871fde3ff433c809e807f00647d5824500be001c7f18037007e221444787fd27de027480381ab1eb648ec26a403f80323eac12280071fc600dc01f8f5b0c1e10e201fc0071fc600fc7f780511f2e48ec803926f203a4a6c46d8f28807f01447cb81f900323eac122805f000e3f8c01b88cd25d649b47ad829f066a016c44d87fd27de00fc04d90071e520464029814d00d236d451c406980a23e5c00c8fab048a017c0428fe700d212d46be8fc080b70064515405180a2016c3fb805da29e017204bd1e91fdd01a67d590190bfa412a02ec00728d23f8a02dc0191f56001c7f18051048a00dc9f78ebf200e3d6c91d8fef00323eac7a28e0e80a300647d5824500be001c7f1803708ea122c2438fef200e3ff491d84e51eb61e4419d901d226220b4885822b09c617f201fc4751c7d006633d80071fc60064794803f1c6601740348f971f8249fc3918ee700b601447ea8627049611b4353864d2aa20c3480e405180d23e5c028803f1c660064794926b02421e743c98f5b1116401c80e81471022056a034cfc100d200fc719927f04123b9c08d8ea880d30174028803f1c66001c7f180191e52010433d8fc124fe3b9c02d80690fee1fe48a78837116204847ea80971f2e3bec23684b5093e401c7f7853b041e409c7ad956b2031025e1258e0280d3001c7f18099012e11b42458efb200e3e5c3ce824b1fa901767e080191e52001c7f1803f1c663ff4243806900ba3f544e08f9700a2010493f82091dce3aa402d80b301321fdc3ff80c080d3102c7f3405d807e38cc9358f5b00ba001c7f1848700a20064794804101321fdc8a7818900d1014601f8e3300323ca40d881a51faa49ac7ad403f800e3f8c00c8f290082379c7b280731f2e464414f803f1d52102c77380b300a23ff408e8fc11216406407980c304e240546dc846d094e25ac7f740f38c92200c40088eb11122be488b901508da36e2028cfc10972385a01fc07311ea3f0201ac90b2031006633d81fb0032159401a8e3314b601ccab4804725ea401c8c883f10ace29c4a33889f220900d60288ffd000e3f8c6f38085006e121c01a8f5b00ba00fc7cb916b144a4a6c7ea8079203a06ac7f3864501323ab43fb403f806a3d6c0288ffd007e01860188fd4807f001c7f18487006e03cc01f403580a23ff433d81fb1bce0534935807d2a063f54512829f006a3e5c0308fef2476401c0db811f08163b9a08fc0071fc6121c01b805b023e418404e8ea90fea013440292ab005901866f3807d144a3e5c9358fd50cf6540c01a814d000e3f8c0288ffd090e00dc04281fb00c241843af8ea91fce013404d8b730fed014600c867b000e3f8c0978e3300a212d424f90071fde159c030926b2a063f5401a8b6b007d03ce75f824b071101462c3812f1c66001c7f180190aca44447f784750cf637f480a81fb1bce159c935807d2a063f545128051006a06dc7cb8ee727ce03ca097c0190aca296c25c92f5200e19b42b34121800e3f8c3ce8793200e49bc80e40698f26407200cc01900631e6481040198cf6001c7f18fd5003238cc018840b1dce01a47fe8fe7090e048401a8ae902820b5c6dc82b519b6405437c90188243001c7f1848700b600dc76d95031fde3d6c0d592a080d3102c7738031003238cc7ea867b00a23b6ca818fef1eb606ac034824b1f2e027e77d8fc080d3001c7f1847516e1014633d8dfd202a3f540038fe31bce00d40288fef0102444494b8a2507e23e5c034848b200e48ec6aa87910aea152c7b583ad07720be480e81cd06163aa414d89c480d33f040038fe30e461a9c326901d204221b43cb900680a319ec0038fe3006e11d47e082b50e463bec80c86a71f2e49f432688930d424072018c0191c663f546f3846d00623fbc25180811db6401c51280351f2e001c7f1886d007f4074019c78b204100c623680071fc6006471980371faa19ec22980610062425c8c89503046e3b9c7ad93d1035600cc7f392a0806712d42c58b9516ca)) (q (ReplayFast.packedGroup 6 0x4cc02d805f00d1016e024805700ba016c0308069803e0174096804900860b8a030c7d503fe18a431186311e6a44bc145801f0faa04e4314862303f607e4030825b226a1a9c2598f6680c307ec0ff957080b7007c02e8133025a04e402b80490c52188c20a804300b60b8c02f912f05163d9c51684ec80bf07f40fc83b102e5016e206805a80bb1dec02b405b8faa0b8a02bc0570092007c314862303f607e409c85110d4e014202bc1fb03f2164c00f80490c52188c09680570d4e129c276405783f607e47cc8053a022090c7d64049a78a007c16e82d703f204ac029804913fe015c7cc8eab0e1609c480b4057940204c480d405380a6007c08280e705be0b7416b804913fe27342fd86e110ee43f40f285e904c9014e00f82df0092281a028c5f11d0a40b4124905e8093007c09681fb03f2164c390827e808707ec0fe83f9046901061e29208807f43dc0bf94f6807b070c1eb912e806b173489740318bd21df2012c4fd105d007e012803d0fae009401e82db05aa00c431786290c4607ec318803f05fa00dc043801f131a268c0898998803f00c4012803d05b6021c01f86310c4618bc16a862905fa00dc0fd83d1006a007c074811113b9007e31886230c5e18a417e81fb002e007c0fc87b50b26245c054403583f607e476a8ed3006a08fc4af4037806e264a01fc025007a0fb40e282db05aa00c489783d1010e07ec7d68717132608944d1403d807e00f401281fb002e07e47d68f99140e164c4d9824320221c4475c84ea807f0cf401e915905c100f63e4802480730f4c71d403783860f4428f4025806e00944d48309006f10241758025806e0f3c00b802507a20394209840f00623f5c75582bb132500de28f83ef2aea10546f540359b6e44ba019c3950a3500c64988017003e02940fd81f90ef6164a017c5d720f1006e29585af08ce32ba00cc1c322ed004e9ad93a50f7d001e1b1835f0779000600c900f000e3f8c000848d1c6612147fe846d1c2e3f02000c019000e004c7f18e33006e403c6fb8019000e3f0401c8fe300023cbc80740139f8200040038fe30032403c31d801b202a004c7fe86fd00621a4449a889111ae00bc02080431d52442c7948f9702660a147778a71063e3d6c7ea80a11dd63eaa018c019201e19a433180351f55004e00080330032403c00380131fc5006e6f68f97003640644858fab006200648078669000e3f8c0218001006600f480e8e65200e129404b403d8e16001c7f180010ca644ec13490568037001c7f18ded1f2e010c0008019201e18ec3318eaf0032403c0038fe3000200cc37d8ffd002712dc09c84a1200e15b47f74001806600648078007003640540009019002638cc01f86fb1f823ff425b8434802700f47d58019201e379c128824f1f823f540098f96807f006c80a803d1f5600cc00c900f000e3f8c039803f1f2e09347e08fd5086a129425b8fef1ffa23d475491170a02221477391bd05664b24358806b1eb500fe00d8050807b00648078249048638cc01f8f96800300648078fc100023eac12482431c6637b47cb40019f8200648078de70002004c4858f97049e38ca00dcfc10066001c7f18019201e18ec00d8fab0492090c1238e331f2e3f5421a8049083e129425b88f1203a3fbc7fe8ee70dfa294428088931d52453c142921d087a0c7c794401b8066001c7f18019201e18ec00d80391f2e093c719843500e6242c47a84b720323aa47fe86f70eb9006e0198001000e3f8c00c900f0c76379c00d91412032198c37b9043009e3aa427f817c800300648078fd5000211ca00dc019201e001c7f18de70036004403c807301023b9c7198fef04a23f5481e803d050a09e47548f4d00be05f201ed03d0432087418b861b0c3a0abc11b826711f500ce0038fe30032403c31d80331c6600dc01e8fc1007236246f38019201e3f041288fd504923eac1278f970026405437b90212032015c15a935b002229b41a88355207a40e2009c657050e370410d801300220c6c18b823b055e189413388fb230100f60038fe30032403c31d803d1fde014c349853d1f81014e0038fe3006638cc01b80191bee403a01ec0071fc600cc71980191e66403a01cc0190072403a019c03d1fde00cc7d58019201e001c7f18fc1121605d480c8ea92492385c7738ffd0df6140201ecfc100663eac88885650d0e01cc0fd80071fc60064807863b02ea0a7494b8edb1dce0cd4086803d200e014c7948883111e1fb496b80491f2e46ac7ea914d1eb6018c48a4053808e19b4016814f0b1100f60ba8edb021a0ac414f9297066a1a1c14e8ee72222159403981fb0032403c96f857d1e523d6c0a38063007a3f546aa81a705f2061c0168815009220dc8d58f96807b05d475480b3000e3f8c01e84251bce38340568f97023207c441e403380663e5c024805326763fba029c0071fc600cc7cb8019201e3f046f6901500a63aa40be8885237a02b4924813908f9014e4d38fc080a3405401fcded1f8100ce00c900f0486017446c80071d1a3f8a018c0071fc6006480782431d2100660038fe300323eac01f8e3300a600cc7cb8fc100623ca40289293015a01d40998fef1d5247a492d911680a300647d580331f2e00fc7198053000e3f8c25388871fdd00c600c8fab00663e5c029803f1c66001c7f180311faa08fc7018f61105a) (ReplayFast.packedGroup 6 0x764213946524ba0acc3e889c907fa01ec4de82651386109c14a84fd22c219dc2bf85831fd10acea22857f0b06438a124c21f149903f607e80f7003d08ee0e084290856175c404421987ee086210fc5d904a501ee132807b130a175c13289850bce10ac213821f0eaa15bc3f788c704ca17cc4c2421f8aca087c4b6824902ee06741fd823a849309944c285e70856109c1598571030a092210fc265130a179c1fa823b043e05dc92e42b3885610a445688710382092692e8954847709944c285e70856109c2b882490fde070446389550bde4724aa4892509fa262210fc13712a907ee0d383f30bc607a40c580c503f60aea0d3c0fd27a104de21584290382202203dc2c5030201ec4c78183134a0fccaad407b8aca087c2f382c5047606040c1807b05c2109421584290bae0f144048137056637546ef81a70aaa36ea170c17713ca29541f9913285170a2c8b94137885610a43dc83a5101101ee1e8818102ee01ec0e985e305c101ee0bb8181026e4df403d413782ca0b8203dc15702ee06040c185e700f64cdc4f8892f264e2764afd88c7011608744e7407b82ee01ec09b82e1abbe27c203dc177003a01ec03c82e102e20e3c52e42e1884a109c7ec85551fd10b6e1cd834a858b087c213842b0bce15c43f788c72bf50a2e297809c84a30a2c891421f847609944e18a8f0bc64c9c52682c513f209442f5821f14f222cc99c881f02ae4df44a4821d14210b1613283fb02d60f5c5119327149a0adc53c838324ba05dc215842729822a7435f83991ab621dc2de95d08577016c938428b81fa0a2a15bc3d107da05aa159c265084a109c6ef8dd905663752136ca7f064508ee11d85d904ca10ac213826d13f2179c129908113b2230c455857102ee060c52989de856712642dd42b185be454a136c26d288a1d542ec8253056210ac213856f22964202136c7cd0bb2094c212842b04da150c45288c521020ac613282b3149909b62ec825304ca10ac21384290562290452683c50bce3f6c40488c3119e0e94455888104d90ac615985e705623f6a159c265011247244a442b18856109c21488c3119e22ac44e88810ae20e941cf81770306069c2018a5314a90abe112834c855b1e249c042a18fa6283214ec1810fc50a5649589ab22be263a124c42b084e0922147d12309d241c2145c0f700b639d2144c44d003d09c629085dd086109bea7e825307aa2922136c571034e100a133c5d920f109963e58a0c84b71f3c37192290a2613c42758683275d094e212842b26de1d0c2a042518bd6087c21095f6849f1d540c188bc849b177c1eb840702f6074a125c2f32abd092610388ad0ae1091611a87b2847717ac0e0842b08521654453823a8483070421584290b9220ac0f1423b915a087a11ac6b9290908b63b49230845716e46594227884e26f4110852b1c021742110c45f1379087e2158427030215c210ec08f070a06fa10dc73b1226259a10cc09b03d1083e8aa8817013d082e6828bd484134b3c8c44207885210ac43841ff813a13c472884ec83fb167c9b789e11236171443a893e83f703144f580ba83f318e451341f1823a44ca0f6c5e5013a079e0e189910ba1076e1e89076839b142c06d81c300ba51842f289728397141c27641b79996358a0d8c50709d506ae60c8b4b02b230e20d1d1e5041906262e584de825304a4a4b4017802e26ba0bec017124505ee00b904e82f3005c69a4175802e3faa0b9c01720c905ae00b908282b7005c4c54147802e41ea062c0170189035600b80d4826f005c3204135802e27b2098c0170d0904be00b95ec8243005c782411f802e3b4208ec0171d9d044e00b89d2821b005c7234103802e29ea079c0170dd9039600b8e2481a7005c1b740c3802e1b72054c0171bdd027e00b8dc8813b005c6da409b802e32c204cc0171369025e00b8bec810f005c54d4085802e2a1a040c0170edd01ae00b8a8280c3005c53a405b802e299a016c0170c65007e0168017803e0c1400b403d8ed252da01bc6e30e5500ce27b882e80533e0c78a830f1f7d005e4c98037140e016c498801707b60f7401e806a802f005c20489fe802f00dc50383c5080a21dc00f81f91f063f0c6e78033002e07f4014826900c221ac12b826d14023eec1fb870914d1018602d8931010e281400f81fb1f363f0c1a1833700021e0c7d7405b806e281c019801f03fa07e4081805b14020f7c4c982a113fe095c3708dcf10f2244ca7e80d907aa2654ae38a0280b7007c0fe81f9078627fc15089928067273400f8033141e175c0308a07058a016c4c983eb01ae16dc49840618382007c0fd81f907c20f1403089ff13263e0c7cd9079080a2654136887710f21f9487e80d90bf224c41a0806b810e2812034c3ab29f9018600f90790d720a541eb89928067007c31786230066284c01b8a07040e10244ff86d1296500ce00f8061140e00cc3ed406190b2081a02dc01f03fa07e494a82c480931c84a69404387aa53f201ac2251ee1007e021805b006a012400f8a0680bf03642f281052069007e509801f0c5e188c0d18a01059e27fc3689476808700d402187d5007a264a021c01f00be041c021405f80b60124171405d8a160364287405b806a007c9be899280af0f74b0240358092007c317862300ae0174099805b05b2104c20686d1006a134a02dc01f00ba))) (q (q (ReplayFast.packedGroup 6 0xc1c05e948d162503ae0318b37001e2c949d682b71611018e57e800f164a0f842eb960516721f2403191591611018e0078b2507c22bf42eb9605056e2ce2007c2b323ba2ce457e894105422cdc2f4800904ae0f9c1e581c11d0e244448c90fd10d6213c0f281e3138e23dc03180eb029200ec00780c0846b13d411a42b787c2461c43b90fd28964f12159d38316110ac6166839523dd00d60ec8ab3148a1f2c58d819d02fe2bac8ac9435161208dc01a426d84da52da14ac21328f909b627481ea84a705dcad542518e9e533a124c11f0f421a7ca85802c813710fc4a940698eea298a006c44b089a05cc145809f2b2a52da004c2650012026c5478069001a2a542ca8984801b0994004809b151e270c03489850b4200345428a4d01122524103c5e5040d00362ec81590019081e28e81c3122e30b42e880fb020214cc00f41658386141448b85d1185a14cc04e409b84ca00244c2800904ca05944fc809b138601a42c78207152a166c54285e32a0210fc282852f09b630b405a809d08c613b2103c265001200644e141658136002413289c30bc6081c12482650012026c4e185e307c205944a4808903a629341eb83831446516c128887682cb0f84124800904ca270c0b2948d149a260c128c2650012270c0e190fd2bee509454a4249801209944c24207a67229e20b2c265001203644e1409b84ca00244e1809b130a059c0af82650012270c06c80b501c625241328a23149a109c508921d011e080c7c480751c35026e13280091386178c04d914514f1026e13280091386059c5268157038601a42c7820713f2026c51b8165152a14ac9ec8a65230e21e442b83150e76588ca67844b08a105961328009130a01a42cd94a31509026e1328009138626140b2815f00d21094213809b07ee564c02d8241152a166c542843f04a207aca4f894900fe39a4783811b1d8d090603581e8840f002413289c302ce29344c28a9300322a520d7c5052909061e15e81ea80130024034858f12a2168c2cf8599136226dc50d89bc816b033406f801e813317942828917185a156403b801f02e602d4990400980d2026400481870b3e16644ac8a8a830f25ec4ac859112fd002604c85d70c2e184c0c3897112f60f142c8897f0ed206bc4aa85e900021d5c40c8008835f0fec9e9958112da0f7406989ef12d1061e2eb859f0b3229bc5458769030e27c4a2293d30f92297454883dd2c0a102450e41878bae10ac21481c10bd20f8444e824110ee06bca5d4099a64e175c04c83d1030e166415b89590f9a27cc6f4933f0bd2081c52f88232335061e1e889590f9a25fc6f48323267e179c103895512da208ca4140998bae10942158429030e09244b883fb003205ac4bf83d70bce165c4b0897701322624b0286bf074a21ca124d3270bae10942d1859907f605ac1eb801914e62a045248a210706088454c80998f9202642228fe484431afc6ad421f8ed214ac1478584830f4c9c00c85d7085610a410f81c10bd2227410388771046061c4b8897f0bf2520c2b5896d0ed6000210fc9550b3227ca0c3c59914e629241c194ba82fb0fec0be400d884a10ac3a1936f23a2151a004c00d001210ac21481c107c222741208877030e0cfc20141cd8e86285a09bc441018501ee1f787d1056101a609b807b04ca01a40e68a9512b229e20e6c5d7039a29cc3e6829504da27ca0e6c959039a4ecc53e41cd92b2175c2158429039a27940e085e9113a24447438409143107363b494b70da60fec4ac91c9127613f411c86b90d7e0b1450c406984ca087c1108a95129209940e68a9d0f9201a49da41cd84ca094c4fc8985039a09940bb817f2b5629945478a53049107361328145144607349b68a36839b09940a28a2307c2461c43b90fd039a077c137c0e7122d094e3b483c504ca4974a5b81950846448c369898514ca1dcc51b80e706fa470443b88510556095c2048a22844308842eb826f056624bc00c89f104a6010c4ec42b38ed251143e491c905662532162c0e328c20f5c2f281c30032554caa185d109c256b414d853300aa064c53042b388124f4c4998925126e1afca7a426f93e62514128826f1515087e10f8221056627cc16294c115310b1611089f3124e2314467891311023a1c8c38a2129ba28c2159c5d702320ff4213876905665114a5b87c925760b1443c887f122621d4ae985f7124e1ae427a84f92aa62a2417385b321350b1636985d7078a461c51d85e509fa01044798405142a1ae41ee80e314524f8499a42b384420acc3e489fd124e23144898e8708122742159c221276a0fe44ea918710fe4ecc43a892713f9087e0e18265152a09940448a4d043e50945474295885610a40e085e910110a26299818d02ba4cc211dc6df2881089ea1280170392071c6eb8101051104de03d89bd026e25644d5413780f626f409b93b3139108862f4823a826f08844c783e104ca270c2f4807b137a089c2fb88c321fa07940738137125654349d8899a826f08844c78265138617a403d89bd026e175400b89b6844f08844c7807b137a09944e184f71362245c0738f030ba617544db85ad044d088603d89bd04ca270c14a84f52766272427e84f7125626c4082822109d90a5614a89ab07f601ec4de8265138617dc46188cf10a2220489180e7022a266c1ce86d30ed21f1a14ac07b137a) (ReplayFast.packedGroup 6 0x2430c43078012234217ec00924550b861e280e925890ab604894c282bf02449d1412587964482054c5b906cd00c601881ef024a311c09280a91792003c6a6803102be365c1e28bc907be02246b5838307fe21e40e2823d1b52178c3668d1b04ae142410086b92872136406f844b0a5a0a2c06184f08403244cae98201237d07861eb816a82bf365c1e283df011235ac1c183ff10f6022c6d783fb047a36a411a8d1b28c2057c0f04235878a0f7c1ff88792c0a1afc12b91af0403170c18341e1a8c203741688157013e568c6d14125815200c4007812503c22ed410094c1179508060e282ad0bae0f7c8c3802f2c0a21fc35c8b8510ea038ca3089270bca526c2708557177a16745e141e18062530411a800f024a00c40f084f509fa13e46d282e11a3a08040f78d4e840317941e285d707be461c12b9533005e21e443f873b0d72212c452891310ea137c26c9485017a10cc6d582730b3e4dbc49f82011ada17141ea89e32ace150a170c5d72aa6518416886b902ae36acae981fd123a35b444082fd230e353a0f0c235015200c40f081ef05c101062eb96050442010474386bf07460e1c1c189191236213c3f8887504ee21243828927017e18f410686630b4645c2170c00f04d20b9c1708d4f230e21fc43a85f70b46456c6d242e18bae581402083df07ba1b4c17041e1846a0494054803103de0782184c59f06fa24e20f0c1c503c20c246a78d1d1ada0f7c07194610bca0e0c01788470d7215a46d5430983c2003c18482e719f60e0c49c85a306150c261848d25070624e411e85a31a920b446a14309838a0f7c01786b901c651842f284e10aae08220f0c3091a9e34748c3948110fe07846d54309861210246784309801e0f7c8c3802f10fe1ae443a89270b3e168c18482e70617456c688430981c61794a40949b1b390b86a5b876b1a6108d601881ef015234ec11a8d9905c235741848d0b1d0e246442789c70406333a184c40902490c161f18d7685c302a469d800f046a366427e8125060a095c74389191236213c43a88f705c217da182c0a9024a102468542fd87ee09741eb81c5077a1794a4089e285c3364405e948c85a3038ca5142abaa8a0aaa15ec3df04ae51cca2d4125969e00c40f780a90062003c11a912301ce30cc6248c0f09fa461c1ef802f10fa21fc35c880d10ea04940918927012202f42cf8c3b2bc63102156c1ef172908d6a6080308153003c05482bc823f0bbc9a440a98062076c05481db169d02a600787cd234256241f681c523ba312411a84fd0da61eb43b391990f9a175c6148c1d07920bbc1bc88f3227205a405486e90d721afc6208c01023e45cc2f0844b079e4a1c32f918509c108d63e68a7e83c321d42cf85f68063003c15680311792365c653808907c235ac0f08d4d116e21dc42e92bb295a1d544dd8d8283c32f240448d6b07060f1465383e101d20ffc43b90fd2a1a077c2de86c5188e55646d796050812346a018c2ad001e00c42eb82350bd207841f083c512de52bc5e594ad1b0a0b161be935683c3003c1568031046a17a42eb8bb505fa342c0f08d9909fa17d446190fd233652b46b941e185c20b4412e8e8101ce1b942eb81e102fe0b1217ec5e9004a52bc6cc42c5aa3a35ca11ac5d719262d9437992bb22b21f2465494ad19121e0c3bf837d07ba3f443dd8fcc8063003c2eb83050bd208d417e83e1006108d6007823506120f1420482c4861317a42eb8d3b082e43f446185f505c313d40424235801e175c11a83e1078a41e483182c50d7213d4a5a423585c217a42eb8d0b1a760f2c20b80e907ce208c87e93e51226230c6c885a30f6617d411a8d8a860b175c6498c7307be41e4182840917bd02163e48084860b1ae463983df18ce58145ef8ca90bca1b8c28495b280630f14018896f1a9d0bf669d87dd1b310b865da8b95059b0f1401842c5986600c460742ad855a003c15ed1dd0f9a03c2156d383001e477415e82c5059a353c20482ac859b10240078417104e214c1f380e90fba347412b82ab228e1b4c05e894f09ea50da162cc0f0fba312215ecc7307de315cace8c89044a1f343e08fac856f0fbc3e69386855b17a43ee802519e109366e3919a828f0e0c110400f801e2b2202bc7c30ec202a2007c147055a2c942de82b71672003c58483df2c0a0b12007cb39028e0ab459285bd001e2b74a6e94ad15fa015c58d4147857a2cdc56482b3001e2b740a3925d2246093495482e70f963f0a162c40915f90af62eb8ac9001e2b741568b25078a0adc59c81ef16120f7c0989605005e13d454b8afc856f003ca608adc855b003c56e81db159104c61ef917e806b1a9448f400f801e17a401a4085a4521b8c3b09435010a04c434f8726801f003c01ac035166d05261f787d320ea0ab4303406381ce1bcca2e400f801e0524584825d07f2018c59283e1195a079407394ad0de6408a0a4c00f07ce2b240a480638f9a018a0a4cb2520c600bc075c4f5152d018e56485d7001e2acc03188c30bea17cc49f84f5165a2cc4071919e80c743f48cd93bf1635003e57e800f164a0f0c1f080630b7a17a4b028b3716721b8c3e793ad0f8a2c241fa8257230e2c6c43b949d147d018e57e800f164a0f0c1f08ac90382018c59b80eb16721b8435f960510f217644898b310f5e052458482b38f9645620a4c257143e)) (q (ReplayFast.packedGroup 6 0x7262d780730e9e14ac1e992b5118205843b495ab0b0a01fc003ca61003e45a40e480070e3d0a6e0fc8073052f07142d7874f0a564ad42ab9622852b0f745c64215aa6a0aa20fcc1f9081209b49d9821f118643f49d8821519762f4a136c07302171adc3b49123296e042c27386ef02e60fb43a6925d11d201aa10fd45f119d08565f18417182507e603981f90d6e565c282845f2ae61ba40b983ed07120a520fcc5d7081207e410a84f918722f6c2f4893f169508562fa85f70bd207720fcc409039a1da489181f9296e249c274858f23ee10e404e41f9987e311427c836283bb2f742ce8bda839b1f247ef41ab8af609b209bc5b3026d01ce9d98072826f142422f86a50ec612f409b9596823732642cf8b6080e701cc2d7852b045a01ccad58409023616bc2958333284a17841dd83b70ab647d43e3874b02e5046e2d7821e81c3027405040cf838e3912041c5cb00f313ac990817280e71024041807308be11b43ba80012a961ba49e995a9066a05bc2b285b305221d8c3ad838902e6241c44c80cf122e459c0ee80791359033e79084551e3501e61ac8ef307d609fc4b18b3e80e71024041877500020fd49e9954b233a56a419a816f0aca1d6c2eb8907113203842c787970f1a1e6c039811b157210ac0bb84590eca0dac78d815505f211a427480a080e7020c8ce840901c21e6c3c687970eea00042b283350eb6241c44c954b0dde0fd49e995a9019e1d941b6836b05f20fb40aa807309d2139c03c858d23f20622039c16f014211a403984ed05d227dc26781ab1e36116478541ab9c9e06aa067d19d0f361e343cb858f0eea00042b283350eb623fc41b85d72a961bbc9e981770afa15e40cb818f039a0fb40aa91b5003e028406780e709ce4f1c26e924317b6488c27c8e6d1ff63bf471341cd85f61ce20aac6ef02e60fb422782150cbd03860b780e11656046c78f40e18eea552c37780e10b12162c20385310a6611a427184e902e60fb4050844f09b10386aa5877527a656a40cb818f02aa038427491f90ec616140b985cb2641038605080e1015a38220aac4e309ce10e4050c351019e007a041c08308be1da42d993b1052248c43b18153122e28e4a5b809d09ce1ba40b98449071212f2041c40902de15943b493b10002020c2eb8b2b02363c7c79587970f1a1e6c7908f271e2e199439787571212241c421889902aa3c2c22c80a11e36455c78941559e3e15940bb857d08563c6c0e6845d299201b4789411b9bfe2b1a041c769081205bc2eb83a503f2046c2c785f7118a244c1518155068a020c07384e70f8e0f6c212820a846f490c9b2829a810705bc0aa87690b1a14cc29893b109e61bbc1f68297019e038400f80ad046e020a14bc5cb2a860a5a1a2c4ed11460d120aad3b10ed2455c23384690aea0d1427284e328821f1c52187970f1a0ecc1db8155069a475c1a783ed005a134432f821506a10d167ff8f1d1f423d3c3cb878d0f363fd47fd91a71f910a8e08d840902de0e940fc93b1147248e42be8579236a13b415185d11bd636f46ed8db10f2e06ac2408de2854748e48da8a3909a20ba44fb411b881205bc1d281f90ed200049d88565023616242c5853122ae119c1f6841f086a3d447f98fa32006139427183450ce23b84802875b0d560a8c4778900883f455c0b781ab1e3a3c2c78984e509c60d147668f25054634b208dc3a527621da40b78a392472107c7708ff31e3e06ac21d858502a606640388e29101e046c2678ea48877378403f8581014e1344714811b1d49107e91c93b1147205dc1d285d70ed200040b78565176610d488a81ab1e3a3b3421d8f1b00ce19bc930889711761d5c3ad872f0d2a107a21dcdbd00fe160405384d11c16046c74741f98ed2448c7ef810b296e0a3c92e806b0872163c3cb878d0f3607e21d2c4f909fa35946d092c11b1e08f45e041f989ce039c8b08f1d1fea3fec7e481f9074910e607086ef0ed21d8c2c2817307da113ca9744358bda16742d1961116c61f745c942b984ba0ae2207c40f28c110ae73183e107ce2c120e6c1cd15ad05962f28164885352dc38a9444884f01dc8b444258bd25282210c02f1921107e49e8c8e881f070c2f280e312f109ee13d83f905d110360cb818f003d0dc644a837088170e4412541cd95b62b540e68ad2880f172c2c4437185e60dc21f6c6cf0d8e00b21a8c351003d0b6e9a682da87d7543c79684c2874b42542fb43a38f1a1e6c196439f8eee1e0c196439baa523cd21c7c3b50426541c1748292871b437425f905521850e2634e86a300590dbe233876d0b1507f60ac81fc86cf17dc9e6812686c716742fb435f8896588a1a8ca6101750d3629887390b110d1e298923086830f044dc433d844a0d1a19dc4690b150ce622f84c282070de44c340cb8512553c081809d032601ac53080ca82e317a43f98416803b00740088170866f1d5412643279796167c6d5415f817a057a192c4612ae50c8e047838503790c866e28086852b1d3414a431d8c3e4bea18dc509010900368b9852f0a5a0fec0064319a42623da18ad2bb0e66174216dcf2d09c10a0e13c828307790aae16d81df0eaa209c87e87bf10a621dc36982aa85b70f841be817f03be209c41290fd10a6217c43b82da807f0f8401f430f82fe0512185c74511fa0c2a186c2650061002600488d28617) (q (ReplayFast.packedGroup 6 0xee602484a305c50d962f284b68607179425341f1a84a12c45d1417987e607c2028d38b06060d92024c7c900920b5c693949d05ba33f4a5882571abe0f7c66181511aae0d1411293a680931f24a21804905ae32fc16e8cb518b20704aac8cd107be054425d847480930b5c16e80490772343469e8c950406095c0e083e700a21f240bc43658de209d20bcd4b102a21332028c3c70d721c2c38d86c90d864e2c0bc95988093148c16e925d09a610a4268804906ca130c3e4805087731f24a58848507020b7416b84cd04060ee425a44cd8a460b7426184cd207d12161c082dd05ae1b2438d870b0d8605e435c84ef090a31a41dcc3b9170d13be38d82d709de31d2242c3c90406095c242827489df0b5c385951d1a660b5c38594410336353226bc20110f1132e05084ca89ab46843bf94b689a704b489144d18e161c6c8d0448185be1202050c4d1014210fa268c483091e124473744cd8dc61332267cf1f1e1606b470544cbabfe39f225ec4cb097a334225ac4b518d11326332872f09924fca266c7c90e4e1e1c3df44b1878a12c2265c385070e357a264c6610ead130e9068a34897b0e0c661413ba43a3bbc09d44bb99860bbc66444b9a10e4c3481744b7894e39e225ac20318b112ce22684da896331fc0138d6a895f1ae427a8700895b142c00684da82eb1adc0ba44ab90aa483a251c107094512a6acf8c2a894f03640e1850b040e25e2252c50b26420432251c6f3133d12261e18488877333cc68182f782fe0e3a164c3b905ee0b22250c3c506ea0804a06449f8202007a130c2612a81127642883a110d5126e1fa95bc89330fd48c590512a0a1f1a12fc821290507de12f936883eb07d40fb886a892f139c9c64495967a06145a3448d87922d12245c7cb234112269bc8485a8160d12240c7cd06c111fe3b5810c88fb322c43b847987be1cfa23ac9970689119e233802c88e73edc7dc84891f6110fe86690e9091639fa1cfd5a5125a32321c5c19d0b7d0aee3e593b6849346841cf94b682c7175c30040fd82c603f20fdc5d72ba5044e2eb845a818b1f24062403987220bcc0e2808100720984a948749022506f640d81bc834f489438f950514a504761e6933e81ef0bbc19e40d18306060464140c585e60fd43b5951d07160e44a1986db0dbe09242dd843e812f069c0fd80f7012e0aec02d83ad01a2031408e9354846708cc8ff446b8e86573a231c74f0f5111863b58a530e3e5414a5b445b8bce424222bc517010902060e2803907220204a79445587be22da1b8c7c91ef505ae1eb816a860b060c182433d87c60cf20b5c3fb02d502061e9948904be0fd417981c52a56084c1088081023a52dc1b881ea88a716643dc444182ae1102228c3f303c10cf61bf833c8893060c0de44418b32569a21fc7a706d60da434c9502887b0f9c300443b8bae581221cc3e1058910d643c89131d0d06f6047837f037910ae2f48024884b4524743441f86fa3cda203c3c505890fae1f1939a839307242d1859f1a8109ee2f696110b4609ea020c4fd008108f61c1823c835715f40d5400d838a00321dbc591210108b62d9822c822f165408b43a5800e0c3211dc7c904750ade1e682b6825301bc094438f86ea22321c4c3e12a2d0d8e1f08e6285f3175c17c435f88be144427643518a2254c21a7c3310d7251d21a6c37b16a90d1e0359132868b0f0c8e0416387aa058c0e7433ba20a0ed405d43338d6e1d3401642fb89d200f217cc3c50f710aa615495e88027467400942a9908a46ea151c8950d2d029e48584ee80e314ac1518071014d0a8e02580470ab901c6038807526950a5eaa58775068e05ca0c6d133031a0272149cb530b3e3112123d0a12126122c729423fa26a08fc1239576847f3e3c11f8fa4836b14141f69484834306847058e21036a38a20aac5cf02a9001e4ac800684f7167c6d0426d844a321a0e4cb930b3a2e420c7d1f900ee0cea0b6c5cb080e4d042c241618532195c1494155ab6a0ef2050c495091239aa041cd3f082e325a003c007276e4ecc0039494804702f49e74007a7621f24011800700e710245614023804601cc14b81c8804701cc01185b30105008e003802309fa13e46c7402380e609b40038bb30ed2102417c87970f361e3400086b707a6008c17d80a114a61634199853322ce139c0b687c707660e8a050c0a109ce552c51c40a18d6e0aa427981550141008e35b8ddd1f92063c5298f4f02c20cfc0119167149e2e9c0b68a8c831f0f4c2be84ed1472469471d4007a762001a050c197031e02820fcca5925e1001e9d98073000e37ac35b87690f7e1f0c1da83b307a650d40b983ed04260e3c13d90f8800f01cc003879b0ed21adc151826d00e6001c3cb879b0f1a1da42d985af0b1e10240fc85d70666039c0118a4f1472459c781816d15422b944b243338b5e1adc0b082a905f613cc2c6815502e657bca8f42fb88ce138c52187c7005a084cafa42a98b5e1adc2be82a909e6547c0b9416189da13c4233817307da084c174933c800f01cc9d9876907a60bec29582970e9e56ac03f92b51182058400342fb80e6020c17d410b87ba0f7c58140838ed21adc08589170a0a0a44116845f00ee47e404142fb83f22cac17cc2e91f6d0a8e17982a2855348e48d142a3aa52043214dc75106bd01fe295858500fe492a0fcc29b03f2) (ReplayFast.packedGroup 6 0x199439787591212210c1188f9b00fa294c04e8d2a825f31bc5688c770082316a089c1850d2903be5e98a4b180d02c635c93ca813b10bc67540818bae57f2032c44917c9002e8e4800a8063148c0a1400b801600c42048abf001600c42048b450062002c2048065074a044c463808b2b3a16645f3844918290196018800b0102102460b4031801602040328abf00160204a6080650bda00c42f3806d97ee009461040318062256460b406583b62c4467a92270bae53046b084fd004a1afc2f388f31aba00e6369803c8017472400540158d161c0a005c2b70102019400594c124ba001c1fd95810072067c0a683d3038a448c00a82e905ea0a2c2f689571f860e8c7db400b8bda5304173800b01023f0c24c83fb2b0249748918a3d033e00542e585e105ea053490389571f6e41643c2878d0b761ce43cd86e90dde13a4273812f1fda0cba005d12307f61594205803d0d6e1da40c694c902e613a42738001089e085c7cd8fb31f6a3ec47c1867100da1174237800a80cb0fec2f68065000e1184a6483d5038a45542f280e328c252042e8815d12ae278c04e8535013e0ef430f953711f213b46f991750b761384140827d20623af4573406580ca0c342f394c1038a059c05880ef28fe2bdc59480331641059e2f283d514a60e4471d849b27fa1cc4a7985a52b1a550a077c1c50bca17448aa806529820b9c1fd80b1001a1d3ca3f948d02ce083c2978561258607fc05e95370f0a13d47278bb1199a023c2c78366816307142f285d122aa0f541fd89e3077a02c40f5809f0582057412440b182a6523c315853480cb530417383fb03b207142b2840b007a0a240b294250ed245542f294c90dd21bbc04e8bb32586027c92a833304823bfc83490a7214a02c406680650ce21cbc3ab8ebd01de202c484425981ce09020bec7a11ec657d2093c09109f2049a040d1c90101050e06c8e7502fa011c02a814309a21062125c24b0b32167c6a4424b972616445ca4245ac0a2d02114c5d70b22165c5a682451695086e489824481030964040821b154e2aa41ef85d7230e581443f8aa507f621d41d2800700720edc55885e11479086e12c808109fa086c5c5822916f20e9401c8295232908a62eb9605004a08841ee85e706e62e34125830c843713f41ef821b0bae58148ca83a516f5086e1ef84fd043646541d2421b87be13f42f6821b232a00c210dc1c50d6e1da40859187284a21fc5c18875124e163c2ce907d030e2e0404c8b40821710d48c3408184b2175c15482291602042c57883a508a6116c58188c504360202085c5d70bda5814743810b1236102c43a845b006108a61e285d70dea0ff40e283df230e5814a99907910f221fc35e887508b60c341d282e715e6102c3b48fdf284a2bd4a648afb06fa167c11485f70f361e6437e90a285530f1412c85ed09fa0aa418483a5000e179c2298599289a37d449c88c511921ae41b9838712261fc44b3873b090234843b5849b0da61c0c34487a5180a17940719461094a53842dd44a58aaa1382240c08119710c261548259078a13f402081c50bda33a45fa83d50bca0c2401885e708a637d467586b907220bcc9fe8a53093638ec2d287312a860caa184c40b29d233ac1848cee855309642eb84fd00821bd41fe81c507be461ca99919510fa21fc18683a50fe221d41738485124e167c01e86d30e060aa4a128cf885530c343b483fb08165324344958100020aa42644343a8c2022c88d425984b20f142eb85ed0686566c5d28ab71732102c8c383df0062465443c887f09ea13e4489887517820edc1228bc6868709641a184811a5212661c8876b093112061ef85d70bda461c43b887f10a221d422d8031074a102c99a8cff01ce126c369920e8687566c12cd4c1078a175c12c8ab717322ebc8c383e310f221fc4898875068646541db84f509f22f1c1f5c24517810d0e5cc918710ee21442f68031074a00f45c486d307d62dda12cd4c1148e530424083fd038a17b41be90f708a621ec01883a501160b9c1fd94c9007a3f7c3b486d304b22c346099425051245540b2809f1a8e07240bb95ea84b343dc1ee837d27b6175c3d8863f08a621e41e282290f3643dc43b885108a60e942f68031038a096465b8225284a41a42cf8d1884b30fac5f983d5105108a66fc9067211a40dc11483430e5e1f9412c82fc88a7179c1ee83c50bae0df422944858b461822240c48129823562240d4c107ba0f142eb81c50bda2c5c5d2837d080221fc43a845b006250946b4859f184217dc0b284f91ac910a61e3825707ce4c7c4e34051878e0f9c02843b98bca036402e831d09490c4e17783c710f20ee442b8312877321dc43c886b122655fa1c7c4b9205e1a24777930b1c85012624080490772102461a4301a79614b41f641f18bc2463c8fe84da809347240248301097a2e8a024c301009233f42048301183d01261808c7f07c20f140248d6f0d7e4d8c60f85d9038607c46b34301860210241c7838107062dd21c7c38f06020e6443c891326de036c62185e109590c061c781ef00920b8a135d5c510f1014612b86bf00a20c041359392871f0ee4167946b077210a41c744758bca4c42214c4090782101443c891326de036c3b58c430bc2542c252438f8772054416792690782100443b8847081243f46088be1095230ac6218253071d))))) (q (q (q (ReplayFast.packedGroup 6 0x2f42122ce871222247487e888112ea10bc11bd4ad184508a617f93b10035089e2d7918c842f3a1c48d887508b62f7a07cc3e107ca2e9a064c26301f2032405d40ff81fe0b220ffd5a5073e24b44d0892083bb1e6c4a54111859e09741e993f082170bfc0f7801a81f704840e740d18bc2040407d80d50966007a00dc2b70036002c08580d103ba04442f680c503fe1f242b2819d264e12547ae41ff8bce17b406287c90bae0f14040858f0b22165c5d58bbb2906061435288230712244c1b995852a990446068800b03ba042c00d85e7013a17b406287c916ba085c5b1874f03fe163c2cb8b610d4a118c3cf835b02222d520ffc3df03fd085e1ef85e70b2207fe1a682f883bb0274068800b16be042c00d85650bda07742c7859712ae2ec4352874f16be03143e48ba702c6118c3cf8185104a0dcc3aa885f055e2dba0eec3e70bae17b47318185018a2e9a068c10b0036027400585d708b6233c44091870bda159406287c9033a03447ae410b80360274005810b03ba07fc10b8b3d01020f148c3906310f213d410fc9130451085e0ff9327042e0f7c0408591059a00bc0978ab0842f0f7c2f385d716c60f144f441ff96922d7c2eb83e70aca17b499389571cc605dc0c28a53174d07760ee85d7043e116a0eec4090bae10f45ec416396be520c5d3410b80360274005810b02c62d245a983df0bae09120b1c5d7087a0772085c10b03e6042c1f385e70aca07fc0b19327041f2f1c21d8b8283ff17b45dc8b7f105e13f42eb8e87155a246c784887512ae17ca0f9c5d70879042e0f98b5f16ae042c5b441f38bae077622d88c5119e244c4409187192e3a1c630401b856e006a0eac36f0d4d06262eb95f8823707745f140b18a1617841138017284a033c219810101aa46e202cc25706323a1a00dc01b00b20c3401ac7c90a464f143719229286a04042758761006a01843934059a766006a016c11b0b3a168c5b1401b8016006c186802d1b3232a462483c50bae3c24193921a805b006c186809d001601640c4802d0bae0f9c04081d5169e167c01780b1188107561f39605180100b61f3802c8313175c61983e7061a17b47848bb512ae398cb03817714a635ca02ccbdf19260f7c186802d825e00ba00dc00b013a00b40c481d500b2006c2f483df0526539202cc00b00b107565f180598462001ca748058831330dc64b823129d236542ea8b292bf2167c5dc402d813a002c01681890bd2083c00d81d5074a08c40f980810b3e16745a541d587be06242f4820f03aa01640f9c5d7078a219427b8c3883ab1754a72859f0b3a58145c0405984620b9c02c8007215506261ef8769003607541d280db0a1600040ff84f703e6108464c86b9031208b20f9c3a50a16036c1e9801b07be07cc8c3893d005e21dc39d86b90df221444748f6709be0a9c2e58255045a08da0ffc76900020f7c24c95551f4207cc1368c5483e719c40f9893d005e1af439e86bb05f907568c3887910fe244c43a81d5046207767438bd083ab006c1738fc300b207540ff8ab883ab17dc7da850503b900b6005809d042e0754124801b8ed21adc3a7852b0b5e006ca1288c100fe0a6c6df802c849308c461883e70462175c5a4859f1cc6581c0bb8a53184508c61ea836483ab002c04e8217000e0b9c6e88fc3284a175c02c81d39586063e27e817080b31da400086b707aa17940e9921503aa048402c84691f6619bc22e889711761d5c3978fbf0e9a1e340b9818f2771085e24c8c512aaa320c1128b5f1f5a37341bf94251f3a32443cd859f1f45083e1f389172b2e039c36981e5104e43f442988770739081e28593a083ff13f45f141c987861df20c6c27f0f32164a0bec00911da1b62089c4fd0225059e656948282c70f142eb903a829b05dc14841438db60cca09bc5d71d0e13dc9a2409d826e02745c5800b18d6050c69285990bae581cace8d208287256409bc00b013a31ac69183e1171617a409b85d7078a18041628d252aae348209bc09d1716002c6358d2307c204dc0b18d24826f02746948d23013a002c6358c050bca0f842f485d7078a58144b78ce9160203be2539460813b0adc04e8b43001602740778b8f02864c9c09b4143878a175c90d8b5881df02740058b59173217a45c783e10bae0f144b78043154d027600585ed013a053407785e902860f841e282c5018a301a0a1c5ed018a050a09bc24b026e07220a6c5ed264e03bc2f49155018a10240a1814d0b3e0f842038d2e829b175c1f087c90bd21804b038d310ed24ed411d944105f21b6c1b9833302f9050e69585d707ca581c30085a30b3e050a077cc6f0bda03146368453276631ca062c7c9233a031204ec00b013a2f4c07785990b46167c6078c0b04a230320a1cd3b1a6e094469c40ef981203bc52985d702ee0d8a09ad425061904be35c805c813b45541ea81c30016027473c8f0902ba175c09781350392081c12541358bd217cc46188c521fa244c09a8a531c761c7c0bb807d0bf2298469f8e8719d904d62f485f3119e2204b038d2b28f232e2097c3d51cf205748aa81c318de04bc6368a531c761c7c3b5807d14c20ee2097c5e508a6129c639409d8bca0f542049327242a075417385d7026a04bc04e858f0392092c3b48465031e37ca04ec5e900b23f0c2f98fb72c0e233c3cb878d0f0222047dc8fbf0002) (ReplayFast.packedGroup 6 0x2d6a019c24d05490056019801b002a4df4032800b013a175c5ea843d12b23072032c033002a4df4032915f12b21f345ef85e9277e1eb419b8c2880cb00548af80330bae116c8ee8033002a4df42eb80650f9a166446289131d0e03745e98bf52c0e577460340dd918a244c461885d0f9a477421e811b2bba2f3c5eb818301ed0196609843d17c5005614d803301ba002c07683c90bae076c8ee859908b6230c46288c9118e217448987f101161ecc35c87cd2aca1eb43aa813709fa00540328c06802b076c3e695650f5a1d5409b91a10da60c145f48015184a06bc140413798260c14523411f8a5a141419281b481db037400581c500661f344ac81db2aca1eb41868abd0eaa179c2cc811715822b1c1f181831aee0c2443140dd8066006c06e809d0f9a256418685e70b3207cc0c485d70be6231c0458c4d08924efc63c40dd8066006c0768007061a16643e685d70792045c08f845b118a231c489808b0f661ae409b81bd28c2038c2f28157043a315406e87cd07de015c3d680f505b64f5a0ded5dd179e11245eb413788b6231c0458599030210f4b038323277e32e208fc5d7023e10f422d8abd15c6231ca3083850116110208fc409157103b601991dd07de1f344ac830d0bce16642eb8117023e116c461885d026e08a40de8c5b277e1f0c0768c5e837b175c2cc85e704521f74b0393bf19d504de22d88c310ba1f348ee83ef026e31dc5f193bf0f8603b4152413788b64efc193411f8bae16642f3811f02e22b3c568813715b60164a528ad882e3175c21e845b084a2bc208fcae1087a2c32076c755060900ce076915f01da076c0198007061a03b400585d702e22a7c27e87cd2aca1eb43aa8b430bce17d4461885d167e047c5a341718066001c18680ed0016477455b87cd2aca06f2076c03323ba03b49be8007061a179c0b88b9916b22a9c2eb84fd0bea230c3e690fd29064efc5c64171806603b49be8007061a179c0e1801b23ba05c40f887dd09fa2d6c12283c916c637d42f1946101c61ae42b441f1a3ba4df4003830d07de2aa412287cd15620b448cc943500ae178c06e80e30f5a02b40a582db07da4f5a0b8c5d7174a2adc1e4817081db2d0c00d848d0bae00cc8ee80ed02320e940b887dd167905c65d28b69048a05c420b8bc709ea13e4411821b178103b601987cd12b257741998b4f003603b45cd82b505f103b612282b5169900ce01981db168600cc8af8b410066002c07680f9091a175c743825712222a7c27e8025042e171c2f386d3263a2d3c33b8775168d03b68ee8b5280671f341f780570c6a4efc4ac80f923ba0d3419e803316f62d6c5d28ba104be2e6a019c81d0da647740198b5716d22d941e486bf00b2179c1228df5017a2d8c27a81f0806747740198b890fba4df4552403387920f9c2f481c123ba0fbc12b825d0d7e3a1c019937f122224644289329263a1fc415380ed045e1bfa19ec0f9067a2d121a6cb9916b22e345ca8b7904bf097c743433d967a2d0407c848d07ce070412b825d1d0e244498e8b4684bb2f2c12e8bae866706748d88f5c83e707cc569432f8a1201863719229286a1ca43b08060864f230c87e9483148d0c8690e930f03ad0c66ab6932e837b2d4c2cc8c13148e06f45f94309915e53348b940e58dd6039419087a284bb070412e41bd85de060c0de833c860316ec75e411f86ee047a17ed21d261e074217cc09d07c6006c15c8b9f030a16443de903282cf07c40b0816685930e0c1ef82f8825f04bcae9421f87be175c2f3918710f2087c8bd42c582622d0a15cc01b00162d6a15ac0db0a1617849e5816126421b1c068808709e21bbc0b98301077647d2158c0c7093d0abe1ef82a6818b291406240a18b1e0282154c5d908d505862f08160840f040410341f7813a349a00dc2ff0035031e06381f68517071414541a38c8e068a14cc29927310a6e4ac830c826f04dc570406d80da2afa14cc3af020e4c8a14ac5e70bd2324a149c2451b290a266528245190102660e185e50ba214c4067876901320a42068c50b01a10a069b78c26806b4ecc01a426d87ba316ca568c5e84c70f042eb886484bb0bbc1d4948284a30e047e3410b86ea042a10cc5e10abe1584297844d0431092e1e28752848b272c1db42338682461c698422989fa146210bc3cb2405059e06884f082c3071c34d41138f9a069a088d3b10619042e0c2838881f3085c17f801b26da085c17f801b01f254b438f82b5093503e617f801b042e0dc417f801b042e0ac41d280ff021610242eb8b3d01f204445d38aad02262ee2088c5d70bce04441148b528223059c55540ff842e0bfc00d80ff074a166400383d302160444179911f1bd63784529871f04660e8a088c2ff0036085c08880ff87f254241e982cf01fe374415c411182160bfc00d821705620e940038599033a04440c08f5d1ea21e0495d41118b32175c22d88c7119e022c440811119062b5c2248c5082230e6487b8387189d03fe1e9825d059e036c06481110532058407f801e842f085c17f94af003508a61e2896e842f085c758815d264e17940e182ff00364ec418a4217842e2d4c10b82b7045209142eb8c49186e0f84300424582162f8c10bc2b70216085c2eb8b3d169214345a04217856e0bfc00d8229042e09145fd8c0104930f8465695f6842f042c11485d7042e)) (q (ReplayFast.packedGroup 6 0x5400e818f17710076003800b00ca0054039400d8572001e0038035010a001e011800d0946001c012801d0052003401982b5010602c405e8c49181e0164600403380520e0c1e081fd17ba311462085e907c2098ca4884f701ce0d7c61c40298bce2a4c2cc82c917a5007600a8007003a2f64011d1c9001900760038015001a00742518c08803b00340128007002a175c21e81fd186602c4618400d804607bc0038015004a008c89183fb003a0e0c17f800d061a0e943b4803d27a60b9c1ec82c109d23ebc0aa81dd0b090036012802307f6001c00a912324ba071400e85650bce01842f0828b001a14b451e847f2a361d2c273803328da013c0bd95d5005101861e085d703fa01846224023804a02ec00e80070046044205dc025003a0e0c003801500460e9485582e71f5e1e6c7db801d004a0e0c003839910f2244c6e88023074a0c341e082ff284a05bc08d8f1503521812011c38315261664076401d803a0fec0038015004a448c07381c5186e2b0c27e81fd18621784a128a3d061a0034a8d8599004600ca00ec007002a009400e85d717b230dc56185e909fa17d446190fd12ea08da012c0bb298200940f780ba804b02ec8e48025000e2d4c54f8b4309fa0f7c2eb9605232a0e945a04061958e018460640bb817600d405d8025000e038459e80070bae128c1e083e10bd22d4c1628b4f195a13dca53826f1695038605d80250a16128c1e08007043e2d0a05dc007004a038418693b101750386012800701c252b459e85e70782042c5a340e1804a001c05dcb3d153e0b345a14085802a00b618d8084804b001c00a8b48803b00540038bd9186e30242eb81d2800f001c01a800701b2020c012801d01c200b2012c0072392001c06c8083004a00b600385e501b200740e182ff0946017406e93bb0d7251848fe81fb019a126c48e8769110208ca012c00701b2020c12280070bca00745b193110175001e00394c1081200740e1802d004a0e0c0fe80ef01ee04d2077c5d7073221fc43a848508b60c34077804101323682077c0991a1d00960e180ef026a03bc003801d0782179c012812303de2e62091c5e70bae461c1ef824b10f246542cb891309ea0faa012c0070812007401685d7078213f4012813103de2de2077c0070812007401685d701de0c3401e86d30246049c5e38743142e54cc15283df032a51645cc41278bae13f410b41238bae2e0c3a18a172a662df41ef819528b22de2077c5e7048a2e0c0128bc6805b102400e81c301de0e0c0fe802d026a007420480e101dd03de2eb80f6805b175c0168221166903be2eb8aa5156e0884b02837507be2aaca568aa681c3175c09140078812001c00a80858f9252bc1974007803a10242eb8007010a03841e081c3284a0c342f380ef16d2048e1c180f7abe2116a077c5d7004a13f4098826d12dd03865508acf028e2b82042c5d7003a0f040e185e907c202140409079080a1ae443f9425035e21d41868b2d0e8225bc5e0408587820e0c549838904a60c32003c0852766001a016caa503fa2bea003c015010a001c00e83c101324ec41738fc301c200b47db878d0f363efc7d7874307062d8a070c5d70bd20f840408b2b12de09ea042c0e1003a0f043e48015061a179ca57832f0f9254ec1ed80850bae251a070c30d0bce007417f8245081202ec56d8c65004a0a2205dca9307c2083a030c3df12dd00760308019003a00d40308769003a0bfc05d80cd8bca03640e1805d01ba4eec73c91fd0f6d02ee030801d0bca03ba030c01d2392007406c80610107142c15a803502cd018600a801d0bda255c2eb829505fe17cc46289130bca03640e1805d01ba1ae41df8e788067139c26d401d803a1794019803d039a0fec0e182ff002a006404c85d11766033c298817300c2020c0918d948107179436984fd0bee08e446486b9101a0334a9793e12312113c0eb8241075e02ea030caad03fa2c8a00ec01d0bc600541868033298201845948bb90bae0f2422d800d118a2324489880d0f661ae40d784e11b1e02f40934061806600742f18015061a179c006806109fa05ac2eb83c9004a17d46fa8b7f11921ae440681af09c2057c6834061955a175c1e4845b118a244c74387b30c422bda00ec015006617b44ab830d01ee179c17f94c10526007412280251a1100762f281c30ba20fec1eb946101c600740a780e10a6a1ccc8c480470e6e52dc26d952f077a1414273827d060100ce0e18083284a005414a830d026e018495d94af295a1d545dc8033192d018600a840900c22ee45948c971a7e16640c44137802a0a542048137257652b43aa8163004a2dfc630824d1a01058e56b8aad049a2c6209bc295061a04dc27e85d7105e31840c78cec826f2b5c0b88aac824707f45dc40838bca070c00a808327661da404c93b1000e0b9c5d980011f863edc3c6879b0f2e49548eb8fbf1f5e3ee47a38fb30e5e0cfc332927508b1020e2f280150bae070c17f85ed061a0a5407b8957081217cc46190fd0246020ca5794ad064e0a22041c0150106018628487c900c1048e00a85d7052a17b44ab85f3118643f42e88123062a4aec8ac94ad029e054c3c187812432058a091c5d7048a32440c78d3881ef091459140cd817a037c0668259024503b655c893917c5037610493ba802b4e0c00a406581f22dec5548ba50856) (ReplayFast.packedGroup 6 0xb961e6841085531afc1e583dd06fa4d8a0b1c7d914fd05660728bd102c60b943e983fb02b20dcc20d83cd17ee29145fc8379168105665a0816305ca03945e8871d056e4c645228c0117ee2ffc5fc83c90e860bbc154815910b50b965fd836715762d040728bd102c61c745228c0117f2060c1be90f710f6022c11581e717f903965a082e517f647744ac8c0106ce039455d42e582c61f2c0b182e5198a30021b3c27102c50b960b187cb277e2fe4afb837d21fa21dca5d40e582c61f2c9df8bf90bd6466c41287ef023206143d68f9f07de1d54892824d17fe2fdc2da8395083a0394172420f87961ecc2ec8146824b0204092820e86c31f3407842d586c20b541b78367082600521b3c7cd06cd0dbe3e683cd06cf10dc16a8415072a00521b0c36106cb0adc0244363808601221b0c2cd06bf1f348ee80f0869b18b48c892228687141c2ee95872891072eab6930503950c861f380e9095652a2139c3c704ae080c42682728247042c19f87d107a2076c11b82d1043a040c14685e302fe25640ce8123133a075c19082031edd0cfe3e68014854f0a9c08181f6867b0d0c43d40d182c203449e2415d82ba3d0a19bcf9d0e3e0c0a199c1b5030205ea197c3c526c50c9e28584ec83fb145c9b54005890e00120f3c59b2bd502060408c8103fa1f2c1fd925d2b021cd461085df03cd0c962ed8496810302046104007800e51aa18dc0072b5d01260038048836f001c0db4315800e3e52189c0070d8903c600380f082a3001c0a84309800e5482181c0072a210c06003926885f3001c5b342db800e2e1a168c00716390b360038b0a8593001c67942c5800e31d2160c007172d0ae60038b3a856b001c59342ab800e36a2153c0071a650a960038c2a853b001c6ab429b800e35ea14ac0071ae90a4e0038d9e851b001c599428b800e328a144c00717890a060038d7e84fb001c6c9427b800e352a137c0071a3509b60038da284c7001c623425f800e365a12ec0071b5d09660038c9c8497001c5f04245800e31fa120c007192908e60038caa846f001c56f4233800e2eda117c0071b1908a60038d9a843f001c67e421d800e2c5210dc0071745083e0038d668417001c6b54209800e357a0fec0071add07ee0038bc883e7001c5d641f1800e2f320f2c00716a1078e0038bbe83af001c57f41d3800e31a20e4c0071a1906f60038d1e836b001c5ba41af800e338a0d3c0071985063e0038cbe8313001c65a417b800e31620b8c0071991059e0038cd082c7001c601415f800e30d20aac0071879053e00389be8293001c60f4147800e310a09bc007159504d60038cde8263001c5f84127800e339a091c00715d9046e0038cd88223001c281410b800e2ad207fc007182103e60038d4c81ef001c6a840ef800e34f2076c007189503ae0038dac81c3001c6c340dd800e369a066c007165d02ee0038d628143001c6a2409d800e344a044c37d02fe0f8407482aa8103001c6b785df0f9602049a38b168103001c6b781491ac22e945228d5906fa05fc1e283e1010235b415d8d2901d2544a040c007011235a46b781491ac22e945228d5906fa1f2c1e283e1003a29dc6948755010102260038d6f029235845d28a451ab20df41e28089004e35b2044c0071ade177c0e187692b5616042d54085878a0e1c9ef408187f21f0a028c1c100a101ce06d944880db17741464065800e09fc66c4061800e33f44238d1680b3132c0508059087e121c868405989265782027c0071a1a57946af4023800e008c58a40418bb25812019c3dd0e8646ba017c3c9080222a42e183128053001c0444023a6de2cca00ec3df281e52a200dc5eb0ef900560038360801b0f04216400b8f92069a003c007006a0214003c0f9000e128c0054007801a001c00a800b174a006c0f78c808037175c1f086010221005600584a3000e0054006800b003a07bc00d85e900d9007600a800b003a001ca6e8bd4803b0e942f380070bae003400583e1078a32b44b79483295a2c3a00ac00b0946070c006800b000e10242f2801503de006e032802915a50056003800d001607641f0806527624aec2e8830d0eaa149c2cc829c801b001c00a800d18f607bc005400d8016128c00380150bae17a46b0800b162213f421585f519ea230c1d290fd290652b46a9400b800e002c04e800d07be007400d8023057232042eb9605230e317443c887f122621d422d8c7d016200941054023803a006c003809d001a008c0178c210bae10f46b680191ad2167c040402f801a001c04e801d0036008c2f483df002a00bc913840510ee43f40f280e70066175cb028bf68067179406c850b1ee64afc02e402f800e009404082b50b3e306a012c5e528c2070c06d850b01ba467c207402387be00bc35c805d1689007600680070016007407f802515a6320401183a50053010462e4025802a001c00e80ff013a00341ef85e9004a489c3be8b1708762bca00ec0070572001c04e800d059a001c04e800d003a009420483a50bd20f7c656948303c605dc5298ac0804b0034003809d059a0f7c017906301d62afa011c09d07be002c5698943190100762f480f916f60724554400d800e02740058015001a006c63d8b9d0bae10f46ae87690162305c181946101990036003809d0016005400680ff1ac231ec3ee8b10801b175c0068007013a))) (q (q (ReplayFast.packedGroup 6 0x9740138387024d02be04f807987aa070c17983f51c761dd4aa592f106d61a0403c9502814b1f3408e409f813e0e4c114409f86e6027c00981f100520204052823915260c34aa586d30de603dc07482bd037a102407640a5a4ba07c404f8013005202041ac835306ba05dc07883f506e61e643cd878f024e08f4047947901d621dc43d91f501da43f404585e3064606e40ab91030ac20c3479695f70b36063411c80dd0322111422380a501e6326c71c409f813e08e40f88391010202bc11e80ed016b006407540af9526097204fd25d03e206541ac825d0e3e020408b809781d6025c07640038ed60e4c169829905a602bc1698079013e0fc40158fe127320eb41d883cf06d20dac161813b019202d409880030186032c10f80810d7e3eec7c187071ce1032e1c28f8504060562061c21b2bb20b6a001c13b0e261c340a0813f008a10347388002816b148409f80d502a617742e8409f87e24d4203cc2bf25e101ae35f820e80ab0df41c1829c809b082413e8103052900f606b81c507f600f402681ab0bca033c92a85d1013e56b429880df00f1013602a828f01ae1da40c3819320fa01342c285cb016a074202ac16501ad0136055813d009a0eac06b805503d622fc0f640558756572445f806a809b052c023805502ea013422f83390ec61a8c0b984d4809b0134055813d01ae076c0f180bb045e08f4149404d82ea052c02a8047009a01640d281fe809b052c023805502ea013406182fb2209030e06580f10efe1e6406b81db0b16065407d83031cba39842388e5a809b05d40a58055008e01343b181ff0d3e030c2d384ea809b032c0a5804700aa05d402680d703b6046405581a500b206a408a80fb036206cc72a40fb812603ea0d8c0d703b6052c023817500aa032c0d28059023202ac02681a9022a06c4241824703671c64a5e41b1829601540238e2283534cd41cb83031d863b0424184911cb50696272910482eb035c2f281c524aa44ca0b4c1e301760e0c117414b815604f4ae48346827b006406b410583ca040c152410185820a9c13d40fb812206d206bc959015605249e981ef015603fc152839702625554a0140cba392042c055821d038a4f4c168942502060a32055c9592982032c20581c5015600a48e480c782160b4400981d70552176406340cb819647240148136818f509414640aba7a60a548e481c5284a09f415a82330052040c10440a78086079203ac6bf01fe05241c1806d87be095c26b834480af0f4ca9990790e760d3a025c7cb00ad00fe15c838d097e11da008c0750a2a01b40258075007e472416780110caa01ca008c5b90b6a16c49488a0d002225743cd878106da3b6c8a081b080eb012c02480a700ea1c7a053c049008604c203ac07500920f4c02582cf014e035c14280fa814f0b3c03a850b054604f203ac04900960b3c09c812d014e1c7a025c26500ea0b3c285935d007e0b6402482c1036a07cc112804b066d01d6204807504ca04c203ac2cf0a164d7406d803f0156031c1bf82cf0a164d74204803f00ea03fa063c2cf0a164d7420480db007e0a94055ca0d28921e6c1438797047d01d61128f9d00971e6c7d6403f996600fc269803f027204cc0968049018e0b3c09880ff007e012c16c8139026604b402480c702bd012e01f8139026604b402480c700ca0404276807504c6117c27880ab009613743678174818f0f4c06381cf23660482080c40928f221dc87e8861049500fe01f8cb300cb10240f2403f996605a408282d9059e0b7401f81a9063e0f4c032814b0f3250d43e19407076a24a2032c2d9059e04140d2813102d206a418f806504fe46041ad914106aa1f1a032d1c902d2041416c82cf007e06a418f837302ae040476d846904fe01940d7816702f6166c2f5833320d9040608083268353472424c83031c423f2c0d68f49033a081c8b441a5808605a20c6c7c70f061f12082c1a5034205a41e9818d050a0a1c13c821304220c5c285813d020a0ac40e38153077a0d5c0ce8261010e1adc2338584831b142c167818d0c160e449ae8366831b0f4c1c8878f06620ecc17a94472b1637c49d0819882d300fc16c8049269e1454919860b245e17340b781a1034a0e5c3cc878f06a60d5c1ac828302d2258c7938f211e3a382c2498cc0807f00fc6598048807f32cc01f4169831a18b201fc3d3018e0b7416782d901b600fa07dc2f307221f7c195834d0e9e1b2a01fc511027a041415d810101f61c7c0d482bb01ce0c0c8b48169063e07940c6816702e200fc0bd41699e920c4cad88169052106a615d81a903420b040da83370e3e0c020d4c2bb07220d9c3cc822d098a56c427480ed06263d5c7a786fb1ea5069626781a9034a06cc7a841a99c5206a4709422d833a562c299822c86cf3cac71a90091f5a06cc16081b5060308940f942bb9db6425c26242b9871a0ae4243846f1ced0ae6737847b218d093618080ef07ce0902009cacd0572004c0ad8ae080272adc00982bb001e09345498b28849b0aec00785eb00260ae483a8755049a0d9a15dc2b905762ca43ec82b90b62181c56642bb85720d9c009838302fe0bbc1e482b9284e21dc15d89fb1619004e040836f03b20ae458f87cb002606741b8401385720aec58687cb056e2bbc174822500263e6a1b8cab7001e06047ae436f948a0ae21b3ca45163d) (ReplayFast.packedGroup 6 0x4c00b80cd036e0ff4014805703c608f41498169046a05ac04e4063815e023400b80cd03c606dc078806304b20734a22824f061902be00b81b7078202c43e480ae8163015c05885e307fa005c066802902d20e6443e87f10ed602cca8580b481670ff400b80cd0ed6004c0db802900ae05a407180b2816b1dac009810d0936112c99086d3095e1382059c09d046a4aec05040b1802e0a4c0f1823d036d02be0f183fd233a5594062826d04b205a4013401783c60f148e48259002e09b40578026802f02cc149852b01621dd4aa585af0b0a13a400b40b38162552c8e4825907c2078c2ec823d0176555c529871f0026065c3409605013a00446e8929e8163015c0f1808d06fa0f148e482592b2210e443c85bd122604ba057c387023502960528387070a0822052c1670706069a044c1e506360522039c6b503f1018ea57806307060f0408c802700e5018e01481f700c60f1408c801d00e74ecc186406380520df4aac829c80832914046837d07ba15142c785b10b6a0c340c18063078a43dc013887b011606ec0ab946100e632640208c6280e71f2c0ee8fd680c7056c1e285450b620c3403192a9193d018e522809f0119015e02b8c2f02aa02245ed807300ae30bc0aa808917b651940318c3b1f3e2d2c08b83251871022602b8c2f02aa07640318c3b011202343e9838a8113015c61781550fb20e4c5a58057185e04747eb8c19070a2faa039c1631831015e02b80638a52055202bc057158a05545a580630f9e4eb46058a45011a0224052406398762d2c02b8ac5078a055461f806317b607141fd8a450f96122c04694450da619f41ee8183284e0df43aa876110ee21e443e88bd083e217442589130fe230641a583a705da0bc40398bfd07360774a2940738d7e088413b91bf0dfe21242ec80bf0486068a02bc15500ae2914046405780ae01cc61f409f86fa009a039c09f02a9015e8e48bdb02aa1484057887710f243f448994831876015c60c936f25ee30e202bd1c917b602bc43b90fd290630ec1ee805701ca05140bf8b4a80af055429085dd0022036c6e880b109b601cc61c943d2486176402b40afa3923f745ed40a58c062f6a04fc09f276630ea04fc56504b5025687e8bfd0bbe02545c095f70a0e4f041864095878a14840218cf726de343c97b8b8113023442031c5eb078a2b1400d910100c6302a046c08d1ae20a8414d408d811a32141f083c5080a023464283e105361f2c43b90fd1752514ca2785b11af1023614d815b184901ae16082c5152603fc07c823d003209ea029c123026d011e2048136805f0f6c1ee83e3056a0b54172402b81b600ac0a480050022142c09f810705463e6c1c88096800b00ac0a4815f070e092c002802f1f5e0e1c7c28029026e0f140088133025a04e49ef802702b23a7476c8fc910f2098c1028913016604dc00881591ba603043ff88a102225094035402f805204dc0af8387005e3ebc09981391fd900160158149005204dc0af83870496388404a808d02aa014c01781591df23f147d780471b963f3c35f8005002614947e4405382be0e1c710809502aa0f1491180271f5e098c00881590d4a16cc0098fcb035a0512023c15f078a092c1c3802704c6388404a81550b660682017c15f070e00a409b80111f5d00ae125802b05fe057c1c3802f1e2e05bc0298047242e56aa023c0471c42023c09b807180923eba029c053049500be125802f00a7014c131402f8636055c01582ff02be0e1c2d781a11f5e01242f0951900e100ae01780530056098a029ca9302bd00be0af802f1526098a017c2ff072e00bc0af877105fe0e1c1f08403233a21ec3c787990116555c009805302aa02543458e2b1f7201240564053870e014c09b808f029a06e2029c0491e2a533c0b7402b8636055c2d7852b00564ad4a8c91630f1e1e4c0aa844d012a38d496b8052805714ac2d782ff256a1e3c0158f98812f0a9411280fe81030f141e581c880ef497403b912280730524017c3c102bd00ae796929b22c5004e015801301020bfc00a402b8f9a004e01c80f7005e004c2118239007203dc0408229078200ac07081f106f24ec4013825c805f00e407b8081045200ac07083dd03e222dc43b885d005e08e4a9e89ba805f07c401580e1010208a404b81bd06f203b41ee88b710f6022c01781030e7603ac00c825d0306027ca3781e701b9027e0f8802b01c20204114809706f20f7445b887910ae0f0417782ff02ae0c541884097807203dc1fb81f1010200ac070810301da078407540398452025c01c8238812f020401580e105ee07c201cc039007a097407681f10102045c0b580ea807308a401580e1010207c40de82f704720fec1ee8379068a21dc428885d007209741828755296e1b4c04b403990ee2144114802b01c202040f881bd05ee08e41fd83dd0072025ea49920e8103020407680290086004a015c0a5010200ac1148097047203b40f88a93047a02d412e402b815e027c1f480a5009200ac07640af86c2004a04bd58903e202940408229015e08f404b40af845252b407b80a5010207c422a887710a221e41c183df07e6027ca8d823d0ed61b4c07580ed074211440de82e71bf2572a052c0af047202940f840af8052004c05784a301ed02be3b5829f07e6027c2a8918b2a061a04a8d40a581da029411483c5015e)) (q (ReplayFast.packedGroup 6 0x12416b800b000100160f28005026100260248011264e01c413e8135051202041c3807e80030b7c024801101020004993827d050204d41bd80310109000616b801100920b7ca608001052a097c1208185033a1f247ae40018612093437a808100f21d3c1818313033a0ffc7ac8f5d1e9221dc38a871b0e421e6c3c1872503ea3d5c7aa8f531ea200047a7863f0d56198c026872f001223640354079851609ec1408135055617ac03c4085851201fe13e828b004e0aaa03ec1af004e05ea03cc1852a2a11e2038c3f3226644140c5812b01f901ae236868c802f1a2c00b40678126005a030c4fb002d01562cd8016809b123c00b4047a3ba0cfa016c035005900960e0842880430f7425040198a5200843b480250b5e492c295807f007a178400c855b0e961d1c0b0810d0331006600c8025807a011c012800f004225643b493b12766001c02680ff0072101443e880d10ee43f400981e5049603a40ef82ad02ee0a4400b404da766004c02393b1000e00840268101007e0e6443c89130812018411a8124809b1da40008565066a1d6c48388992a964ecc0098025001e4ec44ac80990812005c17384fb1f6a139c2718ed71f66019c337845c808f0094007802112b2011c11993b300260154026827d2a96176436984090392085c27d8099002d015600c804792b2057a019c03f04360b6c144803303e500fe02a803e8083086c16d8251036900969d880470042012406d8083004a0102028c0510025011e8e4802112b2011caa595570da6004c040807900e20dcc035824101de072410483e70d7e057c9bf801926de09f2035d55700264724010806b00fa086c11a82da80fb472400389590102100443c89130026008403e821f024a006403a407d804208d4030801902b101e60d381b502ce063c0c48383046901c64ac8021009201c4119804f014a0e3a038c9592392011c040954b0da60fd40108769000e01ac0388245043e086c0e0808504ae127443b4071804201241c08fae80d701ac0fb4047804225641cb815100e100869d9804704622564294802100f2011c00991c9072207941258131054a00ac0bf814502b101e6294895902be08c4023c52900b1008629480590ed2011c3df87c7075600841d9832d0f161d3c19483a32a964ec403c91c912b2022400b924300e611ca023c52900f2004c8e493b100421adc4ac8769093201cc0b9874d2aa2547c3d2807d008d01e601087c928824ed403c9526804314a401085b300b247243b494f10d6e16cc14b817301131da41a8822d052100869d8802080fb0c0c843868b036a059c0bd8171061e0622010c5290042142c02c402180fa1f244ac80730ed2022404686b702e601f411385290f92004c4ac8095012202ac35c849926b6008424c813502ce093413340958026195c048c4990606421484486fd210d0236044852900fa1f2400989592a9601cc181908a811314a4055807d0f921da43cb80890f8e552c1d983ab2a8e13c421381d481131e5c29480ab0d6e1da40b9864f0c9612640b684d880fb1adc3b49441276a0ecc1d581732a8e535203cc23b028501ce171801105d101a6078800e802b1f3400a40598052003a02bc091002d014e02c84c7002d011e2d98016808305bc0448f14802b1bd49a18014807f07cc1ba821a805f130401f8016804710240e4400f805e04dc01183d503860e4471d8a530e3e01e403e800f23fe048405c80b70675003e0118137005e4ff4146810b0722011c03c800f0bb21dac0e183d51c760ad417993670cb61cec3a480732a9a52dc4888041046d011e15b8022808306042f590fd11562184892953d059900be011802f056e0ad2017c041001e00bc459882b0216008c09b95f7046e01dc069404192b20ad409b81c327661024063402f85a2008c09b810b008e1d543d682b5005e0f141be828d004e523411b80bd288a52dc3e480412902075c50f86f3059900be08585950bb20b4415a83c506fa009c11b94450f92004c15481d705a204dc08582b506fa0f140c18023005e0cf4201404785a204dc0858183008e0a342ec91250bd608dc0ed94c1056a004c1e2837d0552075ca6e82cd2382165419e4047826e4c9c01140418026008c09b86bf2902075a011c04700a6075c02082b5043a042c1c183c100ae08dc54993df061a21dc43c885d122601a4009802304a60512034c10b043a298c034875513760b4202bc1ef00a7075c02082b5043a042c1c182cd00a608d40094053805a010609b805307a256e200bc0570082005c9be80cd06c2005c2f2933902ae451405e8041081202749be81b707a21f5c744933f0142046c046837705de09ca020c2a1002f005c11780410a4217942184041802e2c8411785e50386141c0ad8c8f0082514c8ac93c30ba2103c69b87c50f86341c369857706420c32020c0170f9608ba00bc057002e25f402b801702b602bc0588041155e2d8417086b90d7e141caa98094815f02bc5c880af160e02c437a801707fa0ba465e80ad0f963962058c057002e02c402092a9178102c600b8035016200d400b8a45011a015c9a7815b1a2a2f0464f83c3013d02c62948da4815f0acc00b4095802e3f7443b887912260252031c5070686137c0e5945c802f015c0f180af011a018c3e48013002e0964204817f028a027200bc01703de028200bc0630f92) (q (ReplayFast.packedGroup 6 0x6400d8009002a001c00e8005858a095c00680130d7e00243709605143e21e42ec80bd04020014a468244803b003400986bf00320044217814510ee21e40bb81811096244c52980f9237e0094105401b80120054003801103a60b241378edd289d005600584a3001d0036005800d001d002e00591dd005a002e08c83610012000c0078029001600641868013002a092412283830812074c11a82c5295a067418982eb1e8d00560078029001600641868241002a52b4077849b0da60c840114015848206040a8819d002900260048002802f09f408b8208801b005c22b80010f9248a4a9d800d03fa0ecc1d587870ef2538a00bd559000601ec0a894c1003206741898015872e3d22006c0010a2e00da004c15b0012010c02c400980be0034282800d0812076c0ad800f015a002470f850905d50036204815b03b60054056800f0012003200ac15b0036076c1cb83f3002a005c9709215003a4cac06f8178803b056c00d81db072e0fcc00a801725c2003c00e81e91c12037c8fd401d803a110c0f6401d82b6006c0ed839707e6005400b81dd00a5005600a932b220a01bc2b1401b8bca102417e81db02b651547d78f83014a010402740178f321a9403440158252011477981e8801b515470f400184e20002001c00d23920794001824b003e057c152837d078a009c00b400380060564006801f002a07940158130802b4d7c006c017002a092c007800d01fe007c0af80290072006a006c00d295a0a9200ac0150026003c0148149003e057c0988381038a000c0ac801d00c2537408f80ff028e0f7c423401d801e007c0af8029029204c41c0839910fa203489180e70bfe079200ac00d2b360a92006c00f0052052400f815f0006056400680ff0032098c0cd94dd0495003600f815f001e00a40a4834110ee214400a8131001a007200ac00f01d20054125401d8496066c00bc01904c5005601e81c5066a003c014925d00ee067c0a991730029003600f815f001e0a7c19a8029007211f404b82148007000c152802f053e00340a4800309320a92006c00d0026000c152801726ee03fa00bc00d0026007c0af83df03ca0e0c00b884701a2051a00bc01f02be07941c1834510ee21440068013001e008400f815f07c2000c15283c3003a03a400b920e801b0bfc00f815f0062003c0068177006605141254033803e057c89181e5022a01d2018d1c90496006400f815f04c62a4c0f2400d80060a9401883f3003e057c0f4945901ce03fc00683df10ee214490786d32a3500c600182a5003e057c1e1824b0032098c00d802fa95a03fa001c0190006092c131801f02be0f0c04f81e4804353041254003800653040094003803e057c001837b0261000e35f801f02be0f741e1814f28b60cbc43b88790b861764428884b12261ebc001802101fe08d412b89c710d60abc32382f10daa1b5c18540218de6007c0af83dd28b621dc87e94db04c6520c0f7824a8007007c0af8269029e088c01780ff0042095437986f5003e057c1fc82c700060baa010c14f003e057c01780ff0d7e0f74a2d887d0fe2575c1e1887912261ebc4258877065e17642e185d30b8209dc010886b04ea02f401d82f10c8e00c40d182430e0a13d40be86a925764c840434031abae22e437f83070486314a017c6bf07ba516c43e87f12bae0f0c43c89130f5e212c19785c30b8221dc244823504ae271c112803b10d6191c178820d105a0c1c36a86ae803f0d7c00780010f9a3f0a00bc6d32a96098a00ac149020a051a008c2650017002c00c82f903f6019416d80150582005c00783cb0022007c1198059003a0c84a63803e803f0be41608017001e0f2c8ee8010802f000400b87cd07de1074023401785820be411980a7043600d400980510469005617c8017002a08cc0f2804305b60f84000821b036a57641c09385108e0a2200ac0170dce004c0008014802f4e0c00c81fb05f208cc02c821b033652b40f94011803207ec2f580f10efa1f34119400b80225304a6e800b23920b0400780f10f9a08cc8c3802910f2086c489936f051205ac0f240118022005c16d40118022005e1fd87cb0f863de4245822b0bba00640ad804b0a0e018c99080f50caa55b418c9305005d0046a6091c9001e016410d801301e21afc3e6823300221bcc160918700da0f7c1354011a392003c07887cd0466004c35f81e500b2086c1fd9059093652dc0f98033007e1d543bb8021046a22f41a48255058205dc11182cb0212043c02d82188017448c2ee843109ce122a004c06700ae06d2002c009192231540028adb05162d8c1c383c500164eb49b88c710b1e0f7c1ff887b0116291400c8c8708923282005c009192231540028adb17ba2d8c1c3808f00163194a3c887b011651840ab81bf0516006411580551941002e5b18bdd0516177c3e58009000a2b6c13482eb18aa0a2c72c80a901590026150828a800b09c41454001800200d400940018002012415b829f0dea01ca001c001053e1bd41fe807280030d8c00091c90495000600883630002176400183e12c0a0562001c2d5094603ba000c01906ca00440408365000600048e48303062606740028085060601cc00980490e9e205c7a48f5d01921e6c3cc88c11ea6007c00b80a3013500160b3807d0369000e02480050006044a002c049239200241c880048003) (ReplayFast.packedGroup 2 0xa000c2188000800b141c00040038bba0006005800f000211d400140018016003c000801f1ba2000c002801904be0044006800b001e179406c805d0106174418e801702ba14d2002c009002a001c00c801b003a000c1898005001a0514009401d8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33395 : (runProg 6 (evenMask 217) (s33395,get4 s33395 0) p33395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h62 h63 h64 h76 h80 h84 h102 h103 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s33395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R (R Z7468 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z883,(R Z4258 u84 84),Z883,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5096 u14 14),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2478,Z6574,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z130 65),Z3619,(R Z7626 u64 64),(R u65 Z130 65)⟩,⟨Z1128,Z4567,Z1128,Z1128⟩,⟨Z1828,Z5243,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6863,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3853,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1309,Z4813,Z1309,Z1309⟩,⟨(R (R Z2053 u38 38) u39 39),Z5443,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7120,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z519,(R Z4100 u76 76),Z519,Z519⟩,⟨Z1424,(R Z4956 u76 76),Z1424,Z1424⟩,⟨Z2230,Z5689,Z2230,Z2230⟩,⟨(R u124 Z3084 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3460,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z934,Z4347,Z934,Z934⟩,⟨(R Z1658 u80 80),(R Z5123 u14 14),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z167,Z3690,(R Z7660 u24 24),Z167⟩,⟨Z1160,(R Z4734 u76 76),Z1160,Z1160⟩,⟨Z1851,Z5292,Z1851,Z1851⟩,⟨Z2666,(R (R Z6937 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z366,(R Z3902 u14 14),Z366,Z366⟩,⟨Z1348,Z4849,Z1348,Z1348⟩,⟨(R u102 Z2071 102),Z5509,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2884,(R (R Z7196 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R Z563 u76 76),(R Z4140 u14 14),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1473 29),(R Z4985 u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2257,Z5770,Z2257,Z2257⟩,⟨(R u124 Z3100 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,Z7522,(R u1 Z44 1)⟩,⟨Z992,Z4427,Z992,Z992⟩,⟨(R u102 Z1750 102),(R Z5172 u14 14),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2528 49),(R Z6805 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3756,(R Z7731 u64 64),(R (R Z269 u14 14) u38 38)⟩,⟨Z1190,(R Z4756 u14 14),Z1190,Z1190⟩,⟨Z1867,(R Z5342 u84 84),Z1867,Z1867⟩,⟨(R Z2757 u38 38),Z6984,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z404 u80 80),Z4025,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1374,(R (R Z4906 u14 14) u76 76),Z1374,Z1374⟩,⟨Z2157,Z5544,Z2157,Z2157⟩,⟨(R u62 Z2963 62),Z7257,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4170 u14 14),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5017 u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6182,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3577,(R Z7560 u64 64),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4492,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1797 103),Z5211,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2575,Z6832,Z2575,Z2575⟩⟩,⟨⟨(R u102 Z292 102),Z3800,Z7776,(R u102 Z292 102)⟩,⟨(R Z1248 u84 84),Z4780,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5399 u84 84),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u103 Z2819 103),(R (R Z7075 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z495,(R Z4063 u76 76),Z495,Z495⟩,⟨Z1402,(R Z4927 u76 76),Z1402,Z1402⟩,⟨Z2186,Z5604,Z2186,Z2186⟩,⟨(R u127 (R u124 Z3026 124) 127),(R Z7308 u24 24),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4208,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5068 u14 14),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6322 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3319,(R (R Z7450 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3385,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z11 1)⟩,⟨Z905,(R Z4274 u84 84),Z905,Z905⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5104 u14 14),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z6733 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z147,Z3635,(R Z7638 u24 24),Z147⟩,⟨Z1135,Z4575,Z1135,Z1135⟩,⟨Z1832,Z5252,Z1832,Z1832⟩,⟨Z2628,(R Z6882 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z340,Z3857,Z340,Z340⟩,⟨Z1321,Z4820,Z1321,Z1321⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5457,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2868,(R Z7136 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z538,(R Z4107 u76 76),Z538,Z538⟩,⟨(R Z1437 u60 60),(R Z4962 u76 76),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2238 u111 111),Z5710,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3088 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z7494,(R u65 Z31 65)⟩,⟨Z954,Z4375,Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5132 u14 14),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3715,(R (R Z7672 u24 24) u64 64),(R Z190 u84 84)⟩,⟨(R Z1171 u24 24),(R Z4738 u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1855,Z5299,Z1855,Z1855⟩,⟨Z2681,(R (R Z6944 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z380,(R Z3978 u14 14),Z380,Z380⟩,⟨Z1354,Z4855,Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z5517,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2890,(R (R Z7200 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨Z569,(R Z4146 u14 14),Z569,Z569⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z4992 u76 76),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2267 u60 60),Z5838,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3104 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,Z7527,(R u65 Z64 65)⟩,⟨Z999,Z4447,Z999,Z999⟩,⟨Z1754,(R Z5179 u14 14),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z6815,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3761,(R Z7740 u64 64),(R u102 Z277 102)⟩,⟨Z1198,(R Z4762 u14 14),Z1198,Z1198⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5358 u84 84),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2772 102),(R Z7000 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u1 Z420 1),Z4031,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1382,(R (R Z4910 u14 14) u76 76),Z1382,Z1382⟩,⟨Z2164,Z5566,Z2164,Z2164⟩,⟨(R u124 Z2976 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4175 u14 14),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5042 u76 76),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6266,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7436 u16 16) u80 80),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3585,(R Z7571 u24 24),(R u1 Z102 1)⟩,⟨Z1095,Z4498,Z1095,Z1095⟩,⟨(R u103 Z1809 103),Z5217,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),Z6839,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z308,Z3813,Z7797,Z308⟩,⟨(R Z1252 u84 84),(R Z4789 u84 84),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2022 103),Z5418,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z505,(R Z4071 u76 76),Z505,Z505⟩,⟨Z1408,(R Z4933 u76 76),Z1408,Z1408⟩,⟨Z2198,Z5634,Z2198,Z2198⟩,⟨(R u127 (R u124 Z3031 124) 127),Z7314,(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4213,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5076 u14 14) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,(R (R Z7454 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z926,(R Z4295 u84 84),Z926,Z926⟩,⟨Z1645,(R Z5110 u14 14),Z1645,Z1645⟩,⟨(R u49 Z2496 49),Z6756,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z159,Z3642,(R Z7643 u24 24),Z159⟩,⟨Z1140,Z4659,Z1140,Z1140⟩,⟨Z1836,Z5261,Z1836,Z1836⟩,⟨Z2651,Z6903,Z2651,Z2651⟩⟩,⟨⟨(R u103 Z344 103),Z3873,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1328,Z4827,Z1328,Z1328⟩,⟨(R u103 Z2063 103),Z5467,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2873,(R (R Z7188 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z555,(R Z4124 u14 14),Z555,Z555⟩,⟨(R u124 Z1443 124),(R Z4969 u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2243,Z5732,Z2243,Z2243⟩,⟨(R u124 Z3092 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R Z7505 u24 24),(R u1 Z36 1)⟩,⟨Z962,Z4399,Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5141 u14 14),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3722,Z7694,Z194⟩,⟨Z1179,(R Z4744 u76 76),Z1179,Z1179⟩,⟨Z1859,(R Z5320 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2708 113),Z6949,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z389,(R Z3986 u84 84),Z389,Z389⟩,⟨Z1358,Z4883,Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z5526,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z7205,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z579,(R Z4151 u14 14),Z579,Z579⟩,⟨(R u93 Z1487 93),(R Z5002 u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2274 124),(R (R Z5970 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z7533,(R u65 Z68 65)⟩,⟨Z1009,Z4454,Z1009,Z1009⟩,⟨Z1762,(R Z5197 u84 84),Z1762,Z1762⟩,⟨(R u113 Z2552 113),(R Z6820 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z284,Z3765,Z7748,Z284⟩,⟨Z1231,Z4770,Z1231,Z1231⟩,⟨(R u102 Z1965 102),(R Z5368 u84 84),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2782 u126 126),Z7054,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4051 u14 14) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R Z4916 u14 14) u76 76),Z1388,Z1388⟩,⟨Z2175,Z5577,Z2175,Z2175⟩,⟨Z2992,(R (R Z7300 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z719 u80 80),Z4195,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5058 u14 14),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R Z6302 u16 16) u24 24) u80 80),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125)⟩,⟨(R u127 Z3299 127),(R (R Z7440 u16 16) u80 80),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,Z7582,(R u65 Z116 65)⟩,⟨Z1114,Z4530,Z1114,Z1114⟩,⟨Z1820,Z5228,Z1820,Z1820⟩,⟨(R u49 Z2590 49),(R Z6847 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3823,(R Z7829 u64 64),(R Z323 u39 39)⟩,⟨(R u29 Z1267 29),Z4799,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),Z5425,(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,⟨(R u127 Z2831 127),Z7085,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4079 u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1412,(R (R Z4942 u76 76) u84 84),Z1412,Z1412⟩,⟨Z2211,Z5653,Z2211,Z2211⟩,⟨(R u124 Z3035 124),(R Z7331 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4227,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5083 u14 14) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u16 16),Z6374,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3335,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,(R (R Z7484 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z930 u84 84),Z4327,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1654,(R Z5117 u14 14),Z1654,Z1654⟩,⟨(R u49 Z2505 49),(R Z6778 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z163,Z3649,(R (R Z7651 u24 24) u64 64),Z163⟩,⟨Z1145,Z4679,Z1145,Z1145⟩,⟨Z1846,Z5270,Z1846,Z1846⟩,⟨(R u124 Z2659 124),(R (R Z6933 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z353,Z3877,Z353,Z353⟩,⟨Z1341,Z4838,Z1341,Z1341⟩,⟨(R u102 Z2067 102),Z5490,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2879,(R (R Z7192 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z559 u76 76),(R Z4134 u14 14),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1468 29),(R Z4975 u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2249,Z5739,Z2249,Z2249⟩,⟨(R u124 Z3096 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,Z7515,(R u1 Z40 1)⟩,⟨(R Z985 u84 84),Z4404,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1735 u38 38),(R Z5150 u14 14),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2524 49),(R Z6794 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R Z7711 u64 64),(R u65 Z232 65)⟩,⟨Z1183,(R Z4751 u14 14),Z1183,Z1183⟩,⟨Z1863,(R Z5328 u84 84),Z1863,Z1863⟩,⟨Z2734,Z6957,Z2734,Z2734⟩⟩,⟨⟨Z398,Z4004,Z398,Z398⟩,⟨Z1365,Z4890,Z1365,Z1365⟩,⟨Z2150,Z5535,Z2150,Z2150⟩,⟨(R Z2942 u125 125),Z7240,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4164 u14 14),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5008 u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2285 124),(R Z6122 u24 24),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u127 Z3244 127),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R Z7551 u64 64),Z88⟩,⟨(R u29 Z1057 29),Z4476,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1788 u39 39),(R Z5203 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3794,(R Z7767 u64 64),(R u102 Z288 102)⟩,⟨Z1241,Z4774,Z1241,Z1241⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z5377 u84 84),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7071 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z475,(R (R Z4058 u76 76) u84 84),Z475,Z475⟩,⟨Z1394,(R Z4923 u76 76),Z1394,Z1394⟩,⟨Z2182,Z5594,Z2182,Z2182⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7304 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z724,Z4203,Z724,Z724⟩,⟨(R Z1552 u126 126),(R Z5062 u14 14),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6313 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3309 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R Z7604 u64 64),(R u65 Z126 65)⟩,⟨Z1122,Z4535,Z1122,Z1122⟩,⟨Z1824,Z5235,Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6853,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z329,Z3832,Z329,Z329⟩,⟨(R u93 Z1292 93),Z4803,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z5436,Z2048,Z2048⟩,⟨Z2843,Z7090,Z2843,Z2843⟩⟩,⟨⟨Z513,(R Z4084 u76 76),Z513,Z513⟩,⟨Z1416,(R Z4952 u76 76),Z1416,Z1416⟩,⟨Z2219,Z5666,Z2219,Z2219⟩,⟨(R u124 Z3080 124),(R Z7361 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4235,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5090 u14 14),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6449 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3355,(R (R Z7464 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R (R Z7469 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z894,(R Z4262 u84 84),Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5097 u14 14),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2482 u111 111),Z6578,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z139,Z3620,(R Z7631 u64 64),Z139⟩,⟨Z1132,Z4568,Z1132,Z1132⟩,⟨Z1829,Z5247,Z1829,Z1829⟩,⟨(R u113 Z2615 113),(R Z6868 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨Z1311,Z4814,Z1311,Z1311⟩,⟨(R (R Z2054 u38 38) u39 39),Z5449,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7121,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z522,(R Z4102 u76 76),Z522,Z522⟩,⟨Z1425,(R Z4959 u76 76),Z1425,Z1425⟩,⟨Z2235,Z5693,Z2235,Z2235⟩,⟨(R u124 Z3085 124),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,(R Z7489 u24 24),(R u65 Z28 65)⟩,⟨Z936,Z4351,Z936,Z936⟩,⟨Z1659,(R Z5127 u14 14),Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z174,Z3691,(R Z7667 u24 24),Z174⟩,⟨Z1167,(R (R Z4735 u76 76) u84 84),Z1167,Z1167⟩,⟨Z1852,Z5293,Z1852,Z1852⟩,⟨(R u124 Z2668 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z3974 u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1349,Z4852,Z1349,Z1349⟩,⟨(R u102 Z2072 102),Z5510,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2885,(R (R Z7197 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z564,(R Z4142 u14 14),Z564,Z564⟩,⟨(R u29 Z1474 29),(R Z4986 u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2260,Z5774,Z2260,Z2260⟩,⟨(R u124 Z3101 124),(R (R Z7416 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,Z7524,(R u1 Z45 1)⟩,⟨Z993,Z4428,Z993,Z993⟩,⟨(R u102 Z1751 102),(R Z5173 u14 14),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2529 49),(R Z6806 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3758,Z7733,(R Z270 u38 38)⟩,⟨Z1193,(R Z4757 u14 14),Z1193,Z1193⟩,⟨Z1868,(R Z5347 u84 84),Z1868,Z1868⟩,⟨(R u102 Z2763 102),Z6985,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z405 u80 80),Z4026,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1375,(R (R Z4907 u14 14) u76 76),Z1375,Z1375⟩,⟨Z2158,Z5545,Z2158,Z2158⟩,⟨(R u62 Z2965 62),(R Z7277 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4171 u14 14),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5036 u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2301 45),(R Z6186 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3578,(R Z7563 u64 64),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4494,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1798 103),Z5212,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2576 49),Z6833,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3803,(R Z7781 u64 64),(R u102 Z293 102)⟩,⟨(R Z1249 u84 84),(R Z4785 u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 Z2009 103),(R Z5403 u84 84),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R Z7076 u16 16) u80 80),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨Z502,(R Z4064 u76 76),Z502,Z502⟩,⟨Z1403,(R Z4930 u76 76),Z1403,Z1403⟩,⟨Z2188,Z5612,Z2188,Z2188⟩,⟨(R u124 Z3028 124),Z7309,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4210,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5069 u14 14),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,(R (R Z7451 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R (R Z7474 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z906,(R Z4275 u84 84),Z906,Z906⟩,⟨Z1637,(R Z5105 u14 14),Z1637,Z1637⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z6749 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z148,Z3637,(R Z7639 u24 24),Z148⟩,⟨Z1136,Z4651,Z1136,Z1136⟩,⟨Z1833,Z5253,Z1833,Z1833⟩,⟨Z2647,(R (R Z6886 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z341 103),Z3861,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1322,Z4821,Z1322,Z1322⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5458,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2870,(R (R Z7173 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z550,(R Z4108 u76 76),Z550,Z550⟩,⟨(R Z1438 u60 60),(R Z4966 u76 76),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R Z2240 u111 111),Z5711,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3089 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,Z7495,(R u65 Z32 65)⟩,⟨Z957,Z4376,Z957,Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5133 u14 14),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3716,(R (R Z7681 u24 24) u64 64),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1172 u24 24),(R Z4739 u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1856,Z5303,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z382,(R Z3979 u14 14),Z382,Z382⟩,⟨Z1355,Z4861,Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z5521,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2891,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2891,Z2891⟩⟩,⟨⟨Z573,(R Z4147 u14 14),Z573,Z573⟩,⟨(R u93 Z1484 93),(R Z4995 u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2269,Z5839,Z2269,Z2269⟩,⟨(R u62 Z3175 62),(R (R Z7421 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,Z7528,(R u65 Z65 65)⟩,⟨Z1003,Z4448,Z1003,Z1003⟩,⟨(R u102 Z1755 102),(R Z5183 u14 14),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2549 113),(R Z6817 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z281,Z3762,Z7741,Z281⟩,⟨Z1200,(R Z4763 u14 14),Z1200,Z1200⟩,⟨(R u102 Z1961 102),(R Z5359 u84 84),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2773,(R Z7021 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z421 1),Z4034,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1383,(R (R Z4911 u14 14) u76 76),Z1383,Z1383⟩,⟨Z2166,Z5567,Z2166,Z2166⟩,⟨(R u124 Z2986 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z714,(R Z4176 u14 14),Z714,Z714⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5043 u76 76),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2314 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7437 u16 16) u80 80),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R Z7572 u24 24),(R u1 Z103 1)⟩,⟨Z1101,Z4513,Z1101,Z1101⟩,⟨Z1815,Z5222,Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6840,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z314,Z3816,(R Z7802 u64 64),Z314⟩,⟨(R Z1253 u84 84),(R Z4793 u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),Z5419,(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,⟨(R u127 Z2828 127),Z7082,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4072 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,(R (R Z4939 u76 76) u84 84),Z1409,Z1409⟩,⟨Z2199,Z5638,Z2199,Z2199⟩,⟨(R u127 (R u124 Z3032 124) 127),Z7316,(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4215,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1581 93),(R (R Z5078 u14 14) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3327,(R (R Z7455 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R (R Z7480 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z927,(R Z4298 u84 84),Z927,Z927⟩,⟨Z1647,(R Z5111 u14 14),Z1647,Z1647⟩,⟨(R u49 Z2497 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z160,Z3644,(R Z7644 u24 24),Z160⟩,⟨Z1142,Z4674,Z1142,Z1142⟩,⟨Z1837,Z5262,Z1837,Z1837⟩,⟨(R Z2652 u60 60),(R (R Z6917 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3874,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1329,Z4832,Z1329,Z1329⟩,⟨(R u103 Z2064 103),Z5468,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2874,(R (R Z7189 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z556,(R (R Z4126 u14 14) u84 84),Z556,Z556⟩,⟨(R u124 Z1446 124),(R Z4972 u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2244,Z5733,Z2244,Z2244⟩,⟨(R u124 Z3093 124),(R (R Z7407 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R Z7506 u24 24),(R u1 Z37 1)⟩,⟨Z979,Z4400,Z979,Z979⟩,⟨Z1712,(R Z5142 u14 14),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3724,(R Z7696 u64 64),(R u1 Z195 1)⟩,⟨Z1180,(R Z4745 u76 76),Z1180,Z1180⟩,⟨Z1860,(R Z5321 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2714 113),Z6950,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z391,Z3991,Z391,Z391⟩,⟨Z1359,Z4884,Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z5527,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7208,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z580,(R Z4152 u14 14),Z580,Z580⟩,⟨(R u93 Z1489 93),(R Z5005 u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2276 124),(R (R Z6042 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,Z7536,(R u65 Z69 65)⟩,⟨(R Z1014 u24 24),Z4470,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1765,(R Z5198 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R Z6821 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z3767,(R Z7753 u64 64),Z285⟩,⟨Z1235,Z4771,Z1235,Z1235⟩,⟨(R u102 Z1966 102),(R Z5369 u84 84),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2787,(R (R Z7068 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4052 u14 14) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z4917 u14 14) u76 76),Z1389,Z1389⟩,⟨Z2176,Z5587,Z2176,Z2176⟩,⟨(R Z2997 u126 126),(R (R Z7301 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z720 u80 80),Z4198,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5059 u14 14),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,(R (R Z6306 u16 16) u80 80),Z2329,Z2329⟩,⟨(R u127 Z3300 127),(R (R Z7441 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R Z7587 u64 64),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z4531,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1821,Z5229,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6848,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3827,(R Z7831 u64 64),(R Z325 u39 39)⟩,⟨(R u93 Z1281 93),Z4800,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),Z5426,(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7086,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z510,(R Z4080 u76 76),Z510,Z510⟩,⟨Z1413,(R (R Z4946 u76 76) u84 84),Z1413,Z1413⟩,⟨Z2212,Z5657,Z2212,Z2212⟩,⟨(R u127 Z3037 127),(R (R Z7342 u24 24) u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4231,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5084 u14 14) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6410,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3339,(R (R Z7461 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R Z931 u84 84),Z4342,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1655 u80 80),(R Z5120 u14 14),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z164,Z3651,(R Z7653 u24 24),Z164⟩,⟨Z1146,Z4680,Z1146,Z1146⟩,⟨Z1847,Z5271,Z1847,Z1847⟩,⟨Z2660,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨Z1344,Z4843,Z1344,Z1344⟩,⟨(R u102 Z2068 102),Z5494,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2881,(R (R Z7193 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z560 u76 76),(R Z4135 u14 14),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1469 29),(R Z4979 u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2251,Z5743,Z2251,Z2251⟩,⟨(R u124 Z3097 124),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,Z7516,(R u1 Z41 1)⟩,⟨(R Z986 u84 84),Z4407,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1736,(R Z5151 u14 14),Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z6795,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3735,(R Z7717 u64 64),(R Z244 u101 101)⟩,⟨Z1184,(R Z4753 u14 14),Z1184,Z1184⟩,⟨Z1864,(R Z5329 u84 84),Z1864,Z1864⟩,⟨(R u62 Z2736 62),(R Z6958 u64 64),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z400 u80 80),Z4007,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1368,Z4894,Z1368,Z1368⟩,⟨Z2151,Z5536,Z2151,Z2151⟩,⟨Z2946,(R Z7247 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),(R Z4166 u14 14),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5014 u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2290 u76 76),(R (R Z6173 u16 16) u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u127 Z3246 127),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,Z7553,(R u1 Z89 1)⟩,⟨Z1065,Z4486,Z1065,Z1065⟩,⟨Z1789,Z5208,Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6829,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3795,Z7769,(R u102 Z289 102)⟩,⟨Z1242,Z4777,Z1242,Z1242⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5378 u84 84),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u127 Z2815 127),(R (R Z7072 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z483,(R (R Z4059 u76 76) u84 84),Z483,Z483⟩,⟨Z1395,(R Z4924 u76 76),Z1395,Z1395⟩,⟨Z2183,Z5598,Z2183,Z2183⟩,⟨(R (R Z3022 u60 60) u63 63),(R (R Z7305 u16 16) u80 80),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨Z741,Z4204,Z741,Z741⟩,⟨Z1553,(R Z5063 u14 14),Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3310,(R (R Z7445 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R Z7611 u64 64),(R u65 Z127 65)⟩,⟨Z1124,Z4536,Z1124,Z1124⟩,⟨Z1825,Z5236,Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R Z6855 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3843,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1293 93),Z4806,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2049,Z5437,Z2049,Z2049⟩,⟨Z2846,Z7093,Z2846,Z2846⟩⟩,⟨⟨Z515,(R Z4095 u76 76),Z515,Z515⟩,⟨Z1418,(R Z4953 u76 76),Z1418,Z1418⟩,⟨Z2223,Z5667,Z2223,Z2223⟩,⟨(R u124 Z3081 124),(R Z7376 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4236,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5091 u14 14),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2472,(R Z6458 u24 24),Z2472,Z2472⟩,⟨Z3357,(R (R Z7465 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R (R Z7470 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z895,(R Z4266 u84 84),Z895,Z895⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5102 u14 14),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6630,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z141,Z3632,(R Z7635 u24 24),Z141⟩,⟨Z1133,Z4571,Z1133,Z1133⟩,⟨Z1830,Z5248,Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R Z6873 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3855,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1315,Z4815,Z1315,Z1315⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5450,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7127 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z531,(R Z4103 u76 76),Z531,Z531⟩,⟨Z1427,(R Z4960 u76 76),Z1427,Z1427⟩,⟨(R Z2236 u111 111),Z5694,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3086 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,Z7490,(R u65 Z29 65)⟩,⟨Z941,Z4372,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5128 u14 14),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3708,(R Z7670 u24 24),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1169 u24 24),(R Z4736 u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1853,Z5294,Z1853,Z1853⟩,⟨(R u124 Z2671 124),(R (R Z6939 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z3975 u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1350,Z4853,Z1350,Z1350⟩,⟨Z2075,Z5515,Z2075,Z2075⟩,⟨Z2886,(R (R Z7198 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z567,(R Z4143 u14 14),Z567,Z567⟩,⟨(R u29 Z1475 29),(R Z4987 u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2263 u60 60),Z5775,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3102 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,Z7525,(R u65 Z62 65)⟩,⟨Z997,Z4430,Z997,Z997⟩,⟨Z1752,(R Z5174 u14 14),Z1752,Z1752⟩,⟨(R u49 Z2530 49),Z6807,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z275,Z3759,Z7734,Z275⟩,⟨Z1195,(R Z4758 u14 14),Z1195,Z1195⟩,⟨Z1869,(R Z5348 u84 84),Z1869,Z1869⟩,⟨Z2764,(R Z6991 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z406,Z4027,Z406,Z406⟩,⟨Z1380,(R (R Z4908 u14 14) u76 76),Z1380,Z1380⟩,⟨Z2159,Z5546,Z2159,Z2159⟩,⟨(R Z2970 u60 60),(R (R Z7293 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4172 u14 14),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5037 u76 76),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2302 45),Z6210,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7434 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R Z7565 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4495,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,Z5215,Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z6836,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z294,Z3806,(R Z7790 u64 64),Z294⟩,⟨(R Z1250 u84 84),(R Z4787 u84 84),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 Z2010 103),(R Z5404 u84 84),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u127 Z2822 127),(R (R Z7078 u16 16) u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z503,(R Z4068 u76 76),Z503,Z503⟩,⟨Z1406,(R Z4931 u76 76),Z1406,Z1406⟩,⟨Z2189,Z5613,Z2189,Z2189⟩,⟨(R u124 Z3029 124),Z7310,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4211,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5074 u14 14) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6341 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3321,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3395,(R (R Z7475 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z907,(R Z4286 u84 84),Z907,Z907⟩,⟨Z1641,(R Z5108 u14 14),Z1641,Z1641⟩,⟨(R u49 Z2490 49),Z6754,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z155,Z3639,(R Z7641 u24 24),Z155⟩,⟨Z1137,Z4652,Z1137,Z1137⟩,⟨Z1834,Z5254,Z1834,Z1834⟩,⟨(R Z2649 u60 60),Z6887,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3866,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1323,Z4822,Z1323,Z1323⟩,⟨(R u103 Z2061 103),Z5459,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2871,Z7174,Z2871,Z2871⟩⟩,⟨⟨Z551,(R Z4122 u14 14),Z551,Z551⟩,⟨(R Z1439 u60 60),(R Z4967 u76 76),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2241 u111 111),Z5712,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3090 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R Z7500 u64 64),(R u65 Z34 65)⟩,⟨Z959,Z4380,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5134 u14 14),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3718,(R (R Z7686 u24 24) u64 64),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1173 u24 24),(R Z4740 u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1857,(R Z5314 u84 84),Z1857,Z1857⟩,⟨(R u49 Z2688 49),Z6946,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z385,(R Z3980 u14 14),Z385,Z385⟩,⟨Z1356,Z4862,Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z5522,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,Z7202,Z2893,Z2893⟩⟩,⟨⟨Z574,(R Z4148 u14 14),Z574,Z574⟩,⟨(R u93 Z1485 93),(R Z4997 u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2270,Z5843,Z2270,Z2270⟩,⟨(R u62 Z3176 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3530,Z7529,(R u65 Z66 65)⟩,⟨Z1004,Z4451,Z1004,Z1004⟩,⟨(R u102 Z1756 102),(R Z5195 u84 84),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2550 113),(R Z6818 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3763,Z7742,(R u102 Z282 102)⟩,⟨Z1229,(R Z4764 u14 14),Z1229,Z1229⟩,⟨(R u102 Z1962 102),(R Z5363 u84 84),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2776 102),(R (R Z7038 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u65 Z434 65),Z4035,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1384,(R (R Z4914 u14 14) u76 76),Z1384,Z1384⟩,⟨Z2171,Z5572,Z2171,Z2171⟩,⟨(R u124 Z2987 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z715,(R Z4190 u84 84),Z715,Z715⟩,⟨(R u93 Z1527 93),(R Z5047 u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7438 u16 16) u80 80),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R (R Z7577 u24 24) u64 64),(R u1 Z104 1)⟩,⟨Z1102,Z4515,Z1102,Z1102⟩,⟨Z1818,Z5223,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6841,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z317,Z3820,(R Z7816 u64 64),Z317⟩,⟨Z1254,(R Z4794 u84 84),Z1254,Z1254⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),Z5420,(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,⟨(R u103 Z2829 103),(R Z7083 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4075 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1410,(R (R Z4940 u76 76) u84 84),Z1410,Z1410⟩,⟨Z2209,Z5639,Z2209,Z2209⟩,⟨(R u124 Z3033 124),Z7318,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4216,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1582 93),(R (R Z5081 u14 14) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z6362,Z2435,Z2435⟩,⟨Z3328,(R (R Z7456 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R (R Z7481 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z928,Z4315,Z928,Z928⟩,⟨Z1650,(R Z5115 u14 14),Z1650,Z1650⟩,⟨(R u49 Z2499 49),Z6771,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z161,Z3645,(R Z7645 u24 24),Z161⟩,⟨Z1143,Z4675,Z1143,Z1143⟩,⟨Z1838,Z5263,Z1838,Z1838⟩,⟨(R Z2653 u60 60),Z6918,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3875,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1330,Z4833,Z1330,Z1330⟩,⟨(R u103 Z2065 103),Z5469,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2875,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z557,(R Z4130 u14 14),Z557,Z557⟩,⟨(R u124 Z1452 124),(R Z4973 u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2246,Z5734,Z2246,Z2246⟩,⟨(R u124 Z3094 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R (R Z7511 u24 24) u64 64),(R u1 Z38 1)⟩,⟨(R Z983 u84 84),Z4402,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1733 u38 38),(R Z5143 u14 14),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2522,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3726,Z7702,(R u65 Z221 65)⟩,⟨Z1181,(R Z4746 u76 76),Z1181,Z1181⟩,⟨Z1861,(R Z5322 u84 84),Z1861,Z1861⟩,⟨(R u113 Z2720 113),Z6952,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z392,Z3998,Z392,Z392⟩,⟨Z1360,Z4885,Z1360,Z1360⟩,⟨Z2133,Z5528,Z2133,Z2133⟩,⟨(R u113 Z2934 113),Z7209,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z581,(R Z4162 u14 14),Z581,Z581⟩,⟨(R u93 Z1490 93),(R Z5006 u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2280 124),(R Z6054 u24 24),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R Z7538 u64 64),(R u65 Z70 65)⟩,⟨Z1042,Z4471,Z1042,Z1042⟩,⟨(R Z1786 u39 39),(R Z5201 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2554 113),(R Z6822 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3771,(R Z7762 u64 64),(R u102 Z286 102)⟩,⟨Z1236,Z4772,Z1236,Z1236⟩,⟨(R u102 Z1968 102),(R Z5375 u84 84),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2791,(R (R Z7069 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z455,(R Z4055 u76 76),Z455,Z455⟩,⟨Z1391,(R (R Z4921 u76 76) u84 84),Z1391,Z1391⟩,⟨Z2177,Z5588,Z2177,Z2177⟩,⟨Z2999,(R (R Z7302 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z721 u80 80),Z4199,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5060 u14 14),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3307 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R Z7596 u64 64),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),Z4532,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1822,Z5230,Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6849,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3829,(R Z7847 u64 64),(R Z326 u39 39)⟩,⟨(R u93 Z1286 93),Z4801,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,Z5432,Z2030,Z2030⟩,⟨Z2840,Z7088,Z2840,Z2840⟩⟩,⟨⟨(R Z511 u76 76),(R Z4082 u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1414,(R (R Z4947 u76 76) u84 84),Z1414,Z1414⟩,⟨Z2217,Z5658,Z2217,Z2217⟩,⟨(R u127 Z3044 127),Z7345,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4232,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5088 u14 14),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6414,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3351,(R (R Z7462 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R (R Z7486 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),Z4343,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1656 u80 80),(R Z5121 u14 14),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2507 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z165,Z3661,(R Z7654 u24 24),Z165⟩,⟨Z1147,Z4695,Z1147,Z1147⟩,⟨Z1848,Z5272,Z1848,Z1848⟩,⟨(R u124 Z2662 124),(R (R Z6935 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z357,Z3879,Z357,Z357⟩,⟨Z1345,Z4844,Z1345,Z1345⟩,⟨(R u102 Z2069 102),Z5495,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2882,(R (R Z7194 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R Z561 u76 76),(R Z4136 u14 14),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1470 29),(R Z4980 u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2253,Z5768,Z2253,Z2253⟩,⟨(R u124 Z3098 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,Z7520,(R u1 Z42 1)⟩,⟨Z988,Z4422,Z988,Z988⟩,⟨(R Z1737 u38 38),(R Z5152 u14 14),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2526 49),Z6800,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3739,(R Z7726 u64 64),Z247⟩,⟨Z1186,(R Z4754 u14 14),Z1186,Z1186⟩,⟨Z1865,(R Z5330 u84 84),Z1865,Z1865⟩,⟨(R u62 Z2745 62),(R Z6975 u24 24),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z401 u80 80),Z4010,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1369,(R (R Z4904 u14 14) u76 76),Z1369,Z1369⟩,⟨Z2152,Z5537,Z2152,Z2152⟩,⟨(R u62 Z2952 62),Z7248,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4167 u14 14),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5015 u76 76),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2297 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 Z3255 127),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,Z7555,(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4487,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),Z5209,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),Z6830,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3797,Z7770,Z290⟩,⟨Z1243,Z4778,Z1243,Z1243⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z5397 u84 84),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u103 Z2816 103),(R (R Z7073 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z491,(R (R Z4060 u76 76) u84 84),Z491,Z491⟩,⟨Z1396,(R Z4925 u76 76),Z1396,Z1396⟩,⟨Z2184,Z5602,Z2184,Z2184⟩,⟨(R Z3023 u60 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z742,Z4206,Z742,Z742⟩,⟨(R u29 Z1554 29),(R Z5066 u14 14),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6318 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3317,(R (R Z7446 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R Z7617 u64 64),(R u65 Z128 65)⟩,⟨Z1125,Z4539,Z1125,Z1125⟩,⟨Z1826,Z5241,Z1826,Z1826⟩,⟨(R u113 Z2612 113),Z6856,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,Z3847,Z331,Z331⟩,⟨Z1304,Z4807,Z1304,Z1304⟩,⟨Z2050,Z5438,Z2050,Z2050⟩,⟨Z2852,(R Z7094 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z516,(R Z4096 u76 76),Z516,Z516⟩,⟨Z1419,(R Z4954 u76 76),Z1419,Z1419⟩,⟨Z2224,Z5668,Z2224,Z2224⟩,⟨(R u124 Z3082 124),(R Z7382 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4239,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R Z5092 u14 14),Z1606,Z1606⟩,⟨Z2473,(R Z6466 u24 24),Z2473,Z2473⟩,⟨Z3359,(R (R Z7466 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3384,(R (R Z7472 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z901,(R Z4270 u84 84),Z901,Z901⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5103 u14 14),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z6716 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z146,Z3633,(R Z7637 u24 24),Z146⟩,⟨Z1134,Z4574,Z1134,Z1134⟩,⟨Z1831,Z5251,Z1831,Z1831⟩,⟨(R u113 Z2617 113),(R Z6877 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3856,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1316,Z4816,Z1316,Z1316⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5454,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2867,Z7128,Z2867,Z2867⟩⟩,⟨⟨Z536,(R Z4106 u76 76),Z536,Z536⟩,⟨Z1430,(R Z4961 u76 76),Z1430,Z1430⟩,⟨(R Z2237 u111 111),Z5698,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3087 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,Z7491,(R u65 Z30 65)⟩,⟨Z945,Z4374,Z945,Z945⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5131 u14 14),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3710,(R Z7671 u24 24),(R Z189 u76 76)⟩,⟨(R Z1170 u24 24),(R Z4737 u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1854,Z5298,Z1854,Z1854⟩,⟨(R Z2677 u84 84),(R (R Z6940 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z3976 u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1353,Z4854,Z1353,Z1353⟩,⟨Z2083,Z5516,Z2083,Z2083⟩,⟨Z2887,(R (R Z7199 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z568,(R Z4144 u14 14),Z568,Z568⟩,⟨(R u29 Z1477 29),(R Z4991 u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2266 u60 60),Z5779,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3103 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z7526,(R u65 Z63 65)⟩,⟨Z998,Z4442,Z998,Z998⟩,⟨Z1753,(R Z5178 u14 14),Z1753,Z1753⟩,⟨(R u49 Z2531 49),Z6812,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3760,Z7735,Z276⟩,⟨Z1196,(R Z4761 u14 14),Z1196,Z1196⟩,⟨Z1870,(R Z5353 u84 84),Z1870,Z1870⟩,⟨(R u102 Z2770 102),Z6992,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u1 Z408 1),Z4028,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,(R (R Z4909 u14 14) u76 76),Z1381,Z1381⟩,⟨Z2161,Z5547,Z2161,Z2161⟩,⟨(R u124 Z2975 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4174 u14 14),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5038 u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2305 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7435 u16 16) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3582,(R Z7567 u24 24),(R u1 Z101 1)⟩,⟨Z1091,Z4496,Z1091,Z1091⟩,⟨(R u103 Z1808 103),Z5216,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),(R Z6838 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3811,(R Z7795 u64 64),Z300⟩,⟨Z1251,(R Z4788 u84 84),Z1251,Z1251⟩,⟨(R u103 Z2013 103),(R Z5408 u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2823 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z504,(R Z4070 u76 76),Z504,Z504⟩,⟨Z1407,(R Z4932 u76 76),Z1407,Z1407⟩,⟨Z2197,Z5633,Z2197,Z2197⟩,⟨(R u127 (R u124 Z3030 124) 127),Z7311,(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨Z767,Z4212,Z767,Z767⟩,⟨(R u29 Z1567 29),(R (R Z5075 u14 14) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3324,(R (R Z7453 u16 16) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R (R Z7477 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z908,(R Z4294 u84 84),Z908,Z908⟩,⟨Z1643,(R Z5109 u14 14),Z1643,Z1643⟩,⟨(R u49 Z2494 49),Z6755,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z158,Z3641,(R (R Z7642 u24 24) u64 64),Z158⟩,⟨Z1139,Z4655,Z1139,Z1139⟩,⟨Z1835,Z5258,Z1835,Z1835⟩,⟨(R Z2650 u60 60),(R (R Z6902 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨Z1327,Z4826,Z1327,Z1327⟩,⟨(R u103 Z2062 103),Z5466,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2872,Z7180,Z2872,Z2872⟩⟩,⟨⟨Z554,(R Z4123 u14 14),Z554,Z554⟩,⟨Z1440,(R Z4968 u76 76),Z1440,Z1440⟩,⟨Z2242,Z5713,Z2242,Z2242⟩,⟨(R u124 Z3091 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R Z7501 u24 24),Z35⟩,⟨Z960,Z4398,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5138 u14 14),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3719,Z7688,(R (R Z193 u76 76) u84 84)⟩,⟨Z1175,(R Z4741 u76 76),Z1175,Z1175⟩,⟨Z1858,(R Z5317 u84 84),Z1858,Z1858⟩,⟨(R Z2705 u61 61),Z6948,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z386,Z3983,Z386,Z386⟩,⟨Z1357,Z4863,Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z5525,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z7204,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z575,(R Z4150 u14 14),Z575,Z575⟩,⟨(R u93 Z1486 93),(R Z4998 u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2271 124),Z5853,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7423 u16 16) u24 24) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R Z7530 u64 64),(R u65 Z67 65)⟩,⟨Z1005,Z4452,Z1005,Z1005⟩,⟨(R u102 Z1757 102),(R Z5196 u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2551 113),(R Z6819 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3764,(R Z7747 u64 64),(R u102 Z283 102)⟩,⟨Z1230,Z4769,Z1230,Z1230⟩,⟨(R u102 Z1963 102),(R Z5367 u84 84),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2779 102),(R (R Z7053 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4050 u14 14) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,(R (R Z4915 u14 14) u76 76),Z1385,Z1385⟩,⟨Z2173,Z5573,Z2173,Z2173⟩,⟨(R u124 Z2988 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4191 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5057 u14 14) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 Z3298 127),(R (R Z7439 u16 16) u80 80),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,Z7578,(R u65 Z115 65)⟩,⟨Z1113,Z4527,Z1113,Z1113⟩,⟨Z1819,Z5224,Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z6842,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3821,(R Z7826 u64 64),(R Z322 u39 39)⟩,⟨(R u29 Z1255 29),(R Z4795 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5424,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7084,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4076 u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1411,(R (R Z4941 u76 76) u84 84),Z1411,Z1411⟩,⟨Z2210,Z5643,Z2210,Z2210⟩,⟨(R u124 Z3034 124),(R Z7319 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4226,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5082 u14 14) u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2456 u64 64),Z6366,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3333,(R (R Z7459 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z929,Z4318,Z929,Z929⟩,⟨(R Z1653 u80 80),(R Z5116 u14 14),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2502 49),Z6776,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z162,Z3647,(R Z7646 u24 24),Z162⟩,⟨Z1144,Z4676,Z1144,Z1144⟩,⟨Z1845,Z5264,Z1845,Z1845⟩,⟨(R Z2654 u60 60),(R (R Z6932 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z347,Z3876,Z347,Z347⟩,⟨Z1335,Z4834,Z1335,Z1335⟩,⟨(R u103 Z2066 103),Z5489,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2878,(R (R Z7191 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z558,(R Z4132 u14 14),Z558,Z558⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4974 u76 76),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2247,Z5738,Z2247,Z2247⟩,⟨(R u124 Z3095 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z7512,(R u1 Z39 1)⟩,⟨(R Z984 u84 84),Z4403,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1734 u38 38),(R Z5144 u14 14),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2523 49),Z6793,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R Z7704 u64 64),(R u65 Z226 65)⟩,⟨Z1182,(R Z4747 u76 76),Z1182,Z1182⟩,⟨Z1862,(R Z5323 u84 84),Z1862,Z1862⟩,⟨(R (R Z2731 u101 101) u125 125),Z6953,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z395,Z4003,Z395,Z395⟩,⟨Z1362,Z4889,Z1362,Z1362⟩,⟨Z2136,Z5532,Z2136,Z2136⟩,⟨(R u113 Z2939 113),Z7213,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z585,(R Z4163 u14 14),Z585,Z585⟩,⟨(R u93 Z1491 93),(R Z5007 u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2282 124),(R (R Z6110 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u127 Z3242 127),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,Z7546,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4472,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1787 u39 39),(R Z5202 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6823 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,Z3793,(R Z7765 u64 64),Z287⟩,⟨Z1237,Z4773,Z1237,Z1237⟩,⟨(R u102 Z1969 102),(R Z5376 u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2794,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z459,(R Z4056 u76 76),Z459,Z459⟩,⟨Z1392,(R Z4922 u76 76),Z1392,Z1392⟩,⟨Z2180,Z5593,Z2180,Z2180⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z7303 u16 16) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z722,Z4200,Z722,Z722⟩,⟨(R u93 Z1534 93),(R Z5061 u14 14),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6310 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3308 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,Z7602,(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),Z4534,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1823,Z5231,Z1823,Z1823⟩,⟨(R u113 Z2603 113),Z6850,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z3830,Z328,Z328⟩,⟨(R u93 Z1287 93),Z4802,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,Z5433,Z2047,Z2047⟩,⟨Z2841,Z7089,Z2841,Z2841⟩⟩,⟨⟨Z512,(R Z4083 u76 76),Z512,Z512⟩,⟨Z1415,(R (R Z4948 u76 76) u84 84),Z1415,Z1415⟩,⟨Z2218,Z5659,Z2218,Z2218⟩,⟨(R u124 Z3079 124),(R Z7352 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4234,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5089 u14 14),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6422,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3352,(R (R Z7463 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),Z4346,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1657 u80 80),(R Z5122 u14 14),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2508 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z166,Z3689,(R (R Z7659 u24 24) u64 64),Z166⟩,⟨Z1148,(R (R Z4733 u14 14) u76 76),Z1148,Z1148⟩,⟨Z1850,Z5273,Z1850,Z1850⟩,⟨(R u124 Z2665 124),(R (R Z6936 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z360,Z3881,Z360,Z360⟩,⟨Z1347,Z4845,Z1347,Z1347⟩,⟨(R u102 Z2070 102),Z5499,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2883,(R (R Z7195 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z562 u76 76),(R Z4138 u14 14),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1471 29),(R Z4984 u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2255,Z5769,Z2255,Z2255⟩,⟨(R u124 Z3099 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R Z7521 u64 64),(R u1 Z43 1)⟩,⟨Z991,Z4426,Z991,Z991⟩,⟨(R u102 Z1749 102),(R Z5153 u14 14),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2527 49),Z6803,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z259,Z3741,(R Z7729 u64 64),Z259⟩,⟨Z1187,(R Z4755 u14 14),Z1187,Z1187⟩,⟨Z1866,(R Z5335 u84 84),Z1866,Z1866⟩,⟨(R u62 Z2749 62),(R (R Z6981 u24 24) u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z403 u80 80),Z4022,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1370,(R (R (R Z4905 u14 14) u76 76) u84 84),Z1370,Z1370⟩,⟨Z2156,Z5538,Z2156,Z2156⟩,⟨(R u62 Z2953 62),Z7249,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4169 u14 14),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1500,(R Z5016 u76 76),Z1500,Z1500⟩,⟨(R u45 Z2298 45),Z6178,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R Z7556 u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4491,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z5210,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2574,Z6831,Z2574,Z2574⟩⟩,⟨⟨(R u102 Z291 102),Z3799,(R Z7775 u64 64),(R u102 Z291 102)⟩,⟨Z1247,Z4779,Z1247,Z1247⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z5398 u84 84),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u127 Z2818 127),(R (R Z7074 u16 16) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z492,(R Z4062 u76 76),Z492,Z492⟩,⟨Z1400,(R Z4926 u76 76),Z1400,Z1400⟩,⟨Z2185,Z5603,Z2185,Z2185⟩,⟨(R (R Z3024 u60 60) u63 63),Z7307,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨(R Z745 u16 16),Z4207,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5067 u14 14),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,(R (R Z7447 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R Z7622 u64 64),(R u65 Z129 65)⟩,⟨Z1127,Z4562,Z1127,Z1127⟩,⟨Z1827,Z5242,Z1827,Z1827⟩,⟨(R u113 Z2613 113),Z6857,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z332,Z3852,Z332,Z332⟩,⟨Z1307,Z4808,Z1307,Z1307⟩,⟨(R (R Z2052 u38 38) u39 39),Z5439,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7111 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z518,(R Z4099 u76 76),Z518,Z518⟩,⟨Z1421,(R Z4955 u76 76),Z1421,Z1421⟩,⟨Z2225,Z5688,Z2225,Z2225⟩,⟨(R u124 Z3083 124),(R Z7391 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4254 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5095 u14 14),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2475,Z6546,Z2475,Z2475⟩,⟨Z3373,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33395 ok33395)
