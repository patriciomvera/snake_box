import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s30795 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 15637880999) (lf 105563585773596) (lf 15637880999) (lf 15637880999)) (node (lf 128106595147973) (lf 114359612375060) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 972891882009591878) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 116561319460899) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474180087824) (lf 100067101294636) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 131956429430988) (lf 1062968269717995608) (lf 131956429430988) (lf 131956429430988)) (lf 132507057873069)) (node (node (lf 3557007381) (lf 12214362166) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 9298059832039456702516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 7969660049559096819724) (lf 118211661586583) (lf 118211661586583)) (lf 13724936101522781798452)) (node (node (lf 10537312397) (lf 1008900880973791248) (lf 10537312397) (lf 10537312397)) (node (lf 1564831) (lf 117661971955796) (lf 1564831) (lf 1564831)) (node (lf 14832738461) (lf 936849887629606934) (lf 14832738461) (lf 14832738461)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 3020251149) (lf 9298239962830412316700) (lf 3020251149) (lf 3020251149)) (node (lf 99740291179273090748661770) (lf 747687708499165220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986864231) (lf 1071984268622545000) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049483) (lf 878297595318222876) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638464533) (lf 1080958476085739564) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158341) (lf 828740400519954440) (lf 64327135158341) (lf 64327135158341)) (lf 1957999)) (node (node (lf 7822230220957683957892) (lf 1135019269370642508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 12214452278) (lf 516147) (lf 516147)) (node (lf 6510288981) (lf 6789068429939049660430) (lf 6510288981) (lf 6510288981)) (lf 1684411689229664342)) (node (node (lf 8191210140077751713934) (lf 954862082686615568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 85221680726024) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 936839992964333604) (lf 1843297) (lf 1843297)) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 98966650126366) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 972868789379727398) (lf 130305886871749) (lf 130305886871749)) (lf 1908841)) (node (node (lf 25840603750411) (lf 783720904101576748) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915996881045) (lf 7822239238048180518958) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 891803990382395400) (lf 134704738771141) (lf 134704738771141)) (lf 16040911023)) (node (node (lf 819742003734659206) (lf 16107044931) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575917) (lf 1008911876090347584) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 1062963870799069198) (lf 778315) (lf 778315)) (lf 14020088513050138345532)) (node (node (lf 1400995) (lf 13690830864) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 698139315498287116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 9076861025044543668262) (lf 843877) (lf 843877)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 138549069316126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854107422429315212) (lf 1062957274601717828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040960235)) (node (node (lf 1140957193) (lf 1135014320024813612) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 116559910174766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 1098987168514752520) (lf 65426915254295) (lf 65426915254295)) (lf 16175177937)) (node (node (lf 1261038683465875464) (lf 774706000279355408) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16980091037) (lf 8265096220299510841420) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 7969822183543728963604) (lf 8389402717) (lf 8389402717)) (lf 1843393)) (node (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 747682759824424974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 9002983986652628320312) (lf 1990891) (lf 1990891)) (lf 3391803)))) (node (node (node (node (lf 90119) (lf 3342663) (lf 90119) (lf 90119)) (node (lf 15570616484) (lf 918820091125661724) (lf 15570616484) (lf 15570616484)) (node (lf 119311039013061) (lf 1071941933398343700) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241445) (lf 1098992671576195142) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 107213926793232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 8855301941074556616748) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1099005862830047336) (lf 5839167571) (lf 5839167571)) (lf 132507057823917)) (node (node (lf 46732801187861) (lf 1008913531800387648) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 12080234548) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 7969669056758351577100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 134706483601589)) (node (node (lf 14832345229) (lf 819750793317302288) (lf 14832345229) (lf 14832345229)) (node (lf 12953575609) (lf 9298239993616737894484) (lf 12953575609) (lf 12953575609)) (node (lf 6510338135) (lf 9002839852772854530070) (lf 6510338135) (lf 6510338135)) (lf 3227913))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 7527046288075924013086) (lf 7315234829) (lf 7315234829)) (node (lf 1053954476615417994) (lf 114360215437339) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 8781695132953935151192) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 8855392013067104190508) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 828743699054886920) (lf 64327403610133) (lf 64327403610133)) (lf 61030076637231)) (node (node (lf 5838659603) (lf 138551552344142) (lf 5838659603) (lf 5838659603)) (node (lf 1548467) (lf 8265105215404137693238) (lf 1548467) (lf 1548467)) (node (lf 119311441764553) (lf 936831195394785294) (lf 119311441764553) (lf 119311441764553)) (lf 16577880247)) (node (node (lf 15101075613) (lf 1080963973643681808) (lf 15101075613) (lf 15101075613)) (node (lf 97926090784102505085681668) (lf 91269867290632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556818520) (lf 972891879727890468) (lf 193520556818520) (lf 193520556818520)) (lf 3440925))) (node (node (node (lf 882795696851353733) (lf 3228009) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3154436111) (lf 8855355976573503766558) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323589) (lf 1098969578946330662) (lf 130306155323589) (lf 130306155323589)) (lf 1621353597059760200)) (node (node (lf 81605370723237347941498886) (lf 900827139401121836) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424759956) (lf 8265006131814288850990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 114361557778440) (lf 121510330671253) (lf 121510330671253)) (lf 7584211053)) (node (node (lf 963870386419851398) (lf 16912449603) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107765) (lf 116561118134336) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 9003056021156922195982) (lf 1810643) (lf 1810643)) (lf 2023663)) (node (node (lf 10773348923200854310916) (lf 138546787237904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 828747552983023628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876647) (lf 936857586492817464) (lf 876647) (lf 876647)) (lf 3309863))) (node (node (node (lf 13356032135) (lf 3342711) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 783720898397323308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61029271330887) (lf 972886381565771846) (lf 61029271330887) (lf 61029271330887)) (lf 16040943787)) (node (node (lf 82814444134824463330082835) (lf 107214061289518) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 9298167915131978907694) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 130855843250184) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986913395)) (node (node (lf 1269787) (lf 86866653331472) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 117661435084876) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 9002893894868871446548) (lf 6241820701) (lf 6241820701)) (lf 16175079617)) (node (node (lf 10847144912192639614982) (lf 8855220867485170778140) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 114358738968590) (lf 48933166964805) (lf 48933166964805)) (node (lf 1597603) (lf 7969885260326791331908) (lf 1597603) (lf 1597603)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 10469621788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769540) (lf 882790749182656534) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 9076861042636729712710) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 116561319460880) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282405043) (lf 109962706092076) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1108015261108060268) (lf 14430150867) (lf 14430150867)) (lf 130307497500845)) (node (node (lf 99516339626117) (lf 13087801408) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 123157382692916) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 936849886958518284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 134705544077493)) (node (node (lf 10551960965571011592206) (lf 95662746484752) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581241) (lf 138552827412566) (lf 1581241) (lf 1581241)) (node (lf 6376054815) (lf 9002902903167637831702) (lf 6376054815) (lf 6376054815)) (lf 3178765))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 7822203200455068467230) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153092) (lf 1044925283906158628) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638257863) (lf 9076861061328427384936) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095354028164) (lf 878296495940796446) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025331) (lf 8855446056262632734764) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 747680004065902600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13503521126143666798638)) (node (node (lf 47832447049751) (lf 1135023667417153620) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 131953610063926) (lf 1564843) (lf 1564843)) (node (lf 1008925627905638600) (lf 936839991487938574) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 16577650871)) (node (node (lf 123158188507292) (lf 918839882200645648) (lf 123158188507292) (lf 123158188507292)) (node (lf 117111747322053) (lf 13959913480) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305049) (lf 1098992669294493732) (lf 15101305049) (lf 15101305049)) (lf 3408159))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 10603839518) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 114361558589496) (lf 130306155323533) (lf 130306155323533)) (lf 15638257865)) (node (node (lf 86871016292486) (lf 94568939372588) (lf 86871016292486) (lf 86871016292486)) (node (lf 1499191) (lf 109962840309806) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 891820483057057800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107241)) (node (node (lf 5972877333) (lf 810733698323546128) (lf 5972877333) (lf 5972877333)) (node (lf 12953559221) (lf 131954281152576) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 936831195797438484) (lf 1827019) (lf 1827019)) (lf 1958079)) (node (node (lf 11611185285) (lf 14362001424) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 972862741059141644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 9076689898154307928120) (lf 1925349) (lf 1925349)) (lf 3178801))) (node (node (node (lf 4899086345) (lf 3375485) (lf 4899086345) (lf 4899086345)) (node (lf 7583686701) (lf 9297942734051098345516) (lf 7583686701) (lf 7583686701)) (node (lf 12322920488879339913230) (lf 1098987171132375110) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 68727060930667)) (node (node (lf 12013723795) (lf 11677491246) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 100067638165556) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 1071975465952673800) (lf 119311441748119) (lf 119311441748119)) (lf 16577880275)) (node (node (lf 1286299) (lf 783720896249823248) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 131955086458956) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 1107999867475509268) (lf 15101305045) (lf 15101305045)) (lf 3195139)) (node (node (lf 12282290311) (lf 8264952078723155656732) (lf 12282290311) (lf 12282290311)) (node (lf 48933166964745) (lf 1062934733740933134) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 1044949475913433156) (lf 7852597349) (lf 7852597349)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 117658213859356) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874766045382) (lf 1044920335768289302) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7449944167) (lf 1071975472529522776) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 1597456) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 8265060173910305767468) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1108019659154571380) (lf 14430134419) (lf 14430134419)) (lf 8855504637150434525356)) (node (node (lf 810733704834072708) (lf 1135017070347386952) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516157) (lf 8265006136212335362102) (lf 516157) (lf 516157)) (node (lf 5973401685) (lf 1062963870664851468) (lf 5973401685) (lf 5973401685)) (lf 1103514964915290292)) (node (node (lf 12819095703) (lf 11677319184) (lf 12819095703) (lf 12819095703)) (node (lf 614467) (lf 138554572243056) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 1107999867609726998) (lf 15101321375) (lf 15101321375)) (lf 3244303))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884109) (lf 9297942726354516951070) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124504285601103884) (lf 1107975678689460260) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16040911015)) (node (node (lf 43431850270727) (lf 1080971123556745246) (lf 43431850270727) (lf 43431850270727)) (node (lf 103916265447589) (lf 138550008840236) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 972859988789870600) (lf 117112149942421) (lf 117112149942421)) (lf 16175194343)) (node (node (lf 100615985488007) (lf 15033983072) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 9298059838636526469184) (lf 1400987) (lf 1400987)) (node (lf 123159866671304) (lf 7969822180245194080270) (lf 123159866671304) (lf 123159866671304)) (lf 2072701)) (node (node (lf 319523) (lf 13422362640) (lf 319523) (lf 319523)) (node (lf 125907571875973) (lf 130852286480392) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101272273) (lf 936856485773213734) (lf 15101272273) (lf 15101272273)) (lf 3195173))) (node (node (node (lf 2617434119) (lf 3408241) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971431) (lf 117658348077086) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 891820488761327684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080992019110461640)) (node (node (lf 783713206178758790) (lf 11543085091) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 1080959575597367342) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1098986069003108360) (lf 1761367) (lf 1761367)) (lf 132507192074449)) (node (node (lf 3825377289) (lf 1008892084880637968) (lf 3825377289) (lf 3825377289)) (node (lf 12685058205) (lf 123158724870216) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 936839991890591764) (lf 1663131) (lf 1663131)) (lf 2072801)) (node (node (lf 99517413499013) (lf 1135039055815114768) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007083520135) (lf 1098963530625744908) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925351) (lf 1071971072872398904) (lf 1925351) (lf 1925351)) (lf 3391797))) (node (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 4362444817) (lf 8855247897879028072492) (lf 4362444817) (lf 4362444817)) (node (lf 132506252353737) (lf 129756331991148) (lf 132506252353737) (lf 132506252353737)) (lf 62129722466349)) (node (node (lf 1220629) (lf 1008913530995081268) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 8265006135112823734324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 936826797213990924) (lf 135804250415303) (lf 135804250415303)) (lf 2007157)) (node (node (lf 1286173) (lf 900814488306286608) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 15033172046) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 9076897043945958047764) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 127005875364007) (lf 100066027552796) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 738675560972320788) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 1107999870696734788) (lf 7315693637) (lf 7315693637)) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 15637880997) (lf 7822320292945868685340) (lf 15637880997) (lf 15637880997)) (node (lf 119311039013063) (lf 972862741596012564) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906709733) (lf 1044949476047650886) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 107212987154448) (lf 11476787339) (lf 11476787339)) (node (lf 1369155862459154448) (lf 9297978762848117375020) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 131956429430984) (lf 1071975468972752984) (lf 131956429430984) (lf 131956429430984)) (lf 139104127639757)) (node (node (lf 5704491029) (lf 13087719478) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 112162266251316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 8707529812508821061644) (lf 122609976533143) (lf 122609976533143)) (lf 13724904574675183108148)) (node (node (lf 12684861589) (lf 1080958476085461008) (lf 12684861589) (lf 12684861589)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 16980353181) (lf 7969822184643240591382) (lf 16980353181) (lf 16980353181)) (lf 3383707))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 3020201997) (lf 138548935098396) (lf 3020201997) (lf 3020201997)) (node (lf 15772262603) (lf 828752501791981604) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 1071986467645800556) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093899) (lf 878307490923020316) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 11543363628) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 114358738862088) (lf 46734814781461) (lf 46734814781461)) (lf 62129856929871)) (node (node (lf 954862087519248516) (lf 116561319460942) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516123) (lf 1135007169977630774) (lf 516123) (lf 516123)) (node (lf 5973385289) (lf 936830095883141134) (lf 5973385289) (lf 5973385289)) (lf 1684411689229664310)) (node (node (lf 12953313437) (lf 1080962874132037648) (lf 12953313437) (lf 12953313437)) (node (lf 1728707) (lf 85222083428360) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 936849888569131044) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 9297969747952281223198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1044926383417786406) (lf 112713566560397) (lf 112713566560397)) (lf 13282160193960349040712)) (node (node (lf 43433863536651) (lf 878297596391964716) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702322458773) (lf 100067235512366) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 114360349671432) (lf 119311307415701) (lf 119311307415701)) (lf 1080995317913796782)) (node (node (lf 963857191810515078) (lf 16107724912) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575901) (lf 1080969471202017344) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 1071971070053826574) (lf 680011) (lf 680011)) (lf 114852565098911132447113276)) (node (node (lf 1466531) (lf 1135019264605519888) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 698140415009931276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942181) (lf 7305793459875714990136) (lf 942181) (lf 942181)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 6715398563727063498796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898083468) (lf 1071964473856475204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726091)) (node (node (lf 1224988445433233416) (lf 878301994572759086) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669491) (lf 117659421818926) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 118761215164424) (lf 65426781003847) (lf 65426781003847)) (lf 16175145169)) (node (node (lf 1261056277933637652) (lf 783713199668314128) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362592311) (lf 8855392030659290234956) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 9002839851673342902292) (lf 6510321693) (lf 6510321693)) (lf 16980517089)) (node (node (lf 10846928735012479320070) (lf 7527046286976412385308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 828747553117241358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 9076770962947600744504) (lf 1925315) (lf 1925315)) (lf 3440955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555698213028) (lf 8855355975473992138780) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107132035269) (lf 738675561106538518) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1107999870830952518) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 107214061027344) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 105564659515436) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 1108013062084804712) (lf 5704933395) (lf 5704933395)) (lf 132507057627309)) (node (node (lf 99516339626131) (lf 12885426211) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 1135006070466002996) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 6789140486433576091660) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104664461525)) (node (node (lf 121506572181645) (lf 864786790262095888) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 138552693194836) (lf 1581247) (lf 1581247)) (node (lf 6510338127) (lf 9076626829067826954262) (lf 6510338127) (lf 6510338127)) (lf 3293449))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 774706002561171486) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 114360216412196) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 8781713147352444665944) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 13087506460) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 114359141564424) (lf 51132995510293) (lf 51132995510293)) (lf 61029808201775)) (node (node (lf 3691241495) (lf 1008922877850550356) (lf 3691241495) (lf 3691241495)) (node (lf 1548459) (lf 117659958689846) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 7969669057857863204878) (lf 123709622509769) (lf 123709622509769)) (lf 135805995245751)) (node (node (lf 12886196380) (lf 12214255632) (lf 12886196380) (lf 12886196380)) (node (lf 97926681079912863791333380) (lf 101165472088072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556802136) (lf 1044949473765949476) (lf 193520556802136) (lf 193520556802136)) (lf 3490077))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 112160789856286) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 1107976778201088038) (lf 114912724033677) (lf 114912724033677)) (lf 1621357445551800392)) (node (node (lf 96217938911371) (lf 918828887084204067) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 8855301942174068244526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 972878680487821320) (lf 134704470204565) (lf 134704470204565)) (lf 7584211049)) (node (node (lf 7896026205551422750854) (lf 16913031292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 117660629778496) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 9003074035555431710734) (lf 1810635) (lf 1810635)) (lf 2023647)) (node (node (lf 10773348927598900822020) (lf 1080980466318344208) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 882790748511567884) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 7969885253729721565240) (lf 843843) (lf 843843)) (lf 3326247))) (node (node (node (lf 891803995751956615) (lf 3449251) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8781505959233624260750) (lf 7822203208151649861676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 1044943975603830854) (lf 61028197523471) (lf 61028197523471)) (lf 15772246187)) (node (node (lf 10134659219) (lf 963877534318641198) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 131953073193006) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 134154378182664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577896691)) (node (node (lf 237595) (lf 1080950779503951888) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 8855446073854818779212) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 936857584076898324) (lf 8389369933) (lf 8389369933)) (lf 138554573062336)) (node (node (lf 12282355879) (lf 95667980976156) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 114359612325902) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 8560181070686570725444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 8265096193911231774748) (lf 11745468587) (lf 11745468587)) (node (lf 972891882211819716) (lf 891797948437413910) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16443547813) (lf 9076897071433748742214) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 123158389325840) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 9298059827641410191404) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 1108015258960576620) (lf 16309199059) (lf 16309199059)) (lf 139104127393965)) (node (node (lf 117108525670533) (lf 918844288233209928) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 131953475846196) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 7969822179145682452492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1135041812513980628)) (node (node (lf 10551960982613777399830) (lf 963865983540641808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 131956428636256) (lf 1597507) (lf 1597507)) (node (lf 6375989279) (lf 972891878788366358) (lf 6375989279) (lf 6375989279)) (lf 3195149))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 103915460010125) (lf 8264925058224903012382) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052438445024641036) (lf 1062939682415673380) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15638257831) (lf 9076870070726705397868) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 878297595452440606) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 123156845821996) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 828744798566531080) (lf 119311307530437) (lf 119311307530437)) (lf 13503521126143398363182)) (node (node (lf 100615985488019) (lf 14362894422) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 138550679928886) (lf 1564827) (lf 1564827)) (node (lf 123159866687700) (lf 8560036925811680657422) (lf 123159866687700) (lf 123159866687700)) (lf 135805189939383)) (node (node (lf 15033958558) (lf 1008911876090232848) (lf 15033958558) (lf 15033958558)) (node (lf 125907840344261) (lf 118757658394632) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 1107999868549251108) (lf 15101305049) (lf 15101305049)) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3244399) (lf 4764803079) (lf 4764803079)) (node (lf 61027123585063) (lf 1134993975838097438) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306960629957) (lf 1062950677531951160) (lf 130306960629957) (lf 130306960629957)) (lf 16175145189)) (node (node (lf 95667109314694) (lf 107213927071788) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508531) (lf 7896125293534955274286) (lf 65424767508531) (lf 65424767508531)) (node (lf 9002984002601856041108) (lf 114362363183112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175194349)) (node (node (lf 3825393673) (lf 864776894657298448) (lf 3825393673) (lf 3825393673)) (node (lf 12953559213) (lf 138551351017536) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 7969669061156398088212) (lf 1826971) (lf 1826971)) (lf 16577847519)) (node (node (lf 15369347237) (lf 15033171984) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 1044920335097200652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 972891881070067768) (lf 1990885) (lf 1990885)) (lf 3211569))) (node (node (node (lf 9740205138888510980100) (lf 3391869) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362461201) (lf 7527082324569524437036) (lf 4362461201) (lf 4362461201)) (node (lf 123709085556937) (lf 1107994370387132486) (lf 123709085556937) (lf 123709085556937)) (lf 68726792478797)) (node (node (lf 14161207443) (lf 13087653934) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 7527136372163099492404) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 1098997064119549960) (lf 122610110881991) (lf 122610110881991)) (lf 16577880243)) (node (node (lf 1302683) (lf 810742494416699408) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 138552156323916) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 9002983966861419020308) (lf 15101305037) (lf 15101305037)) (lf 3219847)) (node (node (lf 15503646887) (lf 8855247889082935050268) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 1071941932995690510) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1062963874422947908) (lf 7047258181) (lf 7047258181)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 123155772080156) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874766045380) (lf 1062934734277804054) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7986815079) (lf 1098997070293794904) (lf 7986815079) (lf 7986815079))) (node (node (lf 80999653353768227677749252) (lf 138551552344080) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308920467) (lf 112161729380396) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 828739301008310280) (lf 16309182611) (lf 16309182611)) (lf 9298240007368015970476)) (node (node (lf 954848892909928580) (lf 954875284275494988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499755) (lf 105565330604086) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 1098992667683880972) (lf 6510288983) (lf 6510288983)) (lf 1135041811574325428)) (node (node (lf 14966579351) (lf 1135002771930857488) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 10402881544) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 9002983967960930648086) (lf 1827031) (lf 1827031)) (lf 3408145))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 810734799580200990) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 882796796832153638) (lf 114912724082885) (lf 114912724082885)) (lf 16577781959)) (node (node (lf 25840603766799) (lf 10603749406) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447573) (lf 7822230230848925761582) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237829) (lf 828752495148040200) (lf 121510599237829) (lf 121510599237829)) (lf 132507192058031)) (node (node (lf 118208171532423) (lf 1135030262339436640) (lf 118208171532423) (lf 118208171532423)) (node (lf 855787295240175770) (lf 8265060184905422045248) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778333) (lf 936856484162600974) (lf 778333) (lf 778333)) (lf 14020088513050675347548)) (node (node (lf 352291) (lf 1135017065582231568) (lf 352291) (lf 352291)) (node (lf 125908377247941) (lf 134150821412872) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272273) (lf 936857585284857894) (lf 15101272273) (lf 15101272273)) (lf 3227941))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971407) (lf 123155906297886) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 114362363895876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1925227)) (node (node (lf 9346855575561) (lf 11544059948) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 11677581358) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 114362497417224) (lf 48934106587207) (lf 48934106587207)) (lf 16175194321)) (node (node (lf 5972860937) (lf 1080949679992307728) (lf 5972860937) (lf 5972860937)) (node (lf 16980091061) (lf 131954818023496) (lf 16980091061) (lf 16980091061)) (node (lf 999920077649821850) (lf 9002758786880050085908) (lf 999920077649821850) (lf 999920077649821850)) (lf 2072769)) (node (node (lf 125906229502117) (lf 16912449552) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 1107970729880502284) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 1098992670636671032) (lf 1990887) (lf 1990887)) (lf 3424565))) (node (node (node (lf 80396297311661228071944203) (lf 3506557) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7583834157) (lf 98967589650476) (lf 7583834157) (lf 7583834157)) (node (lf 1080987069898653896) (lf 130855843618926) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 68726792429645)) (node (node (lf 1946329107) (lf 13087703092) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 8855301945472603127860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 7969633027961332547596) (lf 119311441649815) (lf 119311441649815)) (lf 68727329415221)) (node (node (lf 10478164980977407000588) (lf 918828887084204048) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564855) (lf 16107044942) (lf 1564855) (lf 1564855)) (node (lf 16980353237) (lf 936838892513165334) (lf 16980353237) (lf 16980353237)) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 7527136358968959959068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 747682760227078164) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 8560262135479863541828) (lf 7315693605) (lf 7315693605)) (lf 3227973))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 12349391012) (lf 109961632350236) (lf 12349391012) (lf 12349391012)) (node (lf 128107132035271) (lf 1044920335634071572) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 1062963874557165638) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 94568939094032) (lf 13624270987) (lf 13624270987)) (node (lf 1369155863667130384) (lf 864785691690139692) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 1080987069898653896) (lf 1062977065811017832) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 139104127639725)) (node (node (lf 5704687637) (lf 918841539252813888) (lf 5704687637) (lf 5704687637)) (node (lf 1515577) (lf 1008905279020580916) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 6789077436038792790028) (lf 135804653068439) (lf 135804653068439)) (lf 139104664576213)) (node (node (lf 14832345237) (lf 11543085072) (lf 14832345237) (lf 14832345237)) (node (lf 4362575929) (lf 9298167936022699835476) (lf 4362575929) (lf 4362575929)) (node (lf 9298167940976408625308) (lf 8560117995003019984918) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 7315234853) (lf 6420241643651337650206) (lf 7315234853) (lf 7315234853)) (node (lf 13758980235) (lf 882795697320525860) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1108015264664830060) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835723) (lf 107212853329948) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 1135001672419491884) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 972855590743293960) (lf 64327403610181) (lf 64327403610181)) (lf 62129856897103)) (node (node (lf 1237015) (lf 639043) (lf 1237015) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 8265096208204882935862) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 7969660050658608447502) (lf 6510288969) (lf 6510288969)) (lf 13798700558169410289718)) (node (node (lf 15100797085) (lf 12080021520) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 85222217662472) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 936856485638996004) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375389))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 8264961087021922041886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 1062940781927301158) (lf 130305886871693) (lf 130305886871693)) (lf 1621357445551800420)) (node (node (lf 43433863667727) (lf 810742495423397932) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 9297978763947629002798) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 882806686598234120) (lf 134704738771093) (lf 134704738771093)) (lf 1974385)) (node (node (lf 963870386419851410) (lf 1135039055815114787) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389140541) (lf 12885540928) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 1098992667818098702) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980549869)) (node (node (lf 1351717) (lf 116553870327824) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 738675560435449868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827459) (lf 936856486981173304) (lf 827459) (lf 827459)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3162487) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 7084333445201925619756) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197556295) (lf 1107993270875504708) (lf 61028197556295) (lf 61028197556295)) (lf 15906726059)) (node (node (lf 1204243) (lf 900827139535339566) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 8855446057362144362542) (lf 135802505339063) (lf 135802505339063)) (node (lf 47834326425623) (lf 127557308317704) (lf 47834326425623) (lf 47834326425623)) (lf 1085498367919587536)) (node (node (lf 1261056277933637640) (lf 810734797835190288) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4362592303) (lf 116561923440716) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 9076626827968315326484) (lf 6241820749) (lf 6241820749)) (lf 16980517057)) (node (node (lf 10847144912193109418018) (lf 94568469331996) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035945575395639430) (lf 882790748645785614) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 9076861034940148318264) (lf 1925283) (lf 1925283)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 15570763942) (lf 112160655638556) (lf 15570763942) (lf 15570763942)) (node (lf 128107668906181) (lf 747682760361295894) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 8560262136579375169606) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559947) (lf 109964249595920) (lf 15944059559947) (lf 15944059559947)) (node (lf 3691405331) (lf 7527172396562072010796) (lf 3691405331) (lf 3691405331)) (node (lf 7718232147) (lf 1071986464089030764) (lf 7718232147) (lf 7718232147)) (lf 139104127590605)) (node (node (lf 117108525670547) (lf 12886237248) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 8265096207105371308084) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571222) (lf 936838891842076684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104664461493)) (node (node (lf 8117414155484147122316) (lf 900815587817930768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 123159664394326) (lf 12953559225) (lf 12953559225)) (node (lf 6510338079) (lf 936856484699471894) (lf 6510338079) (lf 6510338079)) (lf 3326217))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 8855211861385427648542) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 114360216150052) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040927463) (lf 9076861052532334362712) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 1135014318951071772) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 9298113870836938735660) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 972858889278226440) (lf 64327135043605) (lf 64327135043605)) (lf 13503521126143666995246)) (node (node (lf 5838725143) (lf 1080980471888609364) (lf 5838725143) (lf 5838725143)) (node (lf 1548443) (lf 123157516910646) (lf 1548443) (lf 1548443)) (node (lf 123709622493385) (lf 6789140487533087719438) (lf 123709622493385) (lf 123709622493385)) (lf 16577781975)) (node (node (lf 15033680028) (lf 1135007169977434128) (lf 15033680028) (lf 15033680028)) (node (lf 97926681115941660810297348) (lf 107762541953032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 1062963872275464228) (lf 15101321433) (lf 15101321433)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 1008893184392675358) (lf 7449468943) (lf 7449468943)) (node (lf 130306960662733) (lf 882806692436803640) (lf 130306960662733) (lf 130306960662733)) (lf 1621357445551784008)) (node (node (lf 96217938911367) (lf 918828892922937388) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 105564793733166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 1044936275599491080) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7584194665)) (node (node (lf 1543675913) (lf 774704900767711248) (lf 1543675913) (lf 1543675913)) (node (lf 8389107757) (lf 123158187999296) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 9076861011850404134926) (lf 1810587) (lf 1810587)) (lf 2023615)) (node (node (lf 88255274414894044026257412) (lf 14227767312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834058006599) (lf 891797947766325260) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 8560181064089500958776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411))) (node (node (node (lf 1140924423) (lf 3187075) (lf 1140924423) (lf 1140924423)) (node (lf 4362461229) (lf 8264925065921484406828) (lf 4362461229) (lf 4362461229)) (node (lf 12322848423038629232654) (lf 1062958374113345606) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1071986469458493610)) (node (node (lf 12013707411) (lf 1008913530592428078) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 138550143057966) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 135253889826824) (lf 119311441748167) (lf 119311441748167)) (lf 16443662547)) (node (node (lf 253979) (lf 10603446288) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 123158993305676) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 972891878654148628) (lf 6241755165) (lf 6241755165)) (lf 3162371)) (node (node (lf 11745419399) (lf 9297942725255005323292) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 972862741193359374) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 9002902928456405270596) (lf 1876069) (lf 1876069)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 116558702215196) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747652) (lf 114359612391446) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15369543845) (lf 1044953874765250648) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 1335312) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308936883) (lf 918828887218683948) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1099009161364930670) (lf 14295916691) (lf 14295916691)) (lf 9298240007368016167116)) (node (node (lf 117110136348821) (lf 1080973874818842696) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 138550545711156) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 8707691942095406694412) (lf 1777753) (lf 1777753)) (lf 1135041812513980596)) (node (node (lf 10551960982613777399822) (lf 1008901980485435408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 9298240000213807661152) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 1062963871335940118) (lf 15101321431) (lf 15101321431)) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884133) (lf 8855220868584682405918) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124496039062568972) (lf 1071946881670430756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577847527) (lf 9076897092324469669996) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 107212987547678) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573477) (lf 9298167914032467279916) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 891795194289242120) (lf 134704738771155) (lf 134704738771155)) (lf 16175194347)) (node (node (lf 118208171532435) (lf 1135024766928781398) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 7896107289032050409536) (lf 1466539) (lf 1466539)) (node (lf 119311374647496) (lf 7231952417295469838350) (lf 119311374647496) (lf 119311374647496)) (lf 1112522164304265398)) (node (node (lf 15033958556) (lf 1080969471201902608) (lf 15033958556) (lf 15033958556)) (node (lf 112713432342661) (lf 127553751547912) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305041) (lf 9076861023945032040484) (lf 15101305041) (lf 15101305041)) (lf 3473695))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 116558836432926) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 1071957876786708536) (lf 121509793800333) (lf 121509793800333)) (lf 15638241481)) (node (node (lf 95668115988618) (lf 954870334929666092) (lf 95668115988618) (lf 95668115988618)) (node (lf 65425170178103) (lf 112161863598126) (lf 65425170178103) (lf 65425170178103)) (node (lf 9003002017000365523092) (lf 972885277557686280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507192107217)) (node (node (lf 5972877321) (lf 918820090991050768) (lf 5972877321) (lf 5972877321)) (node (lf 12953559197) (lf 9298077857433082495048) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 936838892378947604) (lf 1728715) (lf 1728715)) (lf 135255903944894)) (node (node (lf 12148056197) (lf 1135030259721961488) (lf 12148056197) (lf 12148056197)) (node (lf 127008023060679) (lf 1062934733606715404) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 1044949475108126776) (lf 1876163) (lf 1876163)) (lf 3244337))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 7583834159) (lf 7822230229749414133804) (lf 7583834159) (lf 7583834159)) (node (lf 132505178579145) (lf 118761215713368) (lf 132505178579145) (lf 132505178579145)) (lf 68727060930637)) (node (node (lf 14161436819) (lf 918841538447507508) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 864790089736650804) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653084887) (lf 1108015258624950280) (lf 135804653084887) (lf 135804653084887)) (lf 16309182643)) (node (node (lf 1269907) (lf 819749693805658128) (lf 1269907) (lf 1269907)) (node (lf 1581247) (lf 14227767374) (lf 1581247) (lf 1581247)) (node (lf 16980386013) (lf 9003074038853966594068) (lf 16980386013) (lf 16980386013)) (lf 3318163)) (node (node (lf 15503515783) (lf 98966515908636) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745221) (lf 1098963530759962638) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 1071971073677705284) (lf 7047258149) (lf 7047258149)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 9298167905236374257692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 1071941933532561430) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1108004269548552280) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000833945388945089052676) (lf 774708756574732316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8929043885775664726162) (lf 9298077842039919706156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 114358604627976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9298226494919463764140)) (node (node (lf 954862087519248530) (lf 1080976073842098252) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 499739) (lf 109963377180726) (lf 499739) (lf 499739)) (node (lf 5973401673) (lf 8707836057283482812428) (lf 5973401673) (lf 5973401673)) (lf 2023543)) (node (node (lf 14966579343) (lf 864790088797028368) (lf 14966579343) (lf 14966579343)) (node (lf 1614019) (lf 85221547401228) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 9076861016248450646038) (lf 14967038111) (lf 14967038111)) (lf 3457297))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 8264952079822667284510) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323595) (lf 891803996086911014) (lf 130306155323595) (lf 130306155323595)) (lf 16577781927)) (node (node (lf 43432789811215) (lf 13087522846) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973625493) (lf 8855247898978539700270) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007239381) (lf 114360215437320) (lf 134705007239381) (lf 134705007239381)) (lf 16175194287)) (node (node (lf 118209782210711) (lf 1135030264486920288) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 112163071557696) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 8781532962685419290638) (lf 761931) (lf 761931)) (lf 14020088513050675347516)) (node (node (lf 1351843) (lf 112155421147152) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 135250333057032) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843417) (lf 8560181054193896308774) (lf 1843417) (lf 1843417)) (lf 3260709))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 105015105872015) (lf 131951999451166) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 972885282054144068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449976939)) (node (node (lf 1140973581) (lf 11543273516) (lf 1140973581) (lf 1140973581)) (node (lf 93694038668630720082395158) (lf 1135002771931119662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 972886377069330440) (lf 65426915254343) (lf 65426915254343)) (lf 16175177961)) (node (node (lf 5973155861) (lf 10469212176) (lf 5973155861) (lf 5973155861)) (node (lf 12684992669) (lf 1080976068271784012) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 7305739396888977145876) (lf 6510321749) (lf 6510321749)) (lf 1974497)) (node (node (lf 125906229436549) (lf 86871887822876) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575462789314) (lf 698140415144149006) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 1107999869891428408) (lf 1892547) (lf 1892547)) (lf 3359031))) (node (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 7583670289) (lf 9297969755648862617644) (lf 7583670289) (lf 7583670289)) (node (lf 123159329734856) (lf 134154378502260) (lf 123159329734856) (lf 123159329734856)) (lf 68726792233005)) (node (node (lf 29139004465171) (lf 1008906383028650038) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 105565196386356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 9002650696090946486284) (lf 135804250415255) (lf 135804250415255)) (lf 68727329300533)) (node (node (lf 10478164998020038606868) (lf 94563234840592) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 1135039055815114830) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 7305658333195195957270) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 12416508069) (lf 7822284264148849655836) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614661) (lf 882790749048438804) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564549) (lf 9002983993249698086980) (lf 7852564549) (lf 7852564549)) (lf 3293509))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 127555698213028) (lf 9298059818845317169180) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906183) (lf 1062934734143586324) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 1071971073811923014) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 94562496643088) (lf 13624500363) (lf 13624500363)) (node (lf 1369155863667114000) (lf 8265006130714777223212) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1728595) (lf 1071984265065775208) (lf 1728595) (lf 1728595)) (lf 130307900154029)) (node (node (lf 29139004465157) (lf 1008911880586788928) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558581) (lf 1080962874132250676) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 936831195260567564) (lf 135804116066455) (lf 135804116066455)) (lf 139104664576181)) (node (node (lf 12684861581) (lf 1135001672419213328) (lf 12684861581) (lf 12684861581)) (node (lf 1441187619047702584) (lf 131955623329876) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 8781478923887937257494) (lf 1826911) (lf 1826911)) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009357) (lf 6715389548831227346974) (lf 4094009357) (lf 4094009357)) (node (lf 15772246155) (lf 891802896575283236) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 8707908156658962727000) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 1080971123422527516) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 8265096202707324796972) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 675621309442588680) (lf 48933972254741) (lf 48933972254741)) (lf 62129856700463)) (node (node (lf 2080563219) (lf 1597518) (lf 2080563219) (lf 2080563219)) (node (lf 1564861) (lf 116560447045686) (lf 1564861) (lf 1564861)) (node (lf 123709622509781) (lf 6789077437138304417806) (lf 123709622509781) (lf 123709622509781)) (lf 16577880279)) (node (node (lf 15101075615) (lf 1135006070465789968) (lf 15101075615) (lf 15101075615)) (node (lf 46734412161093) (lf 90170355646472) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818524) (lf 936857585150640164) (lf 193520556818524) (lf 193520556818524)) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 105563719991326) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 1071947981182058534) (lf 121510062301381) (lf 121510062301381)) (lf 13282160193960349040712)) (node (node (lf 81604190059559036492267526) (lf 878307491996762156) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759972) (lf 864786791201767470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 891813885987192840) (lf 134705007206597) (lf 134705007206597)) (lf 62129856946281)) (node (node (lf 963870385950048390) (lf 1135039060579942512) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 8265096213702441074752) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1107999867072856078) (lf 1827037) (lf 1827037)) (lf 1139544861982818492)) (node (node (lf 10773132750418740527108) (lf 638992) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 747682759690207244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827427) (lf 8560172056890246201400) (lf 827427) (lf 827427)) (lf 3227943))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 7527055302971760164908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 43435743043599) (lf 114362498113606) (lf 43435743043599) (lf 43435743043599)) (lf 16040943819)) (node (node (lf 1543675923) (lf 918841538044854318) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 123156980039726) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 129756331606024) (lf 65426780905495) (lf 65426780905495)) (lf 1990771)) (node (node (lf 1261056277933621256) (lf 918821190502694928) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362592287) (lf 9298113888429124780108) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 936856484565254164) (lf 8389369941) (lf 8389369941)) (lf 16980385985)) (node (node (lf 10847144907794593103878) (lf 9297933718055750565916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 891797947900542990) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 936857587298123844) (lf 1990851) (lf 1990851)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 15570763940) (lf 9298077833243826683932) (lf 15570763940) (lf 15570763940)) (node (lf 128107668971721) (lf 828747553654112278) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 9002983994349209714758) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740152582155) (lf 112163272884240) (lf 24740152582155) (lf 24740152582155)) (node (lf 7717969971) (lf 7822320301741961707564) (lf 7717969971) (lf 7717969971)) (node (lf 5839151123) (lf 1108015258624950299) (lf 5839151123) (lf 5839151123)) (lf 139104127590573)) (node (node (lf 117110136283283) (lf 12885450816) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 116560312827956) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 7231952416195958210572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104664330421)) (node (node (lf 1302559) (lf 918829986595848208) (lf 1302559) (lf 1302559)) (node (lf 1581245) (lf 131955757547606) (lf 1581245) (lf 1581245)) (node (lf 6376054863) (lf 936857584211116054) (lf 6376054863) (lf 6376054863)) (lf 3522827))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 94568603549726) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 972867689868099620) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 9076897081329353392216) (lf 16577798375) (lf 16577798375))) (node (node (lf 774704907278172292) (lf 774708756708950046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973740181) (lf 117659287601196) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 1098959680723648520) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 110620845065368920025317422)) (node (node (lf 5838921751) (lf 14228676692) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 9298167919530025418806) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638600) (lf 936838891976294414) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 16577781943)) (node (node (lf 123158188507292) (lf 900825483422728208) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681115943859833552900) (lf 108862053597192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 1071971071530221604) (lf 1843423) (lf 1843423)) (lf 3359007))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 1080950779504345118) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301325) (lf 891813891691561016) (lf 121510062301325) (lf 121510062301325)) (lf 16175145191)) (node (node (lf 783713206178758790) (lf 918841537910636588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 9298023799943902789678) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 1062950674377408520) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1657386792662171752)) (node (node (lf 3825393685) (lf 783712100156669968) (lf 3825393685) (lf 3825393685)) (node (lf 8389107741) (lf 9298167925027583557696) (lf 8389107741) (lf 8389107741)) (node (lf 1827027) (lf 6789077440436839301140) (lf 1827027) (lf 1827027)) (lf 1958111)) (node (node (lf 12148121765) (lf 1135023662652096528) (lf 12148121765) (lf 12148121765)) (node (lf 56630151012359) (lf 114359612309516) (lf 56630151012359) (lf 56630151012359)) (node (lf 1892581) (lf 9002902921859335503928) (lf 1892581) (lf 1892581)) (lf 3195179))) (node (node (node (lf 4899020807) (lf 3219847) (lf 4899020807) (lf 4899020807)) (node (lf 3154485265) (lf 95669054717996) (lf 3154485265) (lf 3154485265)) (node (lf 12322920488879339945998) (lf 1071965573368102982) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1941613)) (node (node (lf 14161191059) (lf 1080971124630487086) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 8264961099116549947444) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 1044953867785797640) (lf 135804250415315) (lf 135804250415315)) (lf 16443662515)) (node (node (lf 221195) (lf 1134993975837704208) (lf 221195) (lf 221195)) (node (lf 12953575607) (lf 9298167931624653324364) (lf 12953575607) (lf 12953575607)) (node (lf 8389369885) (lf 1062963871201722388) (lf 8389369885) (lf 8389369885)) (lf 3187075)) (node (node (lf 15503581351) (lf 810733700068573212) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 1044920335231418382) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 972891881875374148) (lf 7315726437) (lf 7315726437)) (lf 3473729)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 9298113862040845713436) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258756) (lf 972862741730230294) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1892455) (lf 1062968273274765400) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 548880) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 7822338316140471222316) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1108016360619688046) (lf 16309215443) (lf 16309215443)) (lf 9298240007368016167084)) (node (node (lf 117110136283269) (lf 13423370312) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532897460) (lf 7379562420672666271798) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348821) (lf 972891878117277708) (lf 53332287348821) (lf 53332287348821)) (lf 1135041812513849524)) (node (node (lf 10671546511) (lf 1080959575597105168) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 1098992668354969622) (lf 1843423) (lf 1843423)) (lf 3162383))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 95668115193886) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153036) (lf 1098968479434702884) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16040911047)) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 131952938975276) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 114359275798536) (lf 134704470319301) (lf 134704470319301)) (lf 132507192090799)) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 109964048269376) (lf 1466523) (lf 1466523)) (node (lf 123159866687688) (lf 936849887092736014) (lf 123159866687688) (lf 123159866687688)) (lf 1024123)) (node (node (lf 303139) (lf 12885426192) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 129752774836232) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843421) (lf 936849888703348774) (lf 1843421) (lf 1843421)) (lf 3178789))) (node (node (node (lf 4764852231) (lf 3342703) (lf 4764852231) (lf 4764852231)) (node (lf 96218744414351) (lf 8265105202209998159902) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1107986673805738040) (lf 130305886822541) (lf 130305886822541)) (lf 16175145161)) (node (node (lf 95668115988614) (lf 1080971124496269356) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339772698647) (lf 1008901980485697582) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 1044942872669356040) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16175194345)) (node (node (lf 5973155863) (lf 954848888546885648) (lf 5973155863) (lf 5973155863)) (node (lf 12685058221) (lf 116561655005256) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 9002749779680795328532) (lf 1728667) (lf 1728667)) (lf 2072817)) (node (node (lf 15369412773) (lf 16107044880) (lf 15369412773) (lf 15369412773)) (node (lf 118210990497927) (lf 1071941932861472780) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 1062963873617641528) (lf 1876131) (lf 1876131)) (lf 3309873))) (node (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 7583686673) (lf 8264952087519248678956) (lf 7583686673) (lf 7583686673)) (node (lf 132506252353741) (lf 127557308735592) (lf 132506252353741) (lf 132506252353741)) (lf 68727060930605)) (node (node (lf 7748434236364146507923) (lf 954870335466537012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 7822284277342989189172) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 6789041407241773760524) (lf 122610110881943) (lf 122610110881943)) (lf 1108019665060905138)) (node (node (lf 1269899) (lf 864785690750451728) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 14362001486) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 9076861015148939018260) (lf 15101304989) (lf 15101304989)) (lf 3326211)) (node (node (lf 100617059360903) (lf 9297969746852769595420) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 1107970730014720014) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 1098992671441977412) (lf 7852630117) (lf 7852630117)) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 131951865233436) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1098963531296833558) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 1062977069367787624) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 878296495806578716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 954857684640317484) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 972854491231649800) (lf 1744981) (lf 1744981)) (lf 9298240007367613317292)) (node (node (lf 954862087049461892) (lf 13691805772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007677) (lf 112162400469046) (lf 1007677) (lf 1007677)) (node (lf 53332287332425) (lf 9076861010750892507148) (lf 53332287332425) (lf 53332287332425)) (lf 65428660084791)) (node (node (lf 122606218043535) (lf 98961281417232) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 85221546491912) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 9076897045045469675542) (lf 1826975) (lf 1826975)) (lf 3424531))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 8855247890182446678046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 114360350629926) (lf 114912724082829) (lf 114912724082829)) (lf 15503777959)) (node (node (lf 43433863553039) (lf 1135014319085289502) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025301) (lf 98967723868206) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 972867685371379720) (lf 121510599237781) (lf 121510599237781)) (lf 16040943791)) (node (node (lf 118209782145159) (lf 16107462768) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 9298077853035035983936) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 972891878251495438) (lf 778323) (lf 778323)) (lf 14020088513050675216444)) (node (node (lf 1368227) (lf 1080976068271767568) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 698136016963354636) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843409) (lf 972891879862108198) (lf 1843409) (lf 1843409)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3195253) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 9298239963929923944478) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 1044942876092203076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315742795)) (node (node (lf 1140973577) (lf 13087637548) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855654) (lf 7896161322331974303790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 1044943972181000200) (lf 48934106488855) (lf 48934106488855)) (lf 132507057856721)) (node (node (lf 5973155849) (lf 1134992876326060048) (lf 5973155849) (lf 5973155849)) (node (lf 16980091053) (lf 13690847308) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 936849887495389204) (lf 6510321741) (lf 6510321741)) (lf 1974465)) (node (node (lf 8412526040113556504708) (lf 6420241642551826022428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 738675560569667598) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 8781623057767711047736) (lf 1892515) (lf 1892515)) (lf 3424567))) (node (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 7583834129) (lf 819749695416352812) (lf 7583834129) (lf 7583834129)) (node (lf 131955422757064) (lf 1044953871208480856) (lf 131955422757064) (lf 131955422757064)) (lf 110016382146554406048989228)) (node (node (lf 1946329093) (lf 1008913531129298998) (lf 1946329093) (lf 1946329093)) (node (lf 9076626847213796245654) (lf 9298023803242437673012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 936830095748923404) (lf 135804116164807) (lf 135804116164807)) (lf 68727329169461)) (node (node (lf 10478164998020038606860) (lf 954857684640038928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564847) (lf 16912449614) (lf 1564847) (lf 1564847)) (node (lf 16980353229) (lf 7305739397988488773654) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 15637733541) (lf 8265006121918684200988) (lf 15637733541) (lf 15637733541)) (node (lf 119310502125765) (lf 891797948303196180) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564517) (lf 9076861041537218084932) (lf 7852564517) (lf 7852564517)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p30795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6426282bf023d001641687c8800713dc278855a800301946d080671b4e18ac02f8d2f00060004002800704923e340f3818f0f961f9c40483d309b213740a282eb1b6514160168d5501d600c46d28f95005230ac0c0811b097213241d880b10102156c2828f909f5f092c0f34fad8d2e17843894fab872a0a1414086c9043e36b43a286970d3617842158713093e0ea27d4c3950bfa12941d64fa7832e05127d2c15f1b51144606f8f511a5d143e287854f0a213e8e0348eb09f4312442864f9f8dd618442f54f9d894e0eb2724c39d1c913e6e0278031075601cc215814d01be03846aa8d2f1a1a3e660c08f569f2f0f9c1ff86490be636927cac02f005634327c9c62709ce0f4a157c03d003e01fc157833a9f23066c7b74301905a1e2a17fc2ff065e0c027c7c713052a1a7a7c6c1b90492079c0638f8b8f8e3e2643387989f0f13ec1f14f85802200340a04f83801a050a1eec39f07b93e0603183e0859f075408b82cb859e0ca4165472389f20f720a4c40b0c0e19620a2c1490032051238dc61b0be21ba4321884510da2194391471781d6046234fc71b0ba61c5a34dc69f0ba21a6a7bfc4730ae6118a7bec61d0c913d263e1880103ce02fc7a44f7b8c2a077a7bcc4b90ab53dde37587149eeb1bac308871485cb0b94171833a9ee7025c68c4f7186ee0be27b7c0eb0285375e6ea8dd90d8e375a6a1c6a71a853db670c8e150d8e385a115c7e7109907260db8035045607227b5c0eb023d3da608a82c89ecf01f40674f6580fa02ca7b1c6eb0e313d860df8f5f8c7a07ea7aec3711d453d6e069821500fa090a3efc86b0fbd3d6611e8245042a02c27abc07d01613d560bb817101613d4e24986f69ea301f406842af855e04627a7c1c1042a009a79bc0531e6d3d3616c81e89e97006c2f54f498c563d1e1cb83d090c30e5c02e83d290ab21544304f4585220cea7a1c04502353d060df86390bd536f602880531b793cfe06b87848f7301cc3dc8f3d90de1e1a424c8490fab219c3ea4f3b8c8e079c06b88449e7321b43e84f37872e0f4479ac07310023cce43687849de700647794f318426098240ec86b10393cbe2f586f10ab53cb620686589e5706dc74181cc90e721cc3bdc77b10621692794c39507553c9e3db8f2590da2002791c54d0ab2116a790c1b703911cf639b873c9e3f18b432c4f1d8f2a1eea78dc6c304260cea78cc6ed0ab53c5e2f983f50c913c561098083019d3c4e075811a9e23107c2af84329e1f15e41d8845a9e1b05b41b5812b03253c2e0b6836d018a0652784c70b0e0a17aa783c34d0cfa1d0221cc83710721fc221ac4350a7a10e208ec11d0022048a782c04507853c0e00f80190b3a03423b9c00b0ee61dc2780c66708510f9603383e48f4721ac3d14ef18b7613ec77843e5873e141c31d83e49dff0dfc3aa4efd8c0e0f0277dc6cb1df318643254ef78bea0722762c39f1d89131e27c83e2896f12dc263855a9deb020c12b80ce9de7007c0684ef1880614da777c29906753bb62bc845e9dd70a4417d4ee5832e3b940674ee9808a047a773c4fb07c93b9600f81429dc705c42ad4ee181d6051a76fc39d037a011c0134edd8922156a2dac5b5088e11f2431c4011d8d214643688508eeb1dd44314bf397e6156a76dcecf108d3b6630a804707893b5e41687fc9dab065c769c1411da3007c0674ecf90de1ee2766c19701a93b2e37587349d931014763c6311d813b1627d840307c53b0e076833a9d6b010c161811e8f83065c75a47798ef21f02044c177011121c604280d08f5f21c43d743df873e0f7a760c39f07c13afe31b8ebd8c7e098a758c39f1d613aee0e880269d4f3a9c3d74eb988da3ade3be87b48f071e0c3d7473b8e6e1cea75ac0d1003e0502759c1fb0c7218f43aa4eb18c7e0f82757c1bf03f53ab607881409d5703ac0a04ea982f206d240ac8151d4f21fc4174ea5822604340134ea38426099a750c579099d3a7e1cf83e49d3b3a1c2d34e9b873e18fc1f24e99837e18fc0fd4e978ae611cc22d4e9589221352749c7fb0f2b219c3ca4e918eb62dca747c87f10293a3637587129d1715cc22d4e8990de1fe240fc87f103d20663d388308efb1df440c47838f0620bc2d34e879c8a20c2438c87f10e13a163ab8b529d071ff441687be9d030d4c7354e7f8ff221bc4234e7d82e605dc0684e7b8cc21a5a73cc7db10d621da73bc21304c539d631786589ce7084c34881d3047939c63bf887a9cdf022c3378e6a90b71df442d4e5986963962736c1c103860cea735c213048139a6212855a9ccf0d7c34987469c971cdc7254e4f9c9e0e1a3e6c7eb0f4f21d43d3476f8ede1f341084e65839e0d5c11d4a93868a0d0454947d990ea1f62731c3a10746156a730c43f0ab5397e1568e549cbb03e437c84d09cb7019c1f04e598ade19dc3a04e578522395610983570675394e0b5856f02f9394607c81629c9f39143f54e4d8f06207c2754e4b8ade1cfa724c611078d1fce3db80d790da1f0a06ac0d5002e035a3c0c7810fe520f63b7883d0b99391e07580269c8b21d44394e438fd2390643f87ae9c7f022c1204e3d86ae08f23d5c58b0b1a29423bfc77f0f551e6e3d388750f3538ee71d8a9b012a261271dc0930132270271cc58b0b4d16ae0b58563068605f22d4c42308b114ee2d5853b0b5138de33683390ab5) (ReplayFast.packedGroup 6 0x3682282c0530fca3f1c039850510563682282c7e50bda21640298fc700e606fc3c5882d0fae1e1c43787f90fca17b42fe8db10b8a07ec12386dd0a0a3eac1408daf043e19843a286968a0b1d1428245c59b66014c2e28fc700e61e343f388091f2635ec2e083d309b23cdc3f281eb0dba08046d182271b5e11ac69781591aaa172e0cb8f6e8a0b0e0c2de876a85a7369c3f282d31b523f0c6d085cb1b4a0e7402985ed105601cc0aa80291f2a35ec22b8505078920ae2e385c10f1620b43e481e7048e092c6d786d1044d172e02980310bfa01cc2e58db085a7014c3f285ed0b8e17142e08fc700e61e343c587e7105a20243e483d309b220ac6d081e71f9a1bac6d885fd1b4a0b4c796482b9fca17b44158db10bfa21666d286dd1e5920ae3758fed0e691f966d685f91b4a0e743f286311fbd1f966d685f91b4a0e742fb8db10bda30ac6d387e50bb618cc3178da1097210342608771078e3bf438987191aaa01042bf835b031a28140818b568fcb014c6d685f91b4a17dc6d885c50b821f946d4880d0f1a1f9c4048fbd1b66172e37585ca901b01cc0af815502b600a47ca8da31af635543fec181057e1c5a2e5c5c50b821e343c587e7105a20243e483d31f9a136426f85cb1b411f960298fc7081a1304039878d0fce20241e984d90a691f3e437883f0b991dd63ba87fc8e3f21b443242d580fa034a061c1551b5101e66d580c300f23f5c6d482d51b663f6c6d182011b4206e402886290e033fa43c5882d0f92079c16982470c62092c1138dae8d4718a47a643858cc21a6216acfd71b5218c41cf8fe71b4201447f4878710de1fe40af8da31ec63f82108c4010cb101e60618dab00f208446d042d38da2092c6d742278cc21b0a108cda70c06084401480311f2a3f1c6d28da909720e7422b83c502aa14146bd42118c5606e4029839700e63cdc3c3878d0f1621bc3f3882d107e20243e483d301ca079c12382111b661c7c2e6865b0d5236bc110c6d10c5a1b0a108c62b0372079c12383971fe106ee7e38fa480f336ac7f28fa51b5618cc0df80c31b4e014c1cb86030cde30b46148fc700e61e1c3c6878b10de1f9c41687f90f9e217c40487d71faa0b440fd82470dba3cb46d283ad0756127c21585650e0236cc31382d305aa3cdc1e9841f0b1e138c2a288251056208c43a883910fe21643f2880d086e08841408283070a1b3c19286a3037601e41084221844e08841924701848e0b447f58db11f9e178437386990d2a087c39c8281060e1c027eacda700a63f1c039878d0fce20243c3886f0ff20e5c7ea8fc70c063fb458e840d1b4a0eb424f8feb1b6212b46aa81531fde35ea3b8c39d0ee13fc63178fcd0bc21b9c2e686a91b5e1b443614fef89fa3b827f6c2f71f213fae37587450e25172e39a82f71af5030e6d58dad01863f5c6d48fe71b4201447ed8da31fd21e1c43787f90b963b1c2008da5072a00c41d683ab1f52129c7b1849f085e36c46aa8db31a1a0afc16d803d1ed635ea7b1c3951ec53fa6318839f185601cc0aa815b005200c47ca8d7b1aaa36942008607078e0f141f184910992110c281855a8b9701440dc87870f1621bc41687f90f9207a42e586291b663b1c2008da51ec700c41d68fa9094e3d8c6d882bf1aa93f9e7ed8fe58402368a7f1c21b06753f866d28fdf88020f8279ecf3d0ff13f760188fa89ec700c41d68fa9093e36c43028f629fb73f5c7d24fd9837218a416d81e89faf18c41cf8fc9880e0f82061cdad1b56369c0618fc88ee301143b840e5837218ac0f440c380a63f1c039878d0fce20241cb80c31b4203947eacdb30c4e0f4c26c82011b46014c7e380730f0e21bc3fc839702b235547dc8857893e130c1d68da481cb014c7e380730f1a1f9c42b80c31b423f546bd80e505d2054c6d140e58c6606fc0724fd58c6606fc17b80e583f6091c3a48daf0cba1b2431186ac8187014c7e38073018603927e3c029006200b47e340e59b6618ac0dc83970f0e1e343c5886f0fce20b441f88090f920f4c0f481e70e3e091c2e6865b0cba36bc31686d70d85030e31581b900a6030c6bd8fd30f16039441682d10f9207a27e9c073029a00a40188fc79aaa3694261839d0c0e1dc620683c681cb18bc31581b90f163f1c4168fd2818718ac0dc8053072e13f47ea82eb028a051c07280eb1aaa00b40398f370f0e1e2c437882d0ee21f2400581e70186065c6974fd58c5606e40298da31faa0b440f487c310da1e140398159005200c47ca8d551b4a06042618f129fab368c27e8159028e03ac6aa4fd38f92079c12586d71b5d3f4612481e69f9f0e5c39a874909b236bc31183d29f9b0e5c0dc862b03d20f4c16884d90e693f266d68fc31b423f2425c4fcb848e03627e3c62b03720e5c3c3878d0f1621bc3f3882d107e20243e483d303ce13641238fc70e6912e66d3862b037236a40298db31f7a201c400882d10da1f243c281e900e60b4416d815b005200c47ca8d7b1aaa36940c080eb1d563c4c0a3819b097214227e4c9b90cae275c36487491b5d3f1e2f086e70d86173432e8dae9f8708047e14fc582aa35ea7e1cda91f83057c6d14fbf830200f47894fbd872e189c26e83d29e9306e47a44fbb8302003400c84c302353ee62de85329f6f16f429b4fb582b635527d9cdb1095a35527d8c0671f23054c6bd4007801a)) (q (ReplayFast.packedGroup 6 0x32403b8d0d088616b23e1cda700020fb46d283f11b5201e400e800d1b56181c1f383c709660f142bc87711aaa012c61586590d8a3b4c1008da10c5605346bd805f1a5e092406f87d70f8621b43e882830b5a110c2208f031a193b4e0008da707e23d246d4485f8bfa12b438140799b4e00047d2807910bd214e43687968cff219c4294285845217e4217867e80f332f46d5800107da36943b88d5500f218cc6d0814d1af6185c02981b90c5a36bc12581e70f8e219c3cc860707ce0a140208d0d01c23b4c0c781971a5e01dc0634ed380020f9c65e83ed1b4a36ac30380790c6636843168daf0ee235540a68d7b050a00442ec8c2b028613c4175800f073a12ec1de84290b590a161ce8c2b078a0f1c2bc84b30b5a110c2208d0d1b5a03843648ed280f332f47d38f9b197a3e9c6d5800107ce0fb46d286070402368431586590d8a0e747e380531da600440208d0d00f234bc12487d700ee0a143e28f8d070621bc0c781b30f26050c0d5852702f23bf4215809c80f3003c6d086c5032e3e1416880e50f8621b43e8807901b13b4e315839d00a630ac1e283c70af212cc2d68443088234346d682291da634bc12487d71f57171c1414ed3832e3b4c3e1886d0fa2021406c8247050516b600185ad0ab53b4e31581b901ca079c16882471da53e9e6d5800107da36943b88d55029a35ea7d2cda71f4a000442fc85f1b510a160dc82849f4b32f47a48da68ee3181c3b84f89832e050a7a4c00107ce0fb46d282eb1b46130c0ac8d5490bf0fc465e477189861dc2175c5bd0a7101e612386dd1e060a0a000cdab00f200040318d2f197a019c6bd80691b42012c00e80c3080e18c406f8fd30f1620b43e487d70c521c8c6d942118c6208420ddc42b1f2100066d580791b4e217c6d0862b197a06ec00082ea985b0d5c166400180be34bc02580df0fae1f0c436878500e63f1c0008da8966b36bc32e8dac8faf06e47e842eb997a35ec0aa8da91f8e05346aa885f00d6369c6d0862b037206ec025800d003230b46d9862f1e9201cc0708d0d05d606047dd81190236369418883150fae06d407281e70a4e14b4097827316693d2631583970f1a1e2c3f3882d10121f241e9812f01c9217e10081ba8b8b137c42f41bb9b4632f46d38fa51b46012c00685c500ca017c6d08d2f0c563f1c1cb81591aaa06ec06d8f491a1a21b47df87f7097106ee31581b91f8e0e5c03981bb0f0e1e2c6d9886f105a13f43fc87c909720394789853305a206940a248578c0619843688698897312e442b4f478c4611ac7a34f878bc21b0a42fc3970c56217c16b80e480f301e465e44d78e8a1a52269c4d30a92135a79cc05d1f4d3c0e1148dac90cb0e741e3485f800a0f4a402c0c91f1220123fec5d10d8517de2aa85510a110a160f382850b8f3ce43e142d58656098203ccdab00f23e1c2e38fdb1b460b5442f8d7b0b6636a40ad8d55007a17dc3fe8db08bef17dc2fe8dad10ca369242fcf030b8d1c061ce804110bd171e2e38da68973130c26284b91b490bae2f68c2b05d5171e0708d0d01be34bc2e38da902be056c0aa8da31aaa35ec01e8181032e1c5c18a81aa8b8f038468680df1a5e0b542f68c2b1f56368c1008da10e0236cc175c5c71b4a17f46d886eb1f6635540a68d7b032e13f417581449f670afc26287189f57054c0ac8d7b1aaa065c01e818101d63c4c0a1852703593e9e7de80050d4706e43514f9b81c2343406f8c291a5d19fe32e867e9f330afc08e4f91830202c216ac2d51f0f038468642d585aa037c6974f63830206aa2d9c631073e3d8a25fc5b3097e14e27b1c4071f0d0b5661482d49e9b065c06842d59af60b546d38f038c620e7c0aa8fc91b5114462ee85df004d0b5628882d51b4130b61cb82db1f260394002c005100d0b5616a8db30e0306e4313805301be03846978d0d185a201c41687c901ca079c16882db048e3b546bd451185aa36cc0df80531856037c0708d2f1a1a01f4616880310de1fe43808029006200b46d28d55073a14140138455088603bc2ad819d0a211c061cb8fc30e023f92616c3971f2635ec614c1971ea121961cf86030082100442fc45707890b5616a8da7098e36a41f28fc485ab0b547f280df1a5e3e940a98d7b05ee13f47d3485988aa110c2ad42118c0e0842415cf030ab51c060a981591af63554075803d0302215c08d42d59b42014406f80e1040a34bc68687011b5220ac315839700a206e416a824703ce1f2c3f3880907a6137c3e08d7a905718ac1cb82d105d603946bd87cb09be1f9c40483d28e03038468680df1a5e01f43158051037218bc6158fc70b8e369438087d703ce1f9612380d28faf038468683970f8a1f2c43787e70ff220241d583ad07a610ac26c85051d963eca380c39700a20b4417580e51af61f143e1886f10da1fe43c28f9b029a00f46aa45c7873a181c2068041078a0f1c22a84430966156c27a85ad8b5a14da263c39f0c5e101c26345c59f22368a282c03d01be3e6469742d3830200f405840799b560b4c03c41bb80a20b640f487c310da1e140dd8072897317f46d842f580a63ef2169c5c10fca0b4c7eb8da90b8e0bd46d080510e010bd67f28fdb05a50bbe17782f506750b4e2e385c11b4e014c16986330c5a18bc6d08daf09723f1c039878b105a1f247d742d39b4e0b4c28284b91f86) (ReplayFast.packedGroup 6 0x1e32403c82d100d202e42e88108f3b21743ce40e990d603a23edc86b0fb51e3e43a878e8edb21d43b647e390ea203a3cfc87f0f3d1f7643f87dc8f2721bc3c9442190da1082005c86d0015173642185cc8fc321042e64545905215123cfc8230a891e3e41285448843202c21043258fc60c923b6c7e1064903a63cf80e880f71e3c03d400b8eda002a3bbc777001536a63a2860b1f59369e31b83dc9b4b015c7a340e580ba039217ac3f105e9368e1cf8f809b4306f47bd41c98bf607226bdc3a11e0135562c98f0a9a5f0e747824d0d873a3bf265ec0671d8930ae0308ef481ef05d407b421d83820872214c3a1085106360b8818c83bf06f40ef43c3873a0f0a1e4c39d07910f8e1cf83e2853b070c14e449d874612720d0c17303412cd61a78e4a878b0e741e243c1873a0f02434c63b1b41219e0348e9890570e7476c48278afe399a410c44b0789206e19a833105f520360f580d487a31244284424587ea0f4211fc23f065609122d9c3f50b65202631d8ec0900700e42d948018302046400f80ae8ff318dc76047d18cc21a52380c60d0e011f2e1bb8e568e4303ac39047c3853e047a3cbc7e70f951e2e1be81b28e430bdc0a345c3884a117a26bc00f01a512ae0dc824b0d963cea251c5c30e410f4601c8f171cfe16ca1d5c039072e1f143e5886f0fce1fe440483aa875b00e41cb8847108a21bc43687f910020eae1d583ad07a60f4425584a30b1e107c2a284d709d51c8e31d87228e4b21d440d45b3872a17cc7ce4505872e16ca264c4c91ef10aee1ca83ac83d306e40f442af81b601ca03ac065037e0bdc7af40078c163faa000c505197a001c39284d90f16369c1cf800107f619046158209037e01a40aa8d7b0a0e0b9c6d98e990c36091c0ad8d5501d63aac0c78199032e34bc02680df00ea01cc0148f95004e060415782bb0e2d01d6000878d0f0a1f9c436884d0f2e3c5c0638da500ea0114013478b80020fec1cb861d00a60f4c4038801105a21b40af815502b6212c3c28da31af63554075818b1b620afc40680e11a1a00f43bdc18102311c960008cbd000e190428282091f6a05546bd806505ce3b822d9c4df07a5141665e8fc1000d13d60dc8fae800f001c6d444d7904221ac41344b98c3e1f5a259c0810ab511560318e9e878f17cc30c838d8d96191a12ec77b1035062e2f88f7c800f00043208209000e35ec032818b073e18fc77341fb9e661e5a0c5c0010c82083c0038d7b041201940df8cbd1856369c1cb861d07e6014c1e38415073a07ec26c852907a62004436878504ba3554075804508aa3c4c01380731f2a062c040800283f7014c00083f305ce01940df8c2b028e051400f801101d603c40c78d5504ba1e343c28199032e1f9c4368d2f10121e5c06f8f471b5e18e40fd824704b2031c19d8077071a343418b81871caa02ba1e3c05300020fcc30e839705ce01940df83c709b20f4c400886d0f0a09746aa80eb09ee014c61584bf0006398c25980291f2a0204013425d80a600041f982e700ca30ac016807301be03846978d0d032e3b547568ef504ba0cec0c3838d03550f1e0a281971a5e037c4dc4007800219041048cbd009e05346aa800700d218fc76083e707fe369409184f91b66186c7cb8031000217cc1ca8847109621bc41687f90f160eac039842b01c21414686412380d23a6a003ccbd029a355402781250002190410782091b4e0e5c30e83f3000e105426180451f72136429583d3100221b43c283c708aa01cc7ca81810246046c18a80ef035e16742894455808a0e740df8c2b01be03846978d0d00c201f4282802708aa110c077882a878f011426184f509de0f1c0398f950302048c18a81b4878f30ac0708d0d10b21412003c0011b4e0fcc30e8397097e3edc26c83d3100e20b442584d7097200a40188f951b4a0e742618f05078e115c2f680071b5912e60008da70c3a0e5c1f984d907a620044368785100621bc3fc81bf185612e4039853901be03842ca8d2f1a1a398c289806100fa00f424c802689af3edc25f8c2b09ea13bc731855b096600c47ca8da50986110c78244b3800218741cb83f31f6e13641e9880310de1fe425c82ea8457198426b40c38f1a08ac323407984561e32003c6cd0c8d000665e8dab00f218c41cf800107ce12cc00387c305b6030c6d941e380ce16ca003c0011b56001c3028db10f8601440dc80790c620f9c3e880631a5e09240f187cb0fce21a44338db30c521ba41ee84d90e49219e6d580070c0e369400083f710ce36a241fc63107c30e7c1f040079b5601e4318839f00020f9c0038da902aa12ce72d8d7a800f1f0c0dc80511da636cc31481e90f8a21bc41f800107ce36ac03c86310cb22cd43e880671af605346aa80070ee236c46d286e90bfa0e542594ed380020f9c6d580790c6236846bd80c390ce030a6d0c39f00ce141c1f148679b5601e4318839f10ce00023e1cdab00f218c41cf800107ce1f0c6d043e187ce0f8259acda3197a01e47d887d090cf0f9c39147d180f200041f38ec71b551f0e03483e080f301e465e4799870606aa2d6c6d70cb112ce2e686d70dba2cd203cc0790096003400e8da700020f9c6d58c2b07e20fb46d48da50c0e1dc41e283c71aaa15e425987c30c2e18cc3168da11b5e06e4125814d03ce35ec3e3805f10ce34bc3cc80df08d6))) (q (q (ReplayFast.packedGroup 6 0x3e347c841bb80fa33d40dd8dff1c4a112c2328f911c5a1f960ad8d7688cb10242dd844b08f906ee71980c91c6218642f981bb1d12211c1c641bb80fa06ec0648e310be63ca42158f911aee032471885f319ea014c7198619191e324c0a683ad071906ee0648e310be638cc30c84650fea3ca40dd8d7688cb3a244238f16819333d4064846501c2389468f807d0fca103c71681551b3a200602f8f4c8fcb33d42328e2501c2347c4108dff006203247e88e111f82214401f803d1b6a35dc30087e51f3a3ca4716842b0b7611f23f2c03f1b6a003403e87f70ffe1f943bc88011b81214667a84651c4a038468f88211bfe00c40648fd11c223f04719862300a601f44288dc10496079c3e287c91d12201c1e984d91f1610ac1d4849f0a3238b42dd85309f1733d47c8847d1aee16ec7e9485199ea20846ff80311fa238447e0807d00c207fc6da860110021efc76b8f29085603447ab81a508f920063008cf50062072c790829f043e20046bb8fb51f2d2086303840b08d111960648cf510a2384423283e71f820fc41f68e2d1bfe38943b88d7719ea05346ce81970b7614e40d681b309760d540c644659c662144708862319ea014c2328dff0c0e20846e0824b03ce38943e4840b060211a4039802b1a3d20862328dff10a2384467a805303fe3894303840b08d2347c67a8db5005e01cc3c38ecf04463ee40e385ff040238d46f282a11aee15960228e5a88d3010441044659c662144708862319ea014c6478c9300623cdc039846508d21e1c3c28e891d9e035c79284f507a637040ff8db50c023ee42a2c2bb1e521594244843710161512428cfed019113d631284f4819338cc67a8d4d0192379442880d71fd608046e04851819237947e48cf501be013471987850f221edc0398f8b1a3e01dc4288d771f9e3844311846b040221b46e048519f16347c1f38cf51fe237fc1fb8e251c5a16ec29c84c51c6a17f47dc88509fe33f24303804504060f146da842b0446027a7c5c3e71f923f047088fcf1aee00f41018db51f163f047088fcf1aee18040e58f21053e087c4004fc999ea00bc428c2031b69032667a80c9006200b46ff8d770b931dc47e440c98192347c67a80df1c6609340268ff50f0e1e1476780d71e4a21447f58dc10c663fdc7088ff11fc2172436281ff1b6a1ac43598e349fef3f046d24feb8c4a20da359c2a31fd51ac630286588b931ac42e486b29fe33fc47f0c4051c49032667a80df1c660934026802b00ee3fd43c28853019211ac7f88fe11c493fd667a807302be054c0ac8e2d1b3a35dc0f187711c220fb46ff4ff199ea3fc47194ff382a636727f8c46b02a638446ce8fef80ce3b1a7f6ce251fa318c47e84fd58c4a00ac06d8fd49fd717fc0e54fe9884619b27f3c29105f93f960ac8cf49fc310147084fc199ea3f041f680411bfd3f7e0ac8d769fb7065c6ce4fd7832e017c7a84fd584aa3cfe0398f3f03cd3ef67de8d9c9fa7056c7164fd1880a368a7e7ccf5029a056c6ce81e31c593f3667a820103c637947e4c15f1c593f1e0a68d9c9f8b33d40a9814d1bca0af46bb4fc39d9238927e0ccf507ce0fb47c54fbd829a35da7ddc5bb0a6d190e3218f289f7300d41118f209f6b00e415081ca85af016416b81e89f671b147d8c5b90905212614188490c953ebe1ab8e6a9f5b3b3c42386469f4f00ec3008f9d05423e963ff877903953e7e02e862b09e93e7625382ba9f3717cc6ff4f97840237927c9c3e71d053dee3658f7a9f1b112c7124f8b9c4a37fc30388208b5b18b42d64e838c023c8474182ba824f049c0054f81866209027bdc7f91c653de62dc84849ebf007c08f47c38b7e120a231c03b0576072c24f87c288bb11742a584629e0700e478147e58c56017406b87e503cd3d264e9851713993d1e12f86391d5d3cee14f811c8a0b016c2824f338b4a1e3c418480580ae369412688049e5b0a441624f1385323d4a785c21b0bd539fe26583c880ff19a403f821c8c8739fc3214f078b4206ca749c5f900ee00dc114809f1d263ca2782c5a1035d3c0e25383a89e030dec19d4efd8b4206b277bc6371d3d3bd615f84cc9dcf0cd47b84ee58be6192276cc57308b13b5608780f69da717c43244ec58bfa0aea759c12f07a53a6e19383029d33181c1e24e8585220b1a436c24910d9399e14980f68c9b133c2aa845a8c9719342e0864a9cb7132c7244e598b3e068272bc4250111392e613855a9b670cd41814db18102110c6bd4daf9b5617cc01c88471d120aea6d6ce41032512e602a84b89b5717cc323487f8c6e0f8a002c00501c921d630683c490df0f1426a486d81923e2c0f3486b8c7e0f8a400c03d100112ae30f84aa8b8b01742e2485d80be3b52421c05f1dc91f0602f87c0908306fc7594821873a2082390c0650e41062e1f7818a9073013425c42858d920a1241bc0510fad20b61ce8f9e90530e5c7c94825836e3bda411c7371e0d204e3038f2c90231d7c742417d82d605f20cac16d03291d0e39b8742839b06dc0e641c7836e071a0e5c1b7039505fe0b5817e82f705ac0bd43a9872a0ea21d7c395075d064e0b68192832305b40c843d3872e0f4a0f3c1b903cd07960dc81e490071cdc72c473f8e6e1cfa3a0c7370e811fd61fa880280f71fd403d47ad8fea1eb2407c839106d1f9e41c88128eef1f9c3bb478d8fce) (ReplayFast.packedGroup 6 0x4a47168771098638c40dd8db5005e094426d807307ce3e3469744db81be33d2128c78501ae20e20ddc7e5025238b426180e91a3e3e346bd412981d2347c0dd81291c6106ee67a8d4d07f6037c12880e91a3e1f940228cf51a9a0134039815502be00bc6ce8de5037636d2192ce350586132c0ef83c9015a0472128c0691b8233d46a6878501ae094441c8e3084a303a468f812990423892074c7e5008a01a46e08d4d19ea03a4718861f04a2396c71a85f1064a38b41fd8128864b03a471887e5008a094472d8e350be201a46e0861f19ea353406d8077098621941e18615085636d419287c5106d0c9667a802b0f263b3c04e81cb02f23cea128c3e704a10a362ed8f8684a301a46e08cf51a9a03a4718861f01921e1406b883681d303a4127c40b1c4903a63f287711c5a33d47d98e1107e201a46e0862b072e181c6a680db00ee00ac02280f9037201346478c93078a10ac06487870f0a1e4c3b980d71e4a027c04e81e701ca14141e9834b049e094414684db01d20c927d9c7e508021dc47168cf51d8e019c0aa8d9c9f3b00b41fb8f9c9f3720846ff41c78542071a3f2c7e51aed3e5e716815b19e91f963f28f971c61062e30a818a9f2f01a46e08cf5005a3534026804b01be12e43e4830100e605340ad83f31b3a38b47128e110c6e32f23f2ccf5005a01a46e08d4d009a012c3168fcf1c2218ac06f87d70f920c0403983ed1c4a37fc2d9c6d9029101a60348e311f2e33d47f98cf50b6636d401780691c62353402680df1fea1e1c76786b31c6a057c0ac8e2d1aee1dc42628dff1f7e18047dc8d1e88c737fc30084628b6701a40ff8e308a8b1bbc14e406999ea353406f804b0c7201343f28e1100d20f842a28dff006201cc3c38e891d9e389474f8ec1080638b42d98fa91aee38d47cd80eb01de1d3c2864f9b8be633d401882bb093e3ad46da8daf08c600f468f45458fca384467a8d4d01be01342a24f7b80820f0a2a2c04b0c7201a41f08cf50a8a01cc180884b0c963dec77cc3fd1c49151667a802f005636d42a28d1e8fcb33d43f28e2d1f3637fc7d9802f005636d468f8f8d1df13ece67a83f30c3a353402680df00e61e1479283d309b238942048fba9f371f94716861d19ea0fcc6a680df009a00c42f980730f0e1e147448f251c4a0aec1e9849f09b238ce2dc85328fcb33d41f9861d1a9a013406f8e330f0a3c942828d9d00ca0f4c26c8f9b1bca0b9c77087e49f37057c67a4ef9905610247124e3399ea01cc017815f1fa636d26d7c5f51f7135ee30a804707911db60408d7a8c870c04425864a8b6b1db43f583868a6318741f9802f0bea11a2279c6690439111e6ce815319e90af62f085d10e310abe2fa86190d963eb47dc412990a20326015804d055d023e07582bd023d012e0648e311c661b2c02583011096111c71980c91df238c2025c08f1b3a33d40258051009a014c6e08d4d1c2204a4712438d89f60ffc43541298c7e33d465e8e2d02be379417387c08097111c67a804b1a3e00ac094408f888e33d40258d1f0056013c047812981c201ca047ce2519ea3f6c180884b011e36d41c686c502510e362238e33019238c430c86471b5617b42f88dff1c6a1024260818b808e2192094c7871d1216ec0648e31090604a42048f9a8253111c67a804b1a3e00ac2408483085610247948dfe811f03247188e33088e17d430c8cf50096347c712818b1c220e341cb81b7009e00ac423884510963b3c7928301104a0f4c0398129011e1dca234c0c300e5062e67a8fdb019238c42fa844719ea012c68f802b1c6618642018469031637fc2dd848308fa1b14215864288d3100c0648e310bea33d402784470096347c0158e330c3201cc180884b1f66191a223c469088e3672234c0c91c6233d471283f31c220fec6d7444787ce03247188cf51c4a0fcc70883fb1c5a0fe46ff8c91029a35dc26185bb1a5e14c421d8447075b13cc276855a831733d464880db1a9a018c2dd83df0b6a11f427984ed0876156a025c0c91c6233d402583e707e60fec1fc8e251c2238b46ff804108960eb41e185cf098632f47de404b819238c42348db50bea38cc30c804b03162146180884b0c91012e67a804b009e01346ce8c291a99062e0648e3108d236d42fa8851031638447198cf500e6037c2558d4d1c4a370403e80630c7e3d347608d9d08063f6e0aa8e2c9b5f3bc4716446990a233d46d78d4d009a11a406f807288d3062c7088e33019238c430c830110961b2c6d586471bfe17b42344daf9b5e35dc0c58e1100c63d447daccf5029a3f6a6d7c18b1c2236bc7da8d4c9fa707f46f24fb5807e0e7c0de8f9180c601f401380ef192238947a88f8b80fa3e440ce844f1cc136be01f885119ea013471980c91c621864365824d01be01cc3c483010faa212c1418dab0c8e087c6ff85f11b420b0c71a48518316384467a802f006236d46ff85458c2a11a671283ad87fa11a20ddc18101d60af408c418b99ea014c71980c91c6218646478c930316010401e8dff1aee17cc0dd86471b5e129c0a683ac8377032471886cb1c65062e67a8e33019238c430c81bb1a9a369423588071096062c06f8f368317062c71244658be615120c5c0c91c6233d40178031005a36d46ff8d770c2a112c23483c90812132c716818b1c6906ee03e8cf5037600c40168dff1aee)) (q (ReplayFast.packedGroup 6 0xb741c387df0fd93f96333855a9fc307040df82609fbf158c3b84fdb826a04ec0134fd38a1e144c24885389f9f124429484ce9f9b08641334fc9873a0e8422c4fc78abe10da7e2c7070e1a17aa38cc5db0b9e1c627e1c5631f153f062b18f8b103216927dec58b1f77158c7c588190b4d3ed605e81951f673a9c29d4f9b8c2215944328f97815206322a8c5550aa214327c8c1951f1b3a9c2d24f8b8696024c0bf4f89890611727c3cdf119ca0fb470143858daa0e1279dc1eb04c912c62448519096109a63b6855a84cb09a419882649047157c43988229df30834769ce7904093b46244879e9d8b07ac17f4e798c12077a72dc80b0f69379624c80f690ef379443b487581f221d2723c56b0e8138d6378849c9c630b9c0328eaa9c5b1bcc2e54e2583d6098a708c56b104510de20f84369bff165c3aa4de5903a12c26e0c7290e5e36d634486810bd536c61a486ff0e7d36760e782c49afb18cc32c4d77839e0812697c60d10c9347e0f882f899eb155422f46158692185439f4cc18c220f1265ac6bd06fe098c03082669963125407b4c93869e15bc3378740991f073c1634c298922142a43ac6f90591201e20f846e8fcf018401347b98cea1cea3d0c63b07b91dc6080817c8c2b39e415545c9866a08f225ac33104790eae25a855a82c30eac0b045c58fce21ea26dc4290ab5118e43c880b086d0eae3d387a0864b08ec16bc2170d29093e0228874833f07ac130414b80ce0f7a094c79d0f6901a6034812900ba016c658412980d2330402c8cb480d3013c02880531af9012e3008fb8805b012c127812919ea00b46ce81550b8900b60258069049e06ec70887710f0a035c26d87871d9e3a241d58d7701d6017c30a85c9029600b4192812919ea32442238d1f00fa00f406c819f08c600f43038db105ad1dc62e4814b005a0c940948cf500e61dc407086011a3e3e6c712477180d2017c0a5802d064a33d42238c291a3d185630a824f009604a431685ed0cb11856025861502510eae02581290756185636c8e248757012c034824f037638440948fe51bca08046e0862b0b920c943168cf5191e324c0ad814d1c5a196440985ed0ba237fc36183ab09b517260258069049e06ec708812919ea0fc42e2ce2d1c4a1b647d8414b825236d41018de519ea3f7c0258069049e06ec708812903fe370431582031bca00b41928cf50b8a37fc1f68d2f02961e122e2c129040637942e48cf4805b012c034824f037638440948cf5005200bc018802d00563f246da8dff1aee347c6f281bd03fe0e743b8807d1f82370471685c51b3a141602f8e4685af1324432424f8252093c16b44db864a01a4025824704be3704261c62b03cd0b5e03482d700be130a16bc2d7098736740948cf502aa38b42078e2485af33d419283e71bfe00c416b8db50c02111c2828d1e888f3ee407087b885af37fc2238e1119ea00c409483e7064a01a40ff82031a5e37046f287850c56052e06b8f2505ae079c0f483d31b3a091c16884d90295111e7f08128864b04a467a804f00a2014c6ce8dc11f9a3842094ccf5098636d4094805100a637042238e1082530c9470884db1aee012c31b806900c633d474f812909b63e5c6bb44db864a3844025863700d2018c1f08cf50c2a347c01588070602136a403ce31100e37fc2f983251c22012c31b806900c60f842618db51096192430f8dc1088f07f42238de4900f0c94708804b00d23be40dd4615898636d402181bd073e3e4403444db99ea01cc26d80e11a3d172e076829c864b33d471a8029006200b40158dff1aee347c1928e310c3a33d41f98e35005200c46ff802d1aee00ac68f861507a6211406b85ca864b33d471883f30c3a0c9230accf51c620fcc30e880710960c962618db50c2a38c476983249c6b33d471883f30c3a130c6da8d2f0f0a035c79285cb07a535360308f468297065c02f8ed10295208602f8f888b9713642618db500d233d46a68e351b3a20840fe8de502b2172c6bb482180d2370407282d1028a3b844104e3599ea054c0978de501ca07f46e04d4d80d2018402f8dc11b3a04bc0724d2f80d233d403980e11a3e389401f8d2f0032017c6ce8fc5029a1dec6bb4d2f80d201f401f8c911e9a03446ce8fb51f8a35dc0c08f8b01de0462261c069038a130c030820890433ed46bb44c399ea38c42618e1107e6014c4108d1f107300bc07087b91b5d20860e280691042012a261c1c500d2012c03184c31a3e208603e820904be034a26dc06900c6136c2828d9c8fcb3d1c12f813d01b11416614806889b7012c03481bb19ea055471284031c59130e718804b0c6e01a403183e119ea00bc0e280e11b5e083c10487bf1e8e0c041738073009e3672223c06900c6012c31b8e9f19ea057c0a98e2d09f636720ddc0630ff104a627d8fc681d312b47624069825233d46a6804d01d237fc01881bb00e61e1406b80691b821f5c223812919ea353402680e91bfe00c40dd80730f0e3b3c74487e500d237042e0861f057638c424f82031b6a072c14f811d1f72060468f444780d2370422384c30c56187c7088e3100ce3f0a261c12919ea353402680e91bfe00c40dd80730f0a035c03487d71b81111e2238de48377136c6a6412999ea03a46ff83f91c620fdc7168e2500961b641f38fb081d31f940348dc119ea353402680e91a3e) (ReplayFast.packedGroup 6 0x534612804517f10a1e30c85ef0d9215642a9854d0aae1e2418087d5109620943238bdf07ce0fcc6d18e4a8363185c31f8633184e30c402985ef07e611a203cc07900e5033e150832d067209042ef828501821b245f0817702e607243dd87d5104a06c40678ba083630a8419683390482177c14280c117c21b240e487bb0faa2094070828702ee05cc0d880d917d506c61c1817102e616fc0d842a1865a0ce412085df050a03045f0854d0aa615642ab8e3700522f145cf85fb1e421edc06b82a1178e188602884f4854319743648bc50bf600a47908ecf108e1edc0db8013002a0cb419b884f17a618cc1008eaf17920a845e583950c4220f437385eb0c0a194c5ec82c7054629e2310c6210c462f6c5e684c720010a865e48bc5036e004c00a832d066e01143038bc1058a17ac15086e7118a20f4310872917b5213e30c864707f20fcc1fd8bcb179a2f44022838d178205345e14825849a037414147c7819e2f7a060cbe1186a17ec5eb81c90f761efc3ca8ed7018201145dc8c0918f605d40b8817302b2056c0a68c55190630742dd81410d5f0c4c0d740c197ae00a42ac854d02e61184631842f14ce28a47948bb90ab2154c2a6855701c20fb41fc809f18de31ec64380c11fa22fca142c5df065a0ce4120855902ea05c42a681771dbe010c230828518c62f5c604842f0452278c0ea810114e50a162a6855902ee05d476f84610bbe0cb419c82410d92010c0bb81751dbe00a40ea86af04520a145d68bfd01c21f1c61d85c78496189402882830b8e079a3e3c17702ea3b7c0fe815918990a161148171085e17e41428a6713c629cc427824b1dae3ca41d7810917f62e8c0ff83f918091abe364865d008605dc0ba8edf17962e7c5e085f90d5e3fcc5e346af82ee05cc125862500a2079c3e287c71d1219fc7ce86af17a203645df846b179a05345e78ef11785177e1968339048215640ba83330a9a05dc2ef8825037a071476f802708c20e7c44e88a104523fdc5eb8bcb179a2f1c46182630d92092c5e988ef0cae2e7c1f688e491430e7c2a6855908c20ce40b8833317aa32346308c6d119a098c622824b11ce026445048cd8c4600dc0ff8bb7190a03841f6805300e61b2c03c8daa913b0cb419c8241104a05dc0ba81bd004e15342ac8edf08c205c4466889f1fc20cb419c82410a9a15640bb8175104a3b7c23081bd004e07142ef83331fee098c44e48258bbe0cb419c824102ea0ccc0bb882517c223346238263037e009c1ce8ff5115e3fe45eb86c911ae3fc43718bd29ff305c47fd4ff597c205c444f8fe19ff22f52623cbe102ee05cc460889d191a09340678bf0913b23040bb817301b205d40bb8249037e009c1ce889c97c32f847fa8bd4904b177c1968339048215640ba83330a9a05dc230839d004e06fc1318885049223045f0882517a92f861118229186509265f0824d0492311a5f0c5590aa615342ab8be104962fca442c17702e60362412cbc7177e2f1412482251181177e7fe832d06720904412817502ee177c1128229178a06f40138bcf1cfa178c2ee83390666098480245df865a0ce412088251ffa177c2a6855908c239f444248d186ce0e1a466c17502ee23344678026915f2f3c2178c5a910b0ce40ba833302ee05cc13088c1113a009c46888af110a233244ec17311a6233c4588885818a2f942178bbe8bbf0cb419c8241104a15640ba81710a9a05dc1ce8edf004e22742ef900908be23344428095179d177e0bb8175073a009c2eb85590a9a0f1422f817702ea0e7401385e50bbe0ccc73e8fe1200b1b6c36150038d863ffe73e82609ffb0cb419c8241104a15640ba854d02ee2f546228fff004e06f42eb85df1866088c8028c61200e31b480183c508be3ff43e28ecf1b5e321436c8658a00706f45ea832d067209042ac854d2006233422f900988160822801c17120062272803cec108020822802c32d067209040de8c3317aa088c0b8889d0ab215341d28461119a400e04a88849ffb05dc0b9862b00ba3ff27ffc32d067209044128bd5188a0e7c636805d0c560e74630803702ee05cc5db80e107da01cc3c280d71ffb1f5c7e5c1e71f962fc2412c55902ea15340bb81bf004e0e741cf8461104a2f546308c6d006e3ff461981ff176e321407083f900a618742f9885100e53ff60b882231ff920962a68559073a11841cf8ff7044a17ec4678fff17962f3401d900317a61b3430e83eb1f5a2092801c54d0ab20e742308225119e3ffc5e78639065a1b6446b867511c21d1c10086b11792103c5cf900182be2f427ffc2250bf60e7c1ce8639065a153401a842f18b631647ff8c5f0db2235c33a88e10e8e1ac41f38bad00a6111a7ffc2250d9a1b6c46b4ff7873e0e740b88ff704523ff64678ffb913e3fe604a88889fef05d40b88bcb179a2f142fc81fd03fe2f245cf8bd300620fe4366861d0c8e211c74482bb093e056408d8bc09fe32f545eb8ff111872f5c5ea85ef065a0ce41208175066605dc5e38263049623041128bc5037a3b7c0138bcb073e2f3402e83eb095523060ba8177118623040134ff18c3217bc362817502ee06fc013839d073e2f2c5e683eb0c8e21147928ff09feb08945e24ff380862e7c5e0815903fa2f227f8c39f179a0fac6d28e7d177d3fb609681909fd702640bf47ed8c1a182c26642dd86c6)))) (q (q (q (ReplayFast.packedGroup 6 0x5cc27d81428917186c32444218e8a0ce41968da90d3e076411d42a18c1a102422483c481871b7434c40c182ea05dc28840998e8a1a6a02bc6030dbe103c32c402d80ae2edc73e8057065a0ce412085df018231840148bd5018630cc021802d190a0fe42f98c0717e20134064815b0f0e1e141808c811d12035c792884b057612e463c849f188a0f1c64680990b720a1c63683d309b214ca143c4030ff1026630d861d192231b427c840310d500b6630802d07ce0fb47638c6c805b31840618c33180e0a1c3c387851d12035c210802d18da0a840bb81730c5620dc7e5402d8132131c01681ff040631143518c528133301c63081710a9a155c64084cf1e06129c63c8405151e0264501442180a20a860ff8c44850f03840ad814d00e6320460d805303c631b2061c0e100961efc1808287190a030c636805307da01ca143c04b0f7e0c0407083f9019201cc1578bf100a23234442825f1889030e02587bf060220fc0648bf11fa231e2060c045176e301c0ad8c81029a306c0b8817302b231e47c28c530b761aba02bc0570bbe03040618b9f17662ec415087f9175e10842178287175a17ec02281c91d9e211c2458bb50d9a18741f78646891710ac2a685571a1a22742684421818603042ef832d067209045cf805705421fe45d78bb3045200a4210828703921eec3ca84691cfa2e82234c07701ba027a210c5590a9a0e941f4846115190a862ef80c3173e2ec42ac854d08420e942178461054110861f38287175a17ec20583fd176a2ebc366861d1f5a0722150c3e70bbe030c196833904822e7c1148e7d17420374150817113c62eb40228ba3076e040c54b405781862ec4061832d067209042ef80c1173614545cf8229005215640b481710a9a05cc23483a5072a17e421784611196278c51485bb1cfa2a645d0858d0ac6168c03b80dd054220bc04f83e70f221e543fc87fb175e0ebc02b800b09161e7c32f8467084111a62ef80c101862e7c1148029050e2eb40db8045039210243fc8baf072e015c73e8ba100ee0374234405782ee015c02d8ba11e9a2e92234c64317450a160b881730b7606b2061c0c10bbe00a40618469179a18dc2548bd30d9a17bc2d982851d9e3b0442383e70c9516ce0218bc1179e18dc760840302b62f42254c0c308d22f347648bce88d3030c06085df005239f45df80df08d22f4c31684a907da0fc45e58bcf17a21b6440944a98052037c2348bd300a601cc3c387851d9e035c25481ff178e18ac3eb44a9978a17ec142cbe11e422f12061c0c10bbe00a419683390482038425485b3050a030c23485c79cfa2fba234c0530d9a17bc1f9861d08d1030e029839701c208a401480770186171c62f8047008a30c460281b70392190e3db87bb00161e5407d809a8b8f03841f682a081871b342f783f30c3a030c06442858052171c070822918d61b3432187c50fa60a0c1238285008a2ffc4428be7097230f40a681590c723abc60987c785ce313a142c5590a9a11841428c588c8717bc2ac81750aa615342ab81771d123b3c0e48e4b1dbe316421783f91e51171e07085590a9a18dc76083e707fa11842e38e7d04520a145f245c781c20a8462f86cd0c8603222d9c4a901c208a42ef832d067209042ac854d08be230c4578c77008e1b3400081b71b5e1edc3dd87d50506091c4428beb009a2282254c2290182177c014832d067209042ac81710a9a0cdc2d981c5036e17ec7dc87b70f8e12a422f85c7072e014c22383ed18b631f402282cd18020a9c4f08a73012203ec00545c78ab2153422f85fb1f721edc0db80e1045200a419683390482171c1f3884f114300a40b8897b129a221c4578091008a002c07d8c00909f013445045c78bf63ee43df83010f761e540708229088e0324004809f115e2fac6338401037512a62d985fb1f721efc18080c10bbe00a40bb81731d9212a422380c900a601445f385c7187912a636c87c70c5a0f9c25483ed07e2213c0a48c5c909f1b642a6862d0ab2204c2308f7889530cb41148339048212a42ac854d1026118462c842f153512a663881c5065a153419b855718d20fdc62c8045059a2ffc26882a7095229d23e3c5fb1f721eec3ca862d01c208a401487c7013e002422383e7109e230e0708229065a0ce412085590a9a117c4bd47c78bf600a43e3804511860f9c2058401088e014c63348c388563434260889d1802056c63a48a197d606ec633489d8c5a213e36c86b08f8f10bc2fd862d115e1b6435883e7080a111c0298c588b67030411485df065a0ce4120855902ea15340bb85b31dbe010c1018461153610bc626815917f916ce114832d067209042d9862d0ab2153400086d91536052423045b38c5a10bc61285b3000119760bb81730b8f097c06c447b8b7e11ea150c42f1d250a1e5d68047174d0a16217897a81830ce419980c1036339f413340cf85ce0502060c5df065a0ce4120828517c2030436482a1019e2e9c07081b10b8e30820d8c285019e0a845d380e1065a0ce412085df01821b245f0802902ee05cc0d88eaf050e0804611865d0f121f5441287c68dcf16347c8465d81c200a42ac85530a9a155c32e807300a6013c0af8e4b1816078c617465d82b2057c0a98bf9185e302c02281e3184a0fb4613428780521b245d380e10362083c61882e71816013c143807307f2) (ReplayFast.packedGroup 6 0x1d24639861b10a211ee01580c900e62f9c028825f187910860048079055e0ffc0bb81751dbe190463484210ff1119e62e828718b10ffe0e58009050a0abc17380e1005605dc0ba8edf0c3a014c03987851e4a08ac26c83ff02ea05cc3a48c651052050c60843ff8396002414282af05ce0384015861d00a601cc3c28f25045613643c38e89079605dc0ba8edf00f219042f982bb1e52127c2158e33082e11ea173c17702ea3b7c016866f17a22f2c018846717ae0a1c1ff82e7179a18740298f350455119e36583ff0c950b9e018828707fe0b9c5e642af850a072c004802d0cde0ce4196823b09161b2c1578bd1178a2f5c0178287179a187402983ff00e61e14792822b05ce2f2c232c60d0bdd0b9e029861d173a05a479b80730b1e1e1c73e8e89177e119c23242af850a072c004802b01c20abc173861d00a620e40398c2f0f0a0c04792884b045613647db84091dca3092157c2af0bbd122e14281cb00121904016848b0056038426382e70a62177e32f8c2e8a63100c297ceb10411131e30e8053098e01cc61783011096191c6d585ed0be2309461b8409089212e626083c089172f44157853107ff39f417442af850e122a142cbcf0396128c004864102ea05dc01582851dbe0abc20a8c7518ce316c30e80530be616f403987870f0a3a2479282bb0456127c26c852e855f0a140e580090c8631d2142c1cb0946002414282e7000236bc157865f0f7e0c042ef8c7a850b014c41c800080f3072c004802d0d8a0a1425183ff097201e417384c700010b9e32085590aa615342ab8e4b10720abc028804d009e31bc61e8be718263d1c173820e80f3128c0ba81771dbe316c0158c670c3a014c03c44b980120a1425c8c748cbf20e41578051009a320c620865d17d912e6016800903960a141ff84a30d8a05c40b984b90cbe16f425481af18160e440a98c228cbf0a140e58643873e190c0a684a91829190e0ba8177037a009c0218c008bbf00ac064807300a2013c2548c0d0cba2f7225cc2231b5e20e43dd804d009e1f541418247095222145ee43ff89461b145e884b90c962f142fa802f0c860c04425865f0c8e2f2c30c861b07fe2f5c2ef84f910fd197e1e386d317ad190e039804f0c85192e25c839f02ea05dc0de8027008619265e0814d0c8712a45e144b982ea05dc5e685310c3a014c76f8bcb006201e603c8daa894703845e742858d8a072c004802d0daa128c14284b88a632f145e684c780a614c225cc17502ee2f446418c690056038430c82af00a630bc0398edf060231744258daa894700b436a86c5039600240ba8177073e128c5e88c830c320abc61781bd1dbe009c62e80431b56300c4258301019205345f68f4d182d128e01686d5091739f42018339065a0ccc19b826705d22634124863f1d5e21ac65e84f905fa07f4189823b135e09b44bc42e981be03845df41cb80122ecc1428bb0824301dc06e846b1009033e26c8142801305d40bb812100122e7c5d68edf174e36bc1578ecf1772211c0bb81751dbe2e9c2fa8f7d175e033c5d8400980122f2c0e58efb18c60ba43c28f250e3e12e462c86371d3e1d2426c8c650c36128c24544b985ea1d246324421805a183c0de866102ea153419b855702ee131c20b80270c6e010c2f58749099e108437b43fd8a2a057c0ad8c4d17fa010c25c42e9819239f45f241cb81c200ac423884b1d9e0c046d78073184a057c0288c4d03fa30ea004c02d067205d4196817102ee3b7c11d8009178a17d401782e9108e3b3c0e5829f02aa056c5e18bc1008a1c5a174c17702ea3b7c5e285f51df63df45eb8bcd179e033e1fe87f88013183406782e90011033e070817702ea3b7c30680cf0602212c77d8c35000217be2248384819f00ac0ba817300e6057c0aa80511846302c0678c2085d317d46d78edb09150026070802b044636bc41c82af0f761efc767800900a601443ca8301108e027c325842b0d8a1a64174866118dd177e5ed8c3910720abc028804d192e312c32e8bf68243048401642e98c9218dc31d8c968457014c1e9412182421e1c1808e891096192c1158f16824304842ef85f30bde3a2442383c71e2e122c7be86170c3e190c3248bcd18de31cc61e80c905d235345f346498a2a154c2ab81771d3e1924625850d192e2f6c3f280c917ed19261f2874902aa3072321cc550e92315a2f7c0310be60e940bb87f505763ea424f85ef179203240aa8be31e9a303a2f7c64901c201cc2f7805102e231247cc8bfa8bdf1924070807300a605540ba8177037e07f43218bff009217ba321c17102e6190a324c17117823e645ec46439c62047415f8c1e848b05d40b88043023504862ef8b9f1756048430b86190c36187c5dc8bbd17520ba47578d4d03fa091c5d08ba701ba088c6d788490f7e3b5c1154121806e17cc0ba81710c9209144238ba31d123b3c15d8fa90096127c5dd8ba7057e010c09045df8be605d40b885df0c9209144238e891d9e057c5cf8ba3006e012c15d8fa9174e127c5dd8043058604822efc6190c36177c0af85b88bdf0e7c01345df82be2ee2115c61b0c3217cc362822b177216e63a48bbc845700c47ee8f29057610ac24f822b192a1d2464c422b8c16001c1158c968b6719847a04511837a06fc10344c7873a0e7c20b44b982ea05c42a6855702363bd408c44a982ea)) (q (ReplayFast.packedGroup 6 0x6c4027802d013e01e402b81690dbe180c4428d7d049226347638fb1045505a6016809f0ab23a5c04c414982d205244bb8271136905261368275130502660b881730359015e016809f00f21b7c301804f067205d40b883330a9a155c0bb86990bc617942ec80270132052402b84cd0402080c1318049110a0ba41248169062a04720b4c99712e209ec4c54149805a1b7c04c817702ea180c34c85e30bca009c01485d9013e01e40278339066605a40ff804304c619641f3840f080a221417481490f0e1e147448f25048a07941fe8c5c848b31c464a8da517e90526039814900a6313a0f2c0e91fba300a0b4c02d0dbe1534196809902ee05d430186990bc61794013809f02e20cdc2ab8049058e0794207816883cb00b436f86030d32176432c4169899a04720a4c07300a6057c63440cf8c02111a04cc02d0dbe026204fc6df0c06112434c85d9029101e60278bb9173e0ce419980791752098c3128885174201dc06e805510da11ac7648bae80f3013c01686df173e01e434d8bad06720ccc0d8842b006e22140ff8ba1174e01dc06e82230c023ee478e809e80f32eb45dc8339066601e40ff8263040607fc5d4824b0e8a2eac0de8bad0a9a155c5dd80cf008607545d184d5095a0a9455d40cf8dbe05d40bb8027118223bc13e888a80f32ee436f8603174e033c03c842b0d32196c0b48ba7044608045d58ba7065a0cdc3a28bbb058e0a8c53d4169974e180411181b7072a2ee45cd833902d205c419981731752098c1258625009628944ef87b70f76081404a809101ae20f43ea830505021dbc0f2828f06ce0d0c2da40cf974e185c319863117522ebc125805d00961fcc0f340798096180401b87bf1dae093c794404f805a198436a807908ca013c3018385085609140ff80cf173e2e9c5d68223009600d43dd879508d219745d040cf805a198436a8603048a07fc3168127019e093e1f38658845708ac1f883ed18b908ae62c83f718d1049e017802b1789033e0bb8173005a180c1c286610daa091406881ff085611940678053024e30945e580e1044601cc5f287870f2611a2093c0cf00a600b433086d50c060e1412281ff085611942ac817702e6049c2078e9701a20ba403987870f0a3a247928f2907521704300849f04563d246174127805a1b543018f1e819f00b430183850856198436a8ec90c5a119462c8bcd019e1ffc794860104a2309a067c0e10f1a11ec064888517cd013e016807908ca00245e98bb518be00ac070804f1862012c30087bf0602033c22380c900a22fbc32e8c42819f0f9c1f687f918d5013e5da86d50c1e013c09386170c6e18e46de8c4300e61e1473e80ce824f198436a8127049e013432e8bee849f183c1c2842b0cc21b5434b846518be01cc3c38e891e5217f43a28c88819f035c41b8bee80f300b40048339065a08ec03c824f17a61b54307804f019e0384015874918fe05dc0ba81bd19160a0c6358285873e3aea141c0531e6a0bd2067c28718d6038401587491916189c029817502e601cc3c28f25105208ac0678c1884a307fc093424f805a0cb419c823b03fe1b5433082458c5a049e19c8333200501e6004802d0daa0cb419c823b0c1e013c5da8ec900f207fc5d44079975e01e45d9820317563ce42dc40798c5a015a027c17702ea3b7c1f387f9009e3c7c5da404f87ce013c1f68f1f18d5013e1f38f1f18bd0026016833902ea0cb40bb8009009e01e40938edf04761192093c3e70ff2049c1fd83f907e6119a093cbaf07d62eb203ccbb1065a0ce40bb81750012091476f823b009e0f9c0b983fb07e6128c63a8bcf1f2a000463381b7044636bc0dd887f0f6e2fac27d888712c201dc02681271829013e004817502ee013c03c8edf048b2ec41fc8c5a80f3013c0048bb102ea05dc1fd83f907e6128c62d8c75179e31ec0008c67073a1b2c1118daf0f761f54141824b187e06fc1c68027182a01140a68c00809f00241f3802d009e01e41fd83f907e609145e88bcb179a11241278648848b0914320852e848b15642a9854d0aae392c63785f51b5e1b2c30c8ecf108e191203cc32d0672013c11d800907ce00b419b8b9f17722e9c36582231b5e1eec3ea88251742072c5d783ef07d62ecc5d6860d0542112402283c1174613045dd82cd054e1b8453c404f80120f9c016833902ea0ccc0bb8edf00f22ee45d686cb07d62ebc0e58ba104ce09340bb8175037a0e7c0138043174605c4370804e80f305dc0ba8edf037a0f9c01683f907e6318c62c86cb073e009c0e586e100f1072e19c833302ee05cc06c8ebd1b4501e60218bfd18c60ce40b8833304ce2f94126804f93d207540808abc801305d40bb800903960a141578edf05ce00ac0708079009e091430e805300e61e1c3c283011d123c94425822b04a2136473e83c718c617cc15d849f1c650f1e1e38da517c9013e03c81cb00120a1415782e701c205dc0ba8edf07fe0944426878d1cfa013a1ffc39f0aa60ccc20187230ea9094664183c718b9013e01580c900e62fb402784a917b90916070802b02ee05d476f817318de31641e385f3108e212c7448301057601cc24f8051009e091461e8c1317fe05040ac87c680f30024142817702ea0abc76f83ff08ce072c17380e1005600b403c8421050e122c31c8c3d00a239f4039825117cd122e2f986610d86) (ReplayFast.packedGroup 6 0x13fe77f855b0c761bc427f87348f8b086413547bb9cda3c2c19d479384e609e453646b796221dac35b871f84f22aca35bcb4d0e3e1b4c0d9859f07021d5436e86b7055e1e3403a8789839e082235bc6dd0dc20d5c02b83811cda167c3aa86b7036a073c3c4863d04111e260e786890d020d5c3c484190f261e5612285eb0046034a3c9c2950dd61c9c16681150a651e261cf87888d6f0d5c02b8e6d0d121a0435b83ff036a0624731478d86fe3a8a3c4cdb500c61c9c74f4787852a0cea3c2c5d30b9e1cd22dac5b505991dd619d8e6d042e17aa32ec3570cb91c7e38f877384e62b9a3b8c06510811c8e3918ad7017a28ca3b7c1db047d1c8e05d80bf1499033e0678f0c8e3f0d5c1bf86bd042639dc0fe823c8e2f3d6c03184188dbf01041e446d9803e051a36ac59f03651ade109835700ae397c11d46af87621162351c0bd0b26065232fc5291851197611e82ad855a0cea32dc59f07021d52325c1150319192636085ea8c8b1ca42f5464383fe08fa31fc097086d189e10b8fe88c4b0604230461d86c6393a30dc781070d186635e86570dc916462c881948bff0d7405682408beb1afc7f44131826216440c945f386ae073c1cb82cc8bdf155422c45df86ae0454056818c8b9319d472345c783ae083a2e0c56f1f1516e6401856f1ce23e2a2dac3350485156615982428a9b075c1034545839e083a298c35703b614be109823c89eb1adc35d85ea8993162c7da442d8c2210b2263c5911fd9130e1a3877089830d5c647416f80763a0a02ac0550fad01ee0b7807a89170d2c2454301869e0c0202ec05d098503a62b38db0807300e407444b9873e1c8a150c60f05410a1615b8284850718441414047808e3682254c37f0d8207bc73b44a38abe169a245c56d1fd511ee4158701047511a60f8820888cf044c0c64465869e15bc3d38e4502fa21d459a4453824a36b2224c56702060d3c0be444783d63dc2216c3c10b023e6a173c56d05cd0ffe1ff85eb052a3952210c21306fe1af472a829307190ffe0f786bb1ced0ff62c485630b490f862c8812d03250f1e28d853a833f0ddc0cf4397866a0ca41cac1cf04790e36131826700fa1f9a1c2c3570b920b1a180c56f02fd0bd60308f6085d301142648d2e85cf02540bf42bb858a042c7a742af87023962150c03f046e077a147c44108a6156a143c5931d720642142c0ed0a890a0e0228e7e850300ec30082ba83cb05d40bb81e484a30034760424f98ce316c1f48c74849300ec3008f20848b00747a5422b8d2a02ac34b4221820a040c4a841e5837a00fc01341cb807e08220e3c0d71e4a3acc07241b983da09820dbc7310a2506c674e874082d33a1c3a041278eea217a090c6350d8503ee1f38072813b02743ca878881cf1fcc79040d98ade0d3c3a040cf9c860e1a060c171013f05cc0d5409184963eac27a4079885a1e7a02bc17102e6012e0d687610355002e330822080130ce4199817702e6002c0258bb118ce128c04f8c7b0012098c61f80d904962fac23589908013002c5d8804b18ce014c03c84a3179e002463b817502ee06fc06080010402314402b8091004e0e7462d83ed019d02460298091008a0fb462d4091844601cc22387870c023b3c62d81c701210306005800903fe31da04fc02d0cc200240058c770da218b4361833906663ffc0168009001631dc19c832d013e07fc11d409f8da2180c42b809f1e4501e60ba8177024e3b7c03c409f873a18b40ba8177037e009c1da8658809f3cf41d4404b8012002c63b804b0402013c7638407001631440af8c748097012c027c00b1761012e025800b179d012e027883f009502460228c0080af30040ac8c508097002c251804f005a180c1cf8559067205d4196854d02ee015c22d804b0cc21b4434c823b037a3aea025c02b00960144039878501ae13d463d404b809605dc0ba839f037a009c0218bfb029a056c60681e31881012e61f802b00a201cc3c387851d9e035c27a8c350096318a02bc863009f002c0048c7680170024027805717a6321c5da802b01c2002c04880e71886014427a87c50f923b3c180807307ce072c5f7809f018201140218c5f009630c2073c39f02ea05dc0df863f004e01140218c5f1862012c3df83010b8e027e1f080c88123002c0048057176a05d40bb8091013e3b7c297409f8012015c5da800b009e02440e58bd317de321c6028c5f013e3ac4621409f872a01dc026802b03723f5427a83f70f8a31fc3b98ef101ce3062048cc050806056c63f400b8012015c0278339066631ac0d8800900ae2ed40278c8717a605dc0b9809f037e002c62f83ed01f5002e5e9802d067205d4196817702e60e743068edf0892009c11d80450016024463f83f101f7048406c8bee8123102425c400b980a30c411181b700a60e5c015832d02e20cdc64482cd0bfe0a9c7dc8a7313c203ec3db80910015027e027800900ae321c3118bb500a62f4c070802b02ea05dc621824b03ce1f24180807307da317c76f820880af013c0168339065a0ccc30186df00ae08ec0b48b9f1772079404f8baf03fe098c1278121110a2e820f2c1d1018105a60278e7d05d20ce4199826702ee05d41968057047606f40e881ff004e0924445409f837a05d40bb828480f300ac0188bca80af00b40bb8173013e01e402b80d105d1015e02783390666))) (q (q (ReplayFast.packedGroup 6 0xde436a4bd783d6067c1328b9f866a2e7a42fc191024a3b14223874910bd0a961a782a497ab1254249829c89e7096c279410783d6206c7628197033d03f607e81070eed21e617682609017202c43c4161820205825e9c609047d214623a885097a315bc2614109868e15a4084817c979b0d8c1c34bc7869e15bc3d38e45178d2f2e3a18e710b9104c61b581309793173c38a4bc7860239bc3a047db8f521f6c15442a58f4e391472982a516690aee2b7834f05760c025e2c3a3073a1332476cd110e3f332406d8d368c931afc324400791da001c38f4bc3801a046a5e0c4930ab52efe00b800d01652ef60118015015d2eee1ad870f0af61d1a5dcc3bd022e3a82539c57908c2155426a47c594e62d622a7c54f034118d62ee86350f8a009a5b5c67d16d52ede10c80a31cad2ed6304860505951c7e38f8b4c94af04bc0958a56976717842ec8734975f14a42488bad87623a8259dcb3b16812eae35e826683bb07741654b3b8b8a2cea5d4c63d0e692e9e0328264973f1d245cf4ba3838206fc13148ed91da1d7c5d14ba58b361d525d1c27d17252e860f78264973f096417d4139892214a42bc83b1099904ce09c8133004d2e761b586a2973719542414b61807a00fc16549e1807a2782594c5791db913ce04184f2914316041ac88a0915f0e0409e88ae95cb12642ad4ad786b204444f04abd8f661e8c0b14abb83461daa54cc6f901f212c249dc2c50c260b2239ec3790e791e4e3c98ac904e609bc54349098b3a0682476c007156520de0978e4c8dab167409e81a085771eb415d400786ae001c476893b02e2160c48487470d1e1a1441b837f09521b543f3493d824a058a484c1cf000e0d5c41b87450a5d1b5636a8e62906f242449e88369407167c731498d841623fe31688fe927b001c39c898c927723b40da492b807a046a3e6c7cd070d23be2b488ee921323b45a649078ad20d0c477c10302f90ad619a82b5047923b63ad80068fcb040c25847c7879235ec020823a83b30d5c0ec8a8e8f5f02540bd473b8ace1cea3a1c34f05cd001e00383750f8d10861a78e52800f108400387af0fca242448381b302e639540f6874303691f963d780071cee1af43b547af87221ebc0df8007042623bc0e78e6503da06b449c87e491cf05346af48b787d6336a3d7c3911aed1dfe14882f8800f10840038b4c8ee706042f94743866a0a4c3b940078722001a391c08b0efd18ce1a7856f11cd0aee43e8742800f10841ab80071212241c6bb81cf0c660a440f882c5036a044415d4633800e06cc2c3c8291aed0aee0e783570575001e5cb83571aee073c4778633052207c426082c50df206b40b88863030204540c2810b1cca08fc7a7866f000e23b445b8e6312560bf405d85870ace04940c887af0e7518ce0e78357041e06b431982c5030208fc36e893b15cd18ce0e7820f0c663abc03081ad066a0e5c73286dd015a060439184811a6e348c0ac8ca28cbf1cd43a5865e85771f947328335057523be5cb88ef0346286a477c1cf06ae0d3c47784c1058a1be407c8b351ce2394a477c56f069e0cd41cb8e650cde23ba49dc277172523fe317875491fb3c547b3824090ff0cd411d45df8afa177a0b0c34f02c2394a159c2b306751dfe3bf830090c70d5c0ec811105891f9605387e4870b076c1c2484d83f2098a3f2c357030202843f982c48ee73994050887e8e7b04e468f44218706108235bc37f14051086210876a8a630df472a447b8d1214c2210c47b127a24ec3b98213036a05c473280a7084111ee3b9884d10c606d41098e65014e02b41ab81cf047a05c414f86b708f61f941b183451c9e1cf23f2c8ff11fa108239ec357047a19bc3f2873d0afa045437c84d509a6124429b47e5847608f4056866f0fca1d02547c0a704752a3609582e094eb02b45124a738a462e0a325c57d0c95299e1b1830b070d293610b823c9053167c1c08828948b0d1439f4a338e621d52512c1cf047d280e36086bf0fcd278e345823e93c30754162483986fe1b04131863d0cb509ae1bf859f1cc617ac40286c104d520a641c88290cb526d63a282ca935f0cc4121498d8eae2e5a4c5c34305cd25e61b386a292ef0f5c287497183861fca477c08b11cf1d04738830091cb085c19d47d5815a1f52466c3f31ba9232e1e6846c918b022c77648c386da0652460c17505263952443c56f069e221c0be4805819a2012457c73105f9171670885c50c7d22860888f968b2302ec1b68590913b018406948879ce22cd2442c1d91ead21fe053802684d30624056826890eb14645c1486d8e260b22435c0d3055d215e0858111004d1ade3b586b710ae2c42431c30b1659202e04a880b086d215e13c885690bf0cd413148579566195c2a2485187621172427c3591ed1213614886bd06fe084c72a878d196a39f231fc56b0cfa18fa425c661047921261ab8335056608ea41fc115036920e603a884100c20aba41bc27304fe2b923fec5cf0ff920a66a6884100ca0682412c33506560ce43dd4813866a0cac16348058196009a3fdcb29025a2912093c2950ded00e609380388feb19dc54c440988c2102422f47f38526009a3f3c3571caa39b414a85ea8fcb15ac2b38b608d6f1adc5a647d78af20ec42f784cc8fab16040c646458e5e19123e9c1ed019a09923e4c423084a08723e3c3810365) (ReplayFast.packedGroup 6 0x23da01cc5fd007220f407e86a501720f3c2384d3d8bd234f4418842f8f4e3914180842f01b134f62b7879499f715e45e24c5b99f620c22f4cc5b0ade24e469e808b0bd2316c49c8e3f0ade0e7448f892708ba162c33785a71d0e036271fc095113117a62f48c5b127215bc69ec3010f4e20c43caceb90b4d17a644c80950126316c49c89170ade1ce42f485e30bba17542f3839d123e11d43b58943124e237c71c88311c7e1e5447986c3017e1a9c69e4c5b8b7e0e7462d8ebc91f311cc2b98e929127224c00388f89d7b16bc2db8e629d73162c49349338a3624ca75bc521125d39c673880d89d671e9c7228421095a2cd2706c39d074615c470684cf1d631be407c88869c1b0e741d18e0c9d3b165c7314e9387420e747e4845b0cde18ce0458632894f129425388869d130e7c1ce83f11bcd3a0e25683ae8ccb198433282669cff0d3433b85610e81397e30587451eed21162fc8844812308a40484cc1899e330426845fb8bf6397a73ec3d50a1139ee07080511e7d211601b8e7a811f010c04740918d92024230fcef3104100160028860838f187c02881c7108939ee2178f289cdf2adc575826d16a1397e1128f209cb3005c2144e538cea06c2727ce4f13b219f44df4e4f8cf219dc4e14e4d8c5a18e41044879866a21e2725c0bb1c85391e1a686770361390e2c68561188938fe1a98bc685730ddc15c4e37817a311a28bc1030842206428b4abd82563c341848abc9bd318046f44e3386ae395447286c29c63108c22f48618c5621820e6c03b0399145e28b83fc9c1b15c42664b638aaa152c2664aa9955219f45b14dfb8af213326f4cf2b075d2f0e00c8bc284bb15742c4825d09613736095836b18ad371e2bb818c8b6b0d5c0e785b49b7b158c4ae4db18706314a6d7c3cb08d936b631883dc9b4b1a0c7f448778d1a1c2c3a347af81d21bfc43b41078626041a2b6c56d0f5d17d610d85f49b430d1c7ef4bf185362fc26bec02f00010e365d1838c836315840d84cff868633fa5f7c17517dd0e16302838487c713ec1f14d4d8a362aba68fc34d0e7d33fe3e6817e9903181c6404cfb8f4e1122620c0bb1881331e7388e10997b0d9c1f0498988ca0c0419a8e3e8def0a5438486f692c726244b148c38176230a06ec0df01ba32721f1c06707c5316662c85a6994b1344267871100820f1264acc95194a038467d46df88ae1b7a65accc507d6331a64ccdc707da3732626cc4d1a7d325e6398c7999aa31e46774c9581ba037c64f4c918aaa152c2684c8f869605f2646c35b0e8d322e14a8f5298fb06f463e488586ae08f444282409913160c3a34c879af61052642c8670419192e1ac864a85271254149416580e20592641c3f91bdd3206020886498ff0d0c0bf4c7398e637ec1f68e0c98fb070411e4c7b98e6335463cc3eb19b931ce1f983f91bd124c62b0855d126130ee1ac885712e230ea158c35b02e2160c19d82b10e8d30f611282231a31258661e896093630384689498f8c9e3aba2f8c98f136112ae2f884aa98e3181c43242b586ae0ad2637c35b1f8a1d1a636c35912e20b2416381bd10ad31ae2c0845898d33e3c1654c678b1a1e0c0c8429385263b524c9c58d1f1a06424c4c9890262264a632c711058d318e2b085630abe283a25ec5610abe270a1d5c4bd07551dd61ab8774942f15842b1855d142d31863d3848a98bf380470a83f319c531761bd87548dbf183436f42fb86f61ca417d4c599d4e064a62bc58d1f1a064a15cc6450ea90ab615c82ac98ab0a447804b578a4214945ab4c538b4206d24c7c98f04da25ea59fc5610abe2cfa628c15319c5313e1ac81710fe739b43f9833a989b037c6714c4b8bb6173c3894c498a422952623c58d06ce31162d38ea703290b7e1b182de988714845a44c4186da1b9a61fc363158530f6708896e96cf15842af855d16cd30ee0c680270a9203da61ccd3901be332a49dc2c90dd621b649d886c986f203c29d4c358a3614845c04c338a362d2a618cd391996036c68946d9802e1b62610c17318420682617c0650a15295e0968abd07c11fee52b87fa8f670dac3d94c278c0639ea612c6130e29308e18983150539077e30781de98430bc419d4a8f83a22a3a60cc57d099d0bc61788c18983f327468b815b19fd2f660078bd8983b003c00680d09837398c7974c1981e2305e379829c8fab0d743ea44678afa0d740538466982b01947564be582022f92609ceb7100d30462ce8fa085570cfc1554c0f870606ca606c04304752a360cb850c8fbf0d143a047b38f661f7c5464c0b8d1617fa546c28b06122a325cac60f041d2dbe0078f5e96d7029c0c647f58fea2dbc55a867917291fd65b586750fe92dae5b58ab097ef07445fb4c0986be0cea603c1d3047d2ffe2bc846117fe117a602c23b0cc2183c34a4c03810a10a2600c01f0032034a5ffc3b109050b8618482e097fb174438a4bfb8af2156c22184d48ddf1bbc38a47db868e04043ed84c297970d3c5e54bf9807a04625fbc0ab04752fd637a849905390bee14c82fa97e707ac1bb8e7697e3126c37b42dd85160c1c16e4bef85360cea5f6c01f002202c25f5c6ff0ace041430a4be780223d5a5f2c10514252f8e1a485c88213042473880e897c30c343e684c297bf0744055823e97bb02f42634a3386f628ca5edc03f04092f6600680d28dab)) (q (ReplayFast.packedGroup 6 0x24e4012839f073a1d6c10e8e051c4637cc68c8ce70c4600dc070888f1112226c79b858b10451d4e32b86a5804a178c2ea86e50eca1a722d8c913119219f448c457b8af6222c05e88b28af7031405f88828287159c24481050f5d00960128141813e24e205ac11f031900ce6ea8dc507d63722016c83d1b4100963c68143004a229401985150e9e00b42d8893918f21dac2bd857f0a7620c43d380b50d4a050424587ff0b551a9644f88d5020616aa0a0c27b114d02d645188c709162412016c01d002a008c7318171028202d4016414182e205020a1c8a50ea631ec01281430d4a06ca0a1c8a50bc6175434c803311c2050c49c48e1914a1d4c63d80251e091d4e2f185d5181e1a62321c58b0b450096012875b18e50876321894711c219e449041438b762ef20a0c01507420e7401180af08c1009666686a50066009429c86a502e215f4731859b0a6d00961aa817106ea050c19d87530046178c452821d034609643528033073e009400e83a30a66166c3a4851302820c4c40d475382e2331a0a1c033114a005401180b302e2178c2ee8025003a179c6118c470afa14a43258c7b1cc6050c14e87531d8a1b0a623c6a506ea00cc2f185dd073e00741d180230a66166c0d1874901a2144c36188791d59229645281710d4a311c66a8c58988f05c46238cc78afa31663a78e62988f311c2f186a500661754299859b198e00cc352835d0bc6177436181710a66166c62c4cd58b02120262cc3a304d239aa452c8ab006616f42f185dd0d8622940118015016206d410985e30baa0d4c12088ad8eb61a52452ccfb18b119c62d0876a8067027c66a81b519aa19c404f85e30bba337c01988a70d86229463d81ac914b027c49c88a50b16113c226857f115a391c740889e8067337c66a8671013e24e42f185dd006634f444d86c312523ef4470835319de31ec227844d1cd534f666f8cd519f715fc63d8cef813e06b266fc09f090219c266bc92d0b4d3356338809f090233363a7891c98f31d3c63c4cc791221a52338c39f073a104c3384cb58b3e31e6448876a988f0e841ce8581015a116a5dec5e30baa0e841ce8bbd08b61174607c57f0d2d2f162be8bc497a305646a94bcf868a17225d5c33f061a2f3240cc5631031280e2d08c0e92070e7c1ce89031f0e0fac497c3f319a5240e1cf839d1bce024470148fb8a3604b462b478d8eae1e342b0894a8f1b2f4463c878d02e216045018927117a38dc44c478d923e2f3c3c648f787ce23da3c6c78d124d23ce1bf8baa8f1b2f4463c817111f6280c731874f0b16252c45e8c470b4e02dc062883111e63914708878d11bd23ee63c857d0b162f442d38831107639143c085d50bce1c4c0b8894b125e0d1470880e911be23ec440890305221f2c4798365070e0c142604c9988720e1a630cc61106131ee0b98a0298f336c45e84c7391563166019894a98331a842374bd78ebe314a5e8c75f12212f3e2b0855f124124b62c5858d1169248e05f88069033168c40c8da0923b05c42c08e6292370e741d1857909a91a8e0ca86a311d302ec47448f989ce353a47bc53900a50fe61fc8c991999186e18683868c2b185443e83210c3523d61f3853891af0e741d18c18919f0d840c648b786b60b221fcccb507e60fe46e1489389ce366a448c1710b06398a440c34514cd2116148830f06de0be241ec8190a751ffe081891a8f2b201c74787a48ef304940a681a1016e038a04fc6a50ec2027c75e46a582e215dc74e467180a6245a321c643123a19f446b46438cea19dc46745fd8b2a142a217c3711e6102361bd8bd680a70e741cf808d049e014c371842e894f30dc43d442f873a0e7c046842f049f31cc1f883fb07ee37aa046c053011a1b8c12784a68bd3166c2ad424f873e0e7412781c987d20fbc66b405380a607222dbc03b1bd1129e1cf839d18f102361ce839f07ce17742ea808d18f61964677408d8baa17741f3839f011a0fa41fa865919bd02361f3839d19aa014c0468482849f33441fa8cde8393338c1cf839d1bde0fb470040398b1a0dac62c4033807200cc2de808d873e0e7475e85bf049d00ce04681c9006510be1f382298bba175432c41c98072014e253839f073a16da019c053011a00cc49c409187f222da019c39d0a7620c43d38e45085e10841808b3501b200cc04585fd0cde117474187ff0ef207240008bd111ea073c46785c1111d014e046803907ce17742ea839f073a379c669805307e637c432c85ad0dba37d46f989390a7620c43d383010116038404882291b72190c44445b799a6147e1f48cda894f0fdc744408d811a24e2232ce71084102e6663848a811b02e4232808d10621e9c180808b1c8a0364337842101f20e7459a86f914e624ba046c53b0a2a0234497446580720f9c23e43cf86da392a05cc039079e147c62d853a807300e405c8938879f042444940b98b7a16dc2f480b9094e3a742df8c74817300540bc8023122e23e405880b9123622441e7809508f22f3c74e43cf91222f2c49643938cae104205cc917017214b470640fd85220c3c23240b9807224e2046c39d07463a847588cfa807315bc3ca8d3d123e17a448b8393073a20bc4188e8f0f4e3914759842106022cd406c80f90116211437c866f0fee1ffc539845d110211d44968891124616e4338808d0b16235401c86fb0b6a) (q (ReplayFast.packedGroup 6 0x2246448832117d522d62c68f0c91671584522405186c60142455c173115501461a1805091631abc44a47e78a421f9a455c3811cd91abe004890d04f2236a010c4fd0a6d006e2c188ce80130e2c004401388ea1aba004c38f0382070c19d8013003600840b880af0011147e0e081c306a6147a453c69518f9229609782e0913715a41b1889a91470a2c5f54891912203a244fccab1ad60fb46b3489b868e2f82448c87d0f02008a442c17106c239b2170c28b05c11da61bb821304ce05c41ae833b052e0a6402980a1014e009a30dc1d104090eae35e8754871b07ac77540dd81ba328c0708cf88597393c4bd89830cea261a115c4810906102c230420784560d4419b82071b390aee2a985570a1216f404c422b86e239541158396846f08dc65b8d8102b2354211bc2371956054c6af4237829e0534664422b91320dc41a88e6d040e08dc165860b04561a041ff422b86e20d441038899046e0b2c3a282130f0e182c15d85a10b6608ac460838d01561c4c24f80411122087c34a85d90cc6151435883e71ea2065c0ce84810756186c000816f1ace0534669461b8b4212040008d931b0235447d38d8c845708dc165860b0e8a39b446086610da608ac34a8645015a06b22d9c2670b66098215dc899040e0aec30d82371369186e1b883971ca90aee1b88e55072e22641b88213040e230411b82cb0c160aec0558687071a393430d42bb840e226411b82cb0c161be4337876901160dc410988c10d2a19841c680a705761d8400342bb8ec2275415d89588ed32264045837104260d443c38e6d11821d943b4847b09ea001c7ae838d014e02ac5b0888513aa256437c866f057522661098e6491233d740308228840f084c1a88371040e212428fc0570675081e1098207049f073c71e41c9849e317c28f81c919a1081e10386030a89081e1b8805704260d443c3803d11820e3411b86610c3613243168206911f0e843ff862d082122361338ba30c89222e00b800d0161222634985fe8f2b1e5417344718b1e0f34238488384363692439c6051d19059e038816690af146c2d24825893204d428647cd8e5a1c9c1d043fd8a360ff211ac58d118508be2ae887301d1014e10982611cd6014c11d41e9867e15bc5f040e78f4e39142108e5d0e7d01463e688ee805f00bc02880e703d1036e11782350675032631786f30741027603b80db013a0322402c06307bd1ffe330863707411fce721831903611f9e2ae85a48f770ed4054845a87a316541e847af80821b7c1e486110e8d141633180810851005600a85048573005415c478d802a31b23bac0150ee91dee00a8c6e8ea700544b846b7802a30ea352c0150fe51a8e00a8c4e8d33005442b4133802a04ca324c0150c91191600a88048c4b005435b461b802a1f9a2f5c0150f75179e00a88248bc7005432245dd802a37021c6c01507190ffe00a83fe8b6700542d945d5802a36d227ac01509e916c600a8fda8af700547e24567802a3a922a3c0151e9d132600a8f408747005478443a1802a17aa013c015004d0e7e76085d908510e762b387ae872703ac3bd42fb805639ea0f2c4910a4e13320dbc18d099e1344020861108860f120bdc10302f5050600a8241047a01f475d409f86ea2e92039c33506560b12029c0150c1e16ca027c01503ca0022018c031009e01ca012c0111f05007600a82fb0c9100560a080251156005428a801d178a3ada00ec0150a2a007475b811511ad007600a85d50bce24cc38a859b1121005600a8911004a16844558899003a22f41b384c9124d00962d080151d51008e19f861a803b24e43c68cb5002b226404f8939003a1d6c4a58561002900763ad81a318e500560298015013e24e4012801d004603444968f5d072606dc45c8277116506de2d3882f1c820e7c1d186a318ce0db41b5812511c6131c475859b036d0e4e2bd88e9116905a61b78168869b0c3c775422986e239da10ec12b007100563ad801518e505a61878fe6802b1d6c04f821d02d2005447b891708ea249c44c88df123e17144a5421d8346237c04f893902d224c466b88311c8a087444d827d128d087673f894282d305a404f8939002a1e3424041698eb6014c0d1857d013e24e42f185d507420e7434b84610302246c46b86f90a2a08a47e7853b105e20c47208e4502d20d342b0821d0e7e22c4469831909910d3645f892917ba24d2114c015013e120a10ec57d07420e741d18561069a347c3a086f90cde189426a41699112226c2b08d1e806f0e44107401591be00dc1d0839d002a116c2c0857f18e5005610e822912860e4c28a80370eca0e841ce8015004602bc635866f013e24e44a58561069a05a429d4393873e0e741c94229806e1b14114891d177908a601b86c5073a0e842a384590bc617543ad8696843b245c02985dd0baa196448140c3869623ba029c09f0f1a24e201bc05301860e7c702839d1be600dc67383ed0439030e11485e30baa030a114c5e30baa08a434e87650d3108a60298037073e0e747028df31c3e0fac10ec9131192005401180b31ee62232029c03700a608743b289030ffd087602986a50439014e01b809f127208a43b285b100a614543a94229806e08a23ffc8c9122619e448a47539296247c46f8eb9104500de01b839d073e104a01bc015004602cc28a85e30baa1d4c34c83e7013e) (ReplayFast.packedGroup 6 0x9fc5c74a1996961d8410e447b86fa05cc3458357042611ec7d7878701562b4a094c12901c50da634580ad10a1087650c821d06d22cac4e8827915c62abc1ae8b7784260df40b9859f07561af441c833b1cee1bcc177873495c727441398ae296570da456fcb8f04fe27424a3c58b16ed0da64a38b4a85c30da41704ad984260d741be817308f61e1c0ec8ad389ea23044464a598a8a1e24188882893c702b44f14a4581160e942194a19928e06d24b8c5b10cb5251e5c6821d172225c40d189d1143229141a98bc71062251a522cb771f7a2aba4b8cb91043a068c4b849d5883a11ba4b8c75f143227445bb890310621e9c7228301089210843a18b3501b2022c07c86f90cde275456f897115a527564e889031062391406c866f0f4e0c040458743089227543538b8e93ab274405f8903105e3a3c2c5846f083a2e045ff8b68936b1e9c722830108422cd406c808b01f21be4337897194e62ffc4acc3b10a6e32424a5c3491ca5252612680e2843b08740d940cf8616033a10ecb8d12922e4452c858d0ac20dc410e83910b4e20bc7208b2b10bf07ac04680b710bd25264e88b9114b20f3c571494792062dda4a0c567111d24fe2c986a7018a304c6aa47b38f663c32163c357039e0a44163493786a6315418785b103b6204a496c68f0bad051e0788146838703c421781c3028f01940a3492986da0314721488984262222492cc61094524560c781ac91e318ec478490f8d32250a480c497038119361a18a6687330e643268179125919363ad8949073224a42b1816b0e6e24942c5864d1062169a478ce9f07ca237603182ae8e530dec3948754824f125c09348bb8cb612442cf82af127e1432454c73107550e6648a8399126d224618688908acb167428881a087330e64454442d86c21594216894b0035225e05180a9004d1e7e302860311b510e65b1845a87330e644a343b78afa04ec28883a1076d0e661cc88bb112e068c4878439128209e446e879f0fe2203c4ac479f84e6220447887af120118561a285610c2a22ca21cc739122a1b143b5439b9c7210e444043998b1a1cdc2b0816d07320e6c3cf882f12b3240c492493987ae243249ac57d092224d22b2c0450aca34bc46d4701892215f449c870f17760454325870109a9252e36f88da928f25243ab89410eb6243c13f88969287166c24883810a22196c0d08c11127f144c29481ba9273160c248870f022a24d629484d092670eac3b54931893204d40858e66925b24540da47af8d7a2fca141c3610b061ebc00d804505060f2430688da9253245449b49198202227a48ac9151231249e21181c0924304fc17f491f91fe1962475c59511d524563ae8915112d24761ee83df0b9e00341e2491b8e3a13a21dbc3b71f9d18ce09e8731182114fe1d8853f0df21f5c5b1866f0c663c3a48cc761121d245e1a288d0922b09fc4a049138cea0362486c59d1851233e1a88f44917322e405f80bb149d22e656c80bd14690b6e16d802e916f0604606811e9163074c329820e9157175c15c48a78baa068203fc65b0bae01fa44ec7d50851223e1098329052e08f4735803f004d22162be83a109a91dce14888b68e471dcc512464d87320e6c3c7453f8af2221c59a80f910f61c8c326439d8a4203a41ce887b0a7e203c3f3482d86120c2c57e47ff96222e0c37f8b968f9b097c03e889c837f00ec0df477b8722081a3b4c4e109ba35fa35bcd7f1b1613746c1460b8c16198c0e040098012233a357c0090ffd1a6600487cc8c930024447464580121da20a0c00902810076004801c802b002400a42b980120ae231ac0090ef5180600486b68bcb002460d45e380121a62099c0090265177600486348baf002432445d5801219122d8c0090bc515ee00485dc84d7002413543ff80120ffa2b3c0090ba913d600484f48a2300242d843a3801215ea1d0c0090acd0e26004882c850300241d141c180120e82013c009004d06fe14086011f49016602c8fd8837b107c4654009916222140de8009036906f60de81c111620d7411d8c7d00121abc1c486dd0a220e4445581b2801306fc0de800904090e262f285d706ba02b44534009917224341c480089223127413449058b1a391a481c5611c7123de1ab8c5491d71244293850c91d3074c29747db86121f6a471c57f0e8d0bce17982ed0675238631c825f044d237e14b8de487a73c9c1e948db86c2322246bc011001a051a45ec8bd1b4123566b0814d199521e61bd8b9e802715e400947bb8b021eea0bdc56902f514c60b9853083870cbc43c40c983860322368c6d1184d0f4629383d0904b167441243ab86fe0eaa1a6c36f069907962b881e4872700f41c948778afe21da0e6c6010399179e3028f768a0b0cc42f34445888a1412313c6870c4d09ae0b9826a87ff11ec1ff46358c7a18d2134c17104d10b7619f82dc91a7180c5ca48cb8b1e232a1c2c6030709233e2cd8eff11061f32267c495099d23261098c0a912b32642d2488586a6015c0e081c306ea0cea357c6af1129147e1bf833a8013147c00446af8d5e0d7c455875911920dd444248c98d5e0d7c45588c8910b22140d648c98eb206ca1a3c34705cd231e15f8316918703146a148bf8dfa1bec2e648bd8f4e20c41fe48b98eba24fc13f8894871b0c441c642c7858e3ac41624307860e18761a2861d0e7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16840d981fd039a1d5c02c86b918850736498859b039a029c60688a6839b0d740b8838104261e1c2988583003620b42ac892d0cb501662d081fd0eae042c2408059060a0e5c00d811103990e5e606820b830208da0e6c1fd0b42042c3ab848100b20c1439e882912620e042c1835d02e2006c416865b039a04ec2a382b30486002c10541cd855e07346288d92839b0a0c2d0889d0a71016629d88330f4620d43ce873d10520a0c1c0829f0b36087c1cb8def1b7e073c00081cd0f6e035c02c808b181a06046c987791ad901662c1835d02e2006c07c882d02c6016470e4397850624c41c085830b3605c42d0853911ea30340c08b4b07ae08dc20a879f0ca20ac42ad84970eea2b8c1cb42b1814211142148217056123d629d88330f46006c44e80f9127a0aba44ec17106ba160c1c0801b105a196c2cd8667075a156c24b84150f3e002c31685590ee9199e3338c02905b1c9c3968ae30c6a1564472410b92620e042c1859b06ba02b43ea8693104e228460d8c610e1a0abc10b810b0d32328a0fec5a103fa06ca16fc2df105921be2cd8171092215f42ad84670ed629d4042819712862434396806318fa3b020fec35d0b3607f41c0889d02e212442be855b08ce16843b588f514ea02144a184290e6217444728f771c5a24d44374a758da60e041ae82af0aca303410a824093c70d742488171181e300404281970a26305c472842891eb07f444e81710b3612442be855b08ce309c21289430e621a6418b88b0905b20b458d489d82e2166c248857d0ab6119c1ae85a10bbe20fc32581b301420e0449c889d0a5211143c4c5d111ca0f1415a84d483fb16840d986710da607f4621878916ce14542cd835d02e22dd42c58e39105e3a3c47a82131cd623cc0538c0d016e17540c4849915ca142c20e8dae91eb09cc2908ae08f1319c446487d50b4206cc38d84d717520abc0cc804313c51c6e3458a748d7309fc35ac27315d50b7e41682de83fb16840d98789198e07f441683050b360d742d0876b0da60b7c51987310daa04f466642df861a2bc20fec78904fe331c34f83810b3616843b586d305be0b4451987310daa04f435a86b90db61b5c35e8c0103fa37746ed8dd31baa23d438d42df8b421e243b5859b05be0eac29d827310761e0466842df998e1e241c0835d02e21c7429d882f10761f743c082730e9233441098e770676078414482df164e2c845788ba516653346561888115d9333645782ff066a1f3412041fd86ba07f45a5826908d2125c0e981c083fb08fc12081fd1b652ea632d86db0b360eac2c080ad0faa2ea426b8135055d331e663873d0f1219c456c827306162b0a663c7890e7a19c43698a7515b22d9c139872315da2b0c37c861c8e7b0d7439e47898f122bf45a9839d169132d60a68d96994b2bf45a986ff16911e26652853b105e3a3c33886d315b2166c59e8acd168a162c05f88070d4228cc32d88290e4621cc3c446d38d021a2434c86d30cb532962d080ad0ed61a2c5124ca38a26143c7e98555081132665a5801a927315f4498883f0c96303449c8b4a992322044d54c8993b61bfc4d24c7d8b3a018c0cb84670afa14a46078fa10196229c1d0893118f73f3c7ba893498f330340d94c738a422732637c6570f11156619a855898db22c40e04c6b8d221a1c0e04c139826009a633c5610aba273a22dc1970365042e3ea810b11420d740b8845a98c31a4c4138eb50485116e031845b0a8e1e1a22dc8a10faa02b42c0835d02e2018c2f18547084a0acc121868b0d221a1c0e083d505d3120c22d82e908bd3166436893b092e144a38bc5510cd918361e48d7b0c0e183438b492f87aa194420840919f0e02444978de6989f04ec2888547011130360508c0c9273124449c8ca4816b152424c80b498133ba420b48a786fa229a5d4c35d031a047c0218bbd09ae03721cec105073906661ae8171026a04ec0cc82f11751136e2c1835d02e23024121829d0d0a125c26d439f873e156a26bcb9f1802135a623c00f023d30ee21e80dc984f3f943134c23877637ea60dc13b032e1444609c5471cad0f6e41387d50b0216740b8849108ce13142ad8425084614441d0828107b62432607c57d092205c403180d3010a156a606c0a70a21302e09a835d0a22047c050818d0a960222547c213151d2fae7d181bb1ced2f8608f80270142006a26bc4d7023d2f1600f849909b52a3e1ae8a8e969702845a54b758a422dd25dec2130475230e4cc896d13ae230c4e34bbb87ae104a5d4c54706752e962c5822e97470f5c28542d7847608fc30182d691470c244514b9f8032003408f4b9595a61d6c45f4b9182e2084c45b80ed181121260b885e3109208546044b8f986a2e325c0c473076214b42094147828e0982569cad30eae22fa5a5c0a7004d2cae1578bb702652b4e4e88ad3169507661bf821302e230241af81d9072e23043c3868f0bae2232571c68f0d0a070239ec1730622073c1488c5500e61cf443182150216009a56fc58b017e1a9c40348d186ee3892152c345054a2342379c2ef0de62ea2405c34f0ade19d440585c8943315842d38e871c2126263d389888f0716343c182348faf11cc29687d68fc301c4071467f8cfe1f8245fc21d0eba28621ccc399117d1dde1cc87768fc30e643f047cf87321f3a2e6c3990b99286656f8a1895a7) (ReplayFast.packedGroup 6 0x387c3658e2292731b243668e20926b06b41c58908925b05d476148f581ba02ac05288a9835a0e2c2b24325864a08fa409c1cf1026399244ec1ad032e3042439c15b084f037c6914089842e009c213808890df082c06e48619ada338c0a68d9290930564692460f8482183c11d482d9dde31aa3cfcbf5067502260138b4b01111e4624b8bf511ca07023c4c1370a8e0bca3b7c0bf01762942391c3fb07ea334a38ccc5b0fcd046e08d82368e0309940ff86e48bdf15242f746d3827e04dc0ed46c7842e0702323c63b0c5e106228fc7490a3d18d63888c228c67124428480671f4118ae635876e8bef15fc31a451f8c4e1a62236c58b083e11b2235c5d70011116e09c8eb1175d11362cd88a8885b0ef4055845c87b71cc436343978c121962181c4f90c650bee59e809514010af601f8f5681d309cc0748abe856b2d54503834716010ac664489cc845705d45724221889a156a019c03318a5076e60980a5004d07361108957020226820ccc58d0b1625a204dc21704810166109851e806716840d980330b42026c0b8859b092215f42ad846706ba0e0436980590bbe20fc3258939014214a43c4842880b3026c2d0803300b21cc42cd83810da61d5c0b884910afa156c2338a7510de0c5c2948199184e22c434c419986ba278c333847d0426098c37281ff047901662cd8171092215f42ad84671286021453a40338b4206cc2d0809b00660164380876a80b31cc41ae859b02e212442be855b08ce16840cc876b062e0abc1ed8303090208da019c3810b42026c0b8859b092215f42ad846700b20d744a188bb0cb6005c00f8215014210942138125113a04f419d864b05be0c5c2e588e70bb61b0c123803307ce0c5c16f85a1090226dc4d289ab05ba37746888cc90c520bea019c5a109023b041e285ad006626e204dc5a1013606ca085c6570e921b9204dc10b039a026c2d085390e7a2b644148c6e8137042c04d81cd04561c9c56c86d3055e1d5c1ae85a10e921c6c158871310e618440ed8f5b00c6105c23e86e485631b4c391428397b21834209422b95b2196c36b8a58839b016408587570223276c4e6839d1349042e2d081b30136166c0b885a107020abc085848102220734050818103121dac11587270e5a13bc571855b11b610a415e82b1046d08ae2d0809b055e042c08881cd0ed60a0c0c480a70a7212041c0859b06ba05c432d876d075a2b9445384150c5a002c36188db0d0a0ad447241cd8b42026c157810b022214e41c0835d02e219c42c18283003608ac0e6882d0cb507360e6801b0b061684240838106ba05c433383ad082a18b400585591c650956472869882171f543b5810b1112135a088c5a101360444396872700b231cc2cd81710902095405080a7031219c4141874915c6236c1cb802712621a145e24397855e018c03084130d6237bc7008dbf1c2a385c62f8d9319c63db42fc862b038e191a12ac5a101360444157838106ba05c447a81850ed620b4115c39709ad04462cd835d0d8e143c28688250ed60f541eb849716962b8c115801a813701642d0809b18e606cc1ae8135181a04ec36981110457090411f80430a8d0446369813d181a1f5444e85490f822894088853909fa13ec32d86db0dae321c11f4111827a0b7c18b813b0222141c6e58d390e92377c23589c682231b4c2cd865b0a121b6c36b87f9047e35ec20d409b8b4206cc2cd81710b420e0409a8c0d027624b404d84fd09e2196c3b5858300063f94424811f001e10a444488270e321b0a04dc92d027604f4606813507020164639835d02e2168426c809b04aa08ac393872d085a04442a382b304862b8c3b5442d86ba05c47168c0911ca1a643cf876a845704f460681350702166c1ae81710cb617dc2848549092e116c6278111008a239c60484130bae002c1154255826a166c0b885010a0e0f5432d876b0b06156c7f286c31112073462384288137063c0bc85a1043e120c68b845b19c61dac0158d3f009a10b403b8def01361e447928853018e091c4148dbf04aa38643fc8e0107da2182496cc0d11eb168400d876a91cf173c2e985d1053a3c6a44ec35d18f2063238fc58d18891b1e28786338cb606ec15744db99ca33a43638ce683fb1afc31286c10d1e18d202cc5a1036607f402c83db0e021d5c2d0848109b6145431982df062e1c7c60681811b0205446af471f87b605c42cd85830922156c380835d00363444181871e89b707f43ab805907b6168424083810b36124438084670a7620d43ce84db01160284606818104d2159451980b705be0c5c07188e71b01136e1ed81710b36160c248855b0e020d7400d83030daa0b7c18b88ec86070e042cd8197010a199c45d8429146638b447240598b4206cc1c081fd00b21a142c1859b02e20c0c1098889178a136a181c303188607f43ab86b886070e040fe80590d0a160c2cd8171113a2f14181821309b723d415786d518163034007801b0086136a47ac0cd072e3262342c685057a236a1cbc38106ba2e42181c53b10661e8c02c81fd06060abc36a8125181a006c07c82df02c50c0e2d081fd0eae016444e848105060e042cd835d09ae2f640cb8c0100362f841cb806100c60c5c519873106063f4c19a84150406002c11e489d8eae02b43ea8889104e135c38c82bd055e1b5436182df062e196c27e8c3080b3)) (q (ReplayFast.packedGroup 6 0x15c1b88391040e1e7c3af85a10902166c7ae842f0cca06847d1808b079204d45d485850976239c28a8659056a14ea14cc29903f22502283c36b0e3d13de3138699013d13b63018bd287ab0f54317850e844f0cd407b854680d7089c03544b38b3628ca200c0df1a890f262ce88130ab6003c01f8445149a10a2141cd3701be3322001c0330b42255c00182830ebe0f2406a83db89220d4c2ce81a3032e0f6c2948139113a142c375863b18022f640318c6b17210f6e110873109663f4a1e4c0d505f30264248838b06a616740d18197079214a4285889d00c630045ec8b910a8e3d5c11d8e6501b6046472f8c1709a6100417c43c9832e167411083958e6222ea17cc19707160d4c01b820d03a607cc17e82ef1175088630d82211fa50a0e001803312ae1684141875f045f0354117835318020bd609e859d14661cc445782ff066a01844708140845f0354117885d01320e2c1a982f509ee16741c5835310520aec10286510caa073c28f8af085eb1674414820d040a194432a81cf0f22147c286422f8a7208ba141c0330ebe168417a80030066255c17c80d501320e2c1a9859d034604f42408bd91eae0a0c1ca86510caa0bf4120800b14650e565ec8c0107160d4c512839501a6151c27683d5010a0504777855b15c61612141cbd918021204141860d00c6106c2a3865502823bbc3578a3285f3000c06a803312ae0bd41c2800310ba16840d1848105f10c9619281cf0f22144c60b825485eb000c4ab80330b42026417a83c901aa22c41a983db17b20e2c0d18f571802141c512820d0a8e07cc0a08eef0acd141e36e864f05fa09021edc05f032e3c5447e82f30dba08321e4c03305ea1684001895710ba24d406a81a308fa0be6600811a85eb168429c800312ae00cc1178ecd05ea0f6c0d642f583460352117c61b10ba143c110c2f5041a18bc1cb409b86a60f54283809f115a01ae04d86c2800700cc1c589570b4201ac00186d508061a2c4588bdf0da61a1439982fd0bfe06b2001c06b0b4200cc4ab80030ebe12441c583531152037402b84830a5204e41d88bad050a2394110828107aa194420b422180ae03742cd8b01044208340e784050bce1422035c00300660e2c4ab83530b421bbc1178765116201ac2948657006e08340e881f303e2013c3c482f90dc21b6c17e8eef05de1c5c0e042f98b420f22035c06b08fa0372035c93d05f2237c0f882ff09f201aa17cc8b105f207cc7d18c290a1e154c39586c705dd0be6458877f05fe083410285ad05f23ddc36e882b045a03245b1866c845f21bc240822f01b921be242886f01b924f609f88de90df166c51988df03e216b2377c0030066255c2d0886f0ebe0e141c58353090203747aa875b042314a4248859b160208341028655039e08b419d86ef127a30a47d082111c5a134a49ec49107260bc426982110a1121be019875f10dd24d600681d1006e263c102486f80660e2c4ab85a1090a02d443748138b3a281c2ad40b58b361dc410688ff072d000e05a8a05000600cc1c58957164e11d4201c59b14661cc420186d30d09100e0e88bdf1c9a089a1c2c00d03a224f205aca0500062c9c4ab80330b4202d4201840f11520e2c5aa82ba816b16840198a0500062c9c4ab875b115202641c5859b16aa24d405a81cf102615141c28221092e1c4a05ac7d50b360e2c1a98b9f127a21040e881d3041a02d428f8ec90a112d565aa81ad026a23d40078c1a96ab068c3ea8f851d563dac0328d76964f281401985a1115214e45ab8c9485fb0cd410b82fd0e560702502c0330ebe16842408002927b00dc10286511d5d23d60c48564800700cc2d088f500051a1617f82fd052e07c40ed42bb8b360e2c1a98037041a15140e988410a3e07d415d8af08c37219c5d244f7880e321215ac091106213c43d382b489e31e9c1808a0489673e8c5d243c991be0372001c3c90b4214e406e8003045f237c0f8813f07ae01aa001c0dd0b42255c0198003041624d2001c5a10066255c1e4809901ba000c0d684f109ee1d6c1174395990e00da117c4b3031320a430d400389ee14541c581a30312000c0508353045e11142148217072a1a12117c12506a61eac0328205039e08ba3d5cead10820cec1168204845f2d9c49e87ab164e08bc5aa43c98066168447a83c8915302ac4544ba998421e7c28443c9975203745de84130832010432a83c8977b03742d083d7177a237e36a81ad1696060409bc13711bd2ef61eb83d50b42026401980dd0716255c1a98867041a081432a81cf03a208b43c8833b177a21be4378934977b00cc2d085031d5a068c3ad84b29153029405688a891eb037405688f497532d5c6264ba5872e18c410648ad91a619844564397841a0e5c10245ad841a081430485ac9723151c0a04b55966637345304b27957e3104520493d927a310452a416f87ee05ba259c58501623d542594b018b3621044338c2e857b3a0415e823c95e31e442894ae5803e0044600856495b3338c0708d1695830cec3cf8c170a1929d62ab879094633fbc2844a2580c20832503c565010203724f1ce7304260834107825f03de0744446862717de07024d0c92d046d088611f8c3b044125a60cb81ac92af0e44019493d946200e4560405384262ef40298e5703a22fbc013466586e2084c1a98e810c1e199434a49399272) (ReplayFast.packedGroup 6 0xe1429d85210512271413c8a9e870b20c47228e1104e625f217cc2f9068a0d04139898686e70d5c03543259102298a17ecaa316fe02e450842f986ca157c2c585a7105e20ec1368e8f0f020a641c3830b15010bd65a28b3d05b60bd4144c21105110bd659f858b1886168c4178e8f05120a662ce8a330daa1a8414c42db98a60d842ce817300060a2451982110daa2f642798f6518aa135c00d42bb82062bda14cc0b70c890a2614c80030512052214cc00305760b6c3ab8b3f053238e441887e3167a2a2c137863f159d0b6e16d8acb04fa299216dc27704de2a2214cc299158d0a264db85f10abe0a242c585a710761e043ab82db04da28644cd42db930e22044ba42d784de2a2a15dc27904e629ba14cc26f15090a264c8826d12f909562c58a18848b1db432d41f78bc6006a0f9ce6f0d7209dc5664111842607da001c0330ebe000a027c79f0bd1000e019804f0ef607cc019804f0b42166c51987310d8212ec0f980330eb6000c02781110422066425e85a7105e39044b6822f86e20e4442f4211827a0e520f9c21103e60444019804f0b4215e42488353072202640d680590bd21f5421285cb050a0e842ed813903da0e5a108c033009e07cc2d081110eb6166c2488353013206b402c857d072617a47798667182e027a0f9c1110066013c0f9857902e6124410983530bd210940fac55317ee250a0f9c033009e000c2d084810222068c6de81f30a2a14ec418839102e60d4c02c81f50a521d6c1098839034605cc1b883530e9222ec09a87c109f6239c33286590116084427889ba83e712040f9839102e60d4c02c81f59eba027c3e083c883e705cc1a9805905121d6c0d183710e921afc41288e70d2a14bc0e289ab12ba1f6c4d241118066013c3bd800300661d6c088411b8e7e26b2027c0330ebe013a035ce4500d5026e3188508811326a46e6896a80d7324c4c4404f80d6013c01985a101aa0e441ed822e80d7013c035811b006501ae027809b006601ac1c5839110ce0d4c2cd877110820aec0fa865503fe022427b406b809e026c01985a10722081410681d30ca20d4c035409b809e00cc04d811b86260dbc20140b59272275a04dc0330716255c17a8867009e16842cd877110820aec0fa8659115213b2035c51f013e22a4035404f8236035401983530136046c2d080b503e6013c25980898c1a1b0a027c1f103e60d4c189836f03a60744027878905fa161419d81c1052e02240d6421185f200da05ac03306a6026c189811b0b42081410681d3016a19442cd8a330e6201ac49e82fe816b00cc1a980030b42121473a881b05fe24f4120800b1185026e08d80d5016a026c2d0809900660e2c433848106a6166c3ad88410ee2005c00c81f50422074c0ff8325045a0a62108c0330eb6166c08d85a1035a02641c5895706a6083c16b865505a608441228c6918b1026e05a8957041a194410281cf03a6046c04d85a1035a09162d0809900660d4c1c58a750006166c3ad8255013e1c9c122865f02210956134806a848b0bc412a409b80660e2c2d0811b035a00cc4ab8205016a0f5c027820d080e0d4c0e98651039e29d40e885a10902046c2cd809b0a1a1a6410b89a10111026e2cd83d706a61eac04d40b58b42120417a85a10066255c04c80b50716219c1a9859b0eb621047e9801703ea1c9c12281ff05b60b5a122c01907160d4c01b854503a6305c4728244816b0e2c05a42f99056024217ac9570066083410281d31cea16b404f42db85a608da110c62905b5046e019835306e61a1408d831315ca0bd208dc5a100661674342895706e6065c11081a305f21204572811a84430e14110468580661a1436a839106a620a46bb837302e60cec2ce81a1026a1b54610829d051a027a342c03306e60e4410a86d511e919b667b80e11941198e3b78adb017a28da322c58b100d18be32981c08c37359c0a68d8c8a8b0c542a2460d842e212a2c2c36f1ddd0a6620a84190a521f1a0fbc1f70532013c19d454784262fdc1098e7303da175c5f781da885f166c3a48512857b10bc0fb8644856b28947a8405384260d4c15e40038066000c2d0859b056a014c51987310d8212ee1b8821306a60e4404c84bb1dde06b463585fe80a70ad4019800306e2084c1a985a10722026410380590f3e014c0d685810faa17a4142892d1c5a22dc212809f02720e840f685ac80a700cc1a985a10132000c10983710722081c3cf82b50b36014c0cb8547013e154e739851e8a8f166c3a485130a1a2fac20389e280a70dc41a98f5d1152068409d8052856b00cc2cd800306e2084c1a985a100ae016415a8a330e623bbc14b85d70c1e0e4425d81ad169607dc49044bb8daa04f412f82fe856b00cc1a9800300ae01643ad875f0b360dc410985a10722081c3cf82b5035a0e4c779829d182e174c2f0809f0d2a09a474043939eba09a433242b580660d4c001805704260dc41c882070f3e01643af85a109021d6c0d182b50726032c0cb84bb0a5216142f484290bc2198c14e8be71d0112ee1a9805704260dc4103879f00b2166c1e4850c8727084c0d1835306e2081c3cf859b1eba19940d0876d072617a42c28529050631340af815d19550ad6019800306a6015c1b88391040e01643af85a10902166c15a8beb032e3f4c1e4ce2d046d0ad6019875b0346000c109883906a6))) (q (q (ReplayFast.packedGroup 6 0xe2c28d85890b4620bc72084c702622f7405b8665057a022c5988163079106be3af838b0abe146c2c485a3105e3a3c72081af14a228dc56f8a5c835f164426380bd15b5058e2af851b0b12168c4188e450fc62f8c7298675063210dc47d8a3a80d701ac4db409d824a139415780b708d901ae035809d0eb6068c31f851b0b121d7c2af85a5106239143d38463129a0bf44c3409d80d618fc3ad855f0a3616242d288311c8a25843af855f0a3616242d288311c8a23ec18c82cb0e82276a044c0f9022604340b18125114d01ae0358089013a26da0c4c35716ee167c1c0816301f2296447f86dd0dae17cc765865a813b00cc04e81a30abe274428d85890b4a20bc72081890ef6258a0c4c2f912d902763bd875b00661d7c77e8357062a073c0c48f5911a61a544568bb30cb502264db806b013a18fc0d7875b0346146c2af875f0112157c2c4851b0b4a20c4722848b12ca2f8c4b7448b8a3616242af88fb1b9a0c6472989ac835f18fc28d858906a61d7c3ad855f0b4a122c418409d80661a2c35d89d080d7168425d829100d602743e5853102e206ba035c9b7097618fc3af806b02d21be40d1875b0abe146c2c485a510623914363896b0f7225ba0b4c37b06ae0a440b8833b042a23941878863126e1e340b480651dd501ae25d863f0eb60c3c4ae855f0a3616242d2883106ae01ac4ed46c78b12157c47d82f90632266c7298996898727b472989e88977157c01986c7098626dc15e89d1016e162428d85a5105e390426384ba8d1700cc34589d08d77157c0d186ba8d8f130c4db855f034600cc4e886bb92da1abe17c89988987157c01989d10b12146c2d288310f4e1a2c4a984c313391a2e3ad855f0b12146c2d288311c8a1e9c3458951134e244c3af89a28d1736844ae407982d61224477817b020601e2342c57d031a291426a467d8a36225233cc2910622073c1628a990981198654785d5033d197e0b887cb0e7a28da324ce53154918fe01989d0888f0a441888ad70266111a306ca8b10462d4a2a9c5531dde1a242b384f51099154e109837906ba05c4735823d0142044419d8261019a223a25ec0b7057901e6257831f00f10976082825c8977068c4b644a38e1e1dca245c48b12b6257c4a58950891720645e389a6889b00cc5ca42f986da23ea019c03305f2000c1dcc9c104f22a6a1cdc44d0ed5033e1b380ce85f30be40198b3c868724b408c42f98686068c019875f16e2000c17c8b5f0b162a6c7dd838d09790d0e0198a4b00661d7c5b8858d06850be64de82f909750d0e0018a9b1c8e3a4204bca0d09862c0a019c033012e0d0c13c827b13ad0d0e01980970006122c13f8ab685330ee432a8416812f00cc2af82990eb60d0c4db8097168a162c25188310fc610dc33c8b5086871d6c2a94299853200cc1a185a115750a6600180330b4206d43ad80b98172279414c858b094620c43d38e4515720bf6489874313050a664be8aa517962a8205cc2fd0b16286405c8a22806700cc3ab844d05320e6c12ac27913b609544e3439b8006157c5518ab907362a0214cc75f0c1a26dc04b8299102118363af85528be30c2c4d5455986de095c42245418cce1504214455380062a2a2a5c30b13f10f6e35084b2872b1aec5d043438b4206cc1ca83430eb60f6c04b829914c10f6e0018343145d0e564b683438b4206cc2a5800307b609f4001854b07b616342af85a7105e3a3c2a9875b0b1a157c2d3882f1c823c341ca8a83068602f453f455389661a842a98aa287b71d7c2af858d0b4e20bc74783db09661d6c3508553154228645be4553817a19122a5c5a1036616342458a190eb6276a2a2caa50cea2a822a0c21b04c513ee58a8e1114f513de1d0818c87b720bc72083da8173249455c409d861e081a019c09d15aa02e404e80330eb6129e2b08b728807129c73f40b98066027405c84bb04de100a25ec75b141d100e00184bc817300cc04e80030172100c27b81a3000613ec17c826f15350be617c838d137d13ee5ae89bd152a16e450444f79492259c13e8a28897b1d6c54e44bb8eb6270a05cc09d06da1c7c3c180c51379027604e84bb097a02e404b8aed0533157c14c40b9897a12ec001809d006602e44cd44bd8976000c53744bb8066027420184bb04de12f2278c271173112f625d80031572157c3c184bd034628ba26bc521155512f64f28bcb156d12ee001848b13b602e650c858d12da068c05c448b80062612242caed1c2229ba231c53b10621e9c245882312bd100e3af8032817326144ed80b912b90fce52f8e1114590f6e7868b3087933734591424d96fa3844550424b849a092c6984303860610a20eec711022e07721cac6750cf22a0a181c66b067502763ad8032805700ac04e41b78aaa06da160c4fb06050ace16082b287270d5c2ac438d8b16391a1b7c36f119d050e28c814285db0bb460a438b80062e520cfc213033d0e161bb838c868716343f943418cc219220dbc54b036d097628d825c838f0fcc0e3432586fa223217cc00312f50bd62b0834511290b6e2b18343112900ce0198f0685332864708867d0a82118a144c521142900ce1448ad505120bd4019826d15350a2601982f505b60a2414c8a6904f2264214cc55f0b16169c417883b1d1e1e0414c82f914320c9217cca71158a0d04533428980660bd416d82f916fe) (ReplayFast.packedGroup 6 0x16840f9876a84a707f45b841f3967a07cc59e809d077107ce4e0827315a903f603c81a3012d01e6783875b0046292c3af8023012e01e41e3882f1c820f841b684c7016e20c47228b7316e22b5473f82bd1535025e011803301fa025c506825307fa20c43d382550b56241c07c82d1062207ca12ac75b1679094e3ad8ad2812f03f401180330eb6025c4fd8757141609fc4aa40978ac6025c5b440fd98a6318c0118033117e01b4418824d141a0b4407e424d98c600cc0118097117d07f613f89c083ef008c59e41f3963e128c5b240fd86a22dcc07e8b1e812f01b441887a7012d06fe2f1818c813b0de41ae81730426154a04ac133114d01b62c4885680d709fc598402380d601b404e80950eae00cc5ca8023037905260f98148837b04840d7c27f02c709ec4c24121956e09e44eb4023878e20ec3c080230eae058c0d7812104fe26ac5d581d9134906be3ab8b3115d62eac0ec8b1282c709d413989d680471d5c0d7802302c506be1b0818982e2016414b866082c72bac090c27f1331008e1e3883b0f020d9401182750e7a2c4a074c3110efd02760358255013a01b403583830abe00cc2d08d4d01d222fc2c485a510761e040b181210ed5058e55c888115010486090855f0b1216944188e45105e3a3c362855f090a2ae446c8aa30d7a1f7c459867b0ce63cec05b80cb0c8a11b4223862309f61ab437d867e824309cc4c240e98abe2abc2c485a5105e390465e8a2e813b01ac1c185a10ed602542af80790a3601ac2c485a510761e04036835d00662ddc0908cd10066157c035806d00f20254090835d16ee157c28d85890b4a20bc7208cbd10761e0441987a3106239143f18e8f06ba2b6c5768999083e1cdc45986f90cbe2afc074830d00462b84191878f090e027472886848243146c2c485a510761e04090816302cb09cc4ed416384e63242090c36500461cf407fc27313490256501806a80f300cc45f406d9b6201ae035806d00f200cc5698c33012a1d5c072cb51017309f454540958b12183203cc16303461d6c3af806d017101d609086c30c720d32036c5a1006601ac03680750eae058c0b9848118a6160c07280790cb61a840fe80fe80f301d4035816300da168401987570902314c0728165012a160c1af838102e61e145d980790426016446087870de609aa0b2c00f001a029c0fb40798abe01ac1c585890a36168c417806d00ea1d5c747807916a1039604a85a10716146c3ab835f0abe16242d188330f46167c0b9831705be374c29981650d42039402c808917aa09a400d40e58abe03920b2c35f0abe0e2c28d85890b4620cc3d188350f3a167c1c081730cb6376438e816500b20224178801b1abe3604045877882cb157c1c5851b0b12168c41787dd1d1e20a46db807915962bec5988253114902563ab835f0b3e0e040b980950d4203fc10980590d821afc777829715c6070446d86130e16244412140ff8abe0e2c072c51b0b12168c4178e8f00f22d0c4918aca812b0e2c28d87570abe16242d1882f1d1e2d445f98079959a2b7c5a2407580da01ac0b180330ce2314c1ae8b77071601d403c835d16ee2b342af838b0a3616242d188330f4620bc7478b45163602fc09781bd039e2cdc0c48657060a083a03cc55f0a3616242d1882f0fba3a3c5a28acd12461a8432d871d16362bf409782e080eb314c39e8c5316a60d745bb855f0716146c2c485a3105e3a3c5a28acd124602fc35081bd0cb615ec03a810b166d01d61c585890abe146c2d1882f1d1e2d141ae8b77159a248c350865b0af602fc0de846d0dc61a8432d838b159a2d1435586a9017e0b441ae851b0b12168c4188e45070205cc4858afd02860d245a4873f08ce1bec1cc86fd0f2e1f3c07288471efa01e415780751a6501e66008b91144a11a417181d311ca16c2036c75b02c6068c1a9816300da01ac2d0803316ee12042af838b0a3616242d188330f4620d43ce88310e4a1f8c3d3882f0b3e0e0403c877b0abe146c2c480ff0b4501e61098173012a15b43a1834700f21de458a8207060a197415681650cde00040df843481ff287c51188311c8a2f8c4fa407b86a601ea036c163034601ac3af81af00da27ac2af838b0a3616242d1882f1d1e0932036c38b05ce0c7c28d8589083e157c18e8f33091e123418d85a310621e9c3a1806d15d901ee0e7830f1e5901b62af851b0b12168c41887e3012a3c447e385f90f4e15b407f8743083e20d43ce882f1d1e20ec56f8923017e251435486ab129201ec2e6806d0eed0b9e2af838b0a3616242d188310f4e20bc74782e70986093656f8a1e84970d4c0e7830f1d0906be508838b0b12157c28d85a310621e9c3a18b7e82c701ac2d081b30eb6058c3af855f006622fc28d85890b4620c472281af07e609f451741af8abe146c2c485a3106239144178e4111f62f7418c824d04fa19220b1c75b02c61dec0d741698df205a20d7c0330ebe157c1c5851b0b12168c4178e8f0b4212040d7824b14a6297c56f8a388497157c1c5851b0b12168c4178e8f0e6e29441258adf146d092e20f80d50b12157c45c8a3517d2201c2368f3309ca138c1258d291a8e0bdc0a241af8abe146c2c485a3105e39042c888fb098e2f7418c88b91ca62b720b1c1af0ebe058c530855f0716146c2c485a31062391452e8be31481058e77e875f0abe)) (q (ReplayFast.packedGroup 6 0x108407f434b881e10ba0cac49106fa242409a813b0b3a05cc29481950272100c31a8fe30e1207042ee8e7c82fb00cc21a8351034616741c5829f012e0df40b9839108a605f45948403084a15920bec5a1053e025c241837d0b3a05cc50b82890a7620c43d38e450916102c47f8655089e0ff464a856508ce075402480f9084205f41a58986889f113c228843f0bd217d4480448b853e025c236c37d02e6083c10685c703aa159410c8fcd0f0e1afc26444538b42120c14f809706fa2424019835102e6103c27e865b0d7e08342e382590f0e1322221c10f004d10be06680cb06fa05cc21744358eb600ca144cc7309ae2dd47de8288885f0834107825703aa1a92033c06705ad0ff610c8e5680670a7c04b85a115a600cc1fe81b4880712445dc43fd86fa24c445085d5176e159205dcbd11971025e05d809702d201d428d83fd06da3ecc1f043fd8ebe297413b896c818b39fc52e40bb972a02ec06243c989e22ae205dc09702d201d43af80ba832b2ebc15b81388177000c01985a1035a02642cd837506da16341a880bb09222ca4325811508461f242218bfb0f0e3a8438885150d32070429d809f0c6e20bc229842e81771d6c0ca80ba84e337344ba41958ac21e0c49489c68177000c1b6858d01760654720882f0fce2e241388aac8727293c2018a2a818b025c0b480750ebe000c517827114b902ee06280bb139109362b0855d1711087628d821c82d305a455f421d843a2f720b4c07502d2025a10ecea70c8505a63af80231dfa1d6c51b8aeb15da163472385610b4e29bc41788310716177c3ea8e410e4a2b8407c8131096205a456140979e0e01d603a8abf012e0f2403a80790b421d6c1c9821d03460ff421a856100da20c43d38e4513d60c0421080d9049a2cd221ac75b15d90ff64cc85a1043a146c2c48aed0ac20ff403685171f8220c44da8a6a87fb27a420189de87931d7c04b43938346000c4f5899914de3ef456d409780ea025c56642f78bb62f2214ec6f5053901d603a89a505ee01d404b83c9091a123c1c5875b07fa20c472287a7162a0e2c28d80230b1215842d089f5161210d418080d90726122c045866f08d90ff603683fd0ac227da17bc075012e0bdc4b9899d0eb6269c3af89a3071a267a17bc075091e29ec13882f6891f2f5c0d1848d80ea025c57e43c983462bf217bc26f14f10b5e4788ef70cb5092e1e6847111961a842a1891b0cb5085650f827113c9075e2aa848c8293075c63240ff907a0f2203dc9e50806287a03ac1490ebe0e4416b81a306a2167c1c081730046161c14888f705ee01ec125807511ca085432d85b10e5e1c4407f8bc31f7e21aa246c57912b21352245c48b102a190a245c0bf08dd12164a6827112b511b620e8bfe869b2ca43938699084a0d343888b61015d0b5e3af82d706df275c138898480eb01d4334836e85af09dc1378ab6857f27644ad84491395052604b85a1036a0b5c0a482bf0ed505260a482d78b4206d416b871b004511ae407864285af0b5c4db446792b6257c73f894c88c70ef41dd890e886b2c243538b1287272c241c98b0e877316244a343938b161c62161c2151cad03fe31581c0812f03fc55f80ff133203fc04b82c30725025e07f818f15da2b6c481883107260e2c04b89eb0772197c56140979c8a22cc37c80970cde1e9c2b085ab18fe03e404585b4872709e453740ff872603fa1f9c5610ac627da1c9c393086a0b0c1f9439388c610d4161cdb1057f008c0b98693104e02b43ea87070e1a0e041c982bf05861cf42cf877510522632231c43504da09fc3ab8ab6886b09cc6d883f3000622fc1ac89db0ac2008c03683b90bbe20c44d589cd0e4a19e21f9c26d13090f2655c8fc314450f1e292853a87730c2c2c48363068a158433e43998a0a098a1afc66f11890d3622e8eed0776249a1a3c32319c50ce61948e9a86471c8c12a431f99ca317c1f78cda863b01141e242fd85fa2e3218dc0eb1e850b9e43a8b8e84a7094c76042678e92322c2eb400980120abc1ad865b04ca1c8413342e38afe0e1418882e305ce3232187c42305010bf628e8b5885cf0dfc38682e68573167c341868d05c60ae42eb87451e250bde1468728824f1094013400980121a0c346846b0d321c1c09340098afe32342fa85f70e1a1b0400442e78e0e0b9c2eb8eeb110607e41d1426790ee0dfc2bf888304ce099419a833903de17ac14084931ea6238c26a874b051d0b9e3a488830b610b8e341868d0b610b8602383f885b71a6409342bd8b1e3b42073c34f01cd0ab62d8875484d70d7c34786050e8d09566f88e1507ee3392129c6371f4609920fbc305122d07ce0b8835d00b103f6108858f117d008e07e802280f31d6c011c02316e61684019821d004601e40f98b1f0ac201b441d878111022cf20f9c1f70346008c5b98023141a07cc2d08033043a318c03688311c8a2cd437c80d90cde1e9c21080f90602022c2da8e3a849b022c07c866f0df216d20f9c1f301fb008c3ad875701f907ce01181f300662e5403c82df167a2c0c28d8589163e0cfc1b184a7112907ce0f981a303ef00cc5ca80790046146c5258b1f094e37320f9c079004600cc0f9875b049907ce16f8b690a36162458f8b3d06c60b6c50640fd84a62cf203cc02300f21d5c12980fd03ed025e2b087de80f303f403c80970046) (ReplayFast.packedGroup 6 0x16040d983910eb60d4404c829f012e0dfc5db808f053e025c00482650d7e1d24350859b0b5a083432a801b092e0b6c78c850d0a121be420e8125080a01fc626858d018500162cd85a1001206b42c081b30722026414f80970a72001408d81ed04be21c477f84ef0bd1046e08386550a99041e1a8837f02fa3f8c19d869909e6027a002c59b0b4200240d688a103660e443ad8351053e025c1bf8bb7000a023e0f6808f0bc61d4c49d8efe800b168400481ad053e025c0d983910eb609943a48004818b28bc062827d14bd001614f809704ca1afc35085a10a720f9c2cd84d90b0200241068655081e1034203801b0da2116424b82db083a144c37c812500fe163400280c398ce169462b883106320dac722811a800b163429d882f1c8206440c980df06d6336c0028cc280ff030c4b6853b0506162c4178e8f08de01fc06f8ced05b2330a061c39314a5023e12c81ed0d4501fe598827d144d01ee42c824280d319d421b40658426093c34083fe8067152467a402b997234ac0158d088013002401140319b26139c700400980ca002414f8097006213642d0875f036a228432580330baa3f5c1494065853e025c03280cb00f6111c14f809700ca0df406680cb00f622842d081a30d46095c004817306b21d4c7f186bd0baa065c2f180f70936121c300819d0062136461a853308f61b1403483050eae0eac16b871d0e6a185c47f807f0dca115c0e48d931b7e380470a8ce31bde071c6d5407f89b230d42d085330b1211d4225853b192e20bc41d881f0f0213ac03f8a93179a2c7203fc12f162d01a645087530bc60d643c6886d0746193c106406580f60a7c04b803109b20024019c2af176e22842c0835906fa05cc0cd8133006601a435e826500ca178c013818d01e6156c22286e50e0208041624069976e22842c083590db6099403285e300d2009a03dcbd7001101ce3af81b480d306340798e608037194432a81c08013008c2d08073053e025c004801b032e0a4c0da88a10ba9006e14f80970b4201cc01884d90012033416b80cb0ed60b8c2cf857f06b60df40b98533186a065c0da88a103b218042f188a70ea61a9407b825b04ae121c24d865b0e6a1c7447f801b191a114436f8c9700d236fc70d8e150956386200dc4d9186a16842998da90291002614f80970b4201cc3b582e30afe0d6c01884d906fa05cc15780331fc601ec646868d0036099c004401b8b4201cc3b5857f053e025c0b9837d06b600c426c82e3055e00cc7f1807b191a19bc033807f0a6630d4083801b03023b840478c9500ca1f4c0618208803715fc646835b00360b3422886df0406106464b8c4d1371041e2d08073036901fe14f80970b4201cc3b582e30b3e0d6c01884d906fa05cc08382af019603340da85e311420764300878d114e1d4c352870f1b521c34383814701ee096c2998c3500fe23fc243871d0293045c598853b0b1220dc4174117822e1b243658e26822f38ac3668e28820f065c01884d9053e025c2d080730ed60b8c1ad837d02e600cc7f1807b059220fc01884d9053e025c2d080730ed60b8c1be803306b605cc7f1807b05921b6446b8533186a06d446d878d0cde060403287d3192a0834061c6a10c8214ec41a885b0d9e275a03dc70d0e0e0e8c2eb8ba080e7041c0a483510062136414f809706fa05cc18a807b0526175408b81d5059e077403982c50e1205f42eb86f30cb501ee083829f012e0c540d1820702e616840a48559019a032c1a880310b1213641be8533186a1d6c16b8a170b4a20c43d38e45018601ec24181ef0f0e1a9441c82990e6a05ea0f7c3150346162450b85a506a20cd412d865b127603e418a820703460ff20bec335052a175c1314149832e041e1578315053e025c0d1820706a200c426c837d02e6168408388d70db200cc0be80af1fc605243ad869717fe15540f7865b04ca1c8431e8ecb059107be3a486f70bad041e08381eb0e9209920bec03109b230d42d08533053e025c18a81a3040e162446b86d9015e1d6c50b85a510621e9c7228c950185051e1be81731fc60e8c164404983de19441064033866a051a018c0310ebe00ca018c44d172a0e2c019829f012e068c21a8049006205f42bc84910b3a05cc2f48423062a065c45d82930e5a1c9c1a685d50c160b3a111c59d0582368c31d8a8c832b12440b985790bd2108c231417d83460a240be407b8a76364c6e9814f00f505f60cb83150a76114c11b40c3857e119c4c28e7f0186273a018c03306a20a7c04b85a1006206542bc849106fa24240b985e9084a159408b8403077a3a5401087110e1205ee2eb865a806300cc024843507160a7c04b837d121204d41a881a30b3a0e44018846d11fe19643038603176a24ac22e4031853e025c1be828902e605f423686550062159410c8fcd0f0e175a018cd3f0a7620c472287a707ce10ac0ea83b5189a338c0008def08ce2614026822302f600c20bec37d121205cc27e865b08da103432a86d10bae117414a878713c208642b24049886a00cc1c5829f012e16840be80cb019a120c0248529175e100c22140498b420a7c04b848301960d440d1859d02e60a2429d831510020d2c21783d50816101432a850b089e12642ea81d50092114e07c83fd906239143d38a1700f6119c647898480f70ff403d8a2104fa279a1fec8310f4e)))) (q (q (q (ReplayFast.packedGroup 6 0xe459b827716a22144009818103ad025e016802b16a6008c4ed827f1732025c57688c904f22ae204bc02b02ca2d4a04ac491032a221202dc1730b362ca40ca8b6300b63a8203cc365187d016e07c86f90c2900e605f824a806b00ac783402d98a600ae04b802d0eb61dec01c81a3012e00ac0168003117e16241a983f30b4e20c401a8b14807300143ad802b005a000c45f851b0a7620c4722882f1c8201e404b8213162a158401c85ff0cde1d0418c83e1148100e61a98035978e27d2016c75b00b60014015875f006a068c016803914f60e342dc89ee80b71d6c01580a3012a00143af805b14f5028e015875f000a2c4a04ac0051629016e48280a28073001458389f31f7a29e2016c00513ee29f47de8b0a80571d6c01580790346025c2cf8173053e0dd401683530716084c02c88bd0a3614ec4188e45007215841a4839d0e7e1d0450a86f90cde3a0405580a500b605241a18bfa80b70a5c04a40398346070a016c07900721d7c02d88bf017a00b450f81dd0b16284205eca23018a2ae202dc589117a287c02d8e4713c9016e28d80fe80731d6c015803502d20e2a01ac75f130a276c4eb838d138d00ae3ad802b071622f404b807904260d4c01a80390ac20d2403688311c8a1d0433785ff03b20874508403980560e2c530851b117a162404b807906ea288c3ea80ad01f22af425481b1166500d61c5851b117a25b409689db0ac237344c9895d097a26aa015c75f00b600ac01a8561012e163448285a7105e390410a402b840e22fc0988efd14c216340158b330f6622d4095871d0f6a00e404f877d0a7a07545bf402b80f216040b8873116fe02f40f785150a4200ac2488b8a83df163404b853b03de20ba103c05b012e162428d853b105e39041038e47145e085645a822f1501081e28d853b105e39045308589012e22d41178b328263016c4b6858d13b6391c4c2405b9dfa1d7c4eb8131117e29742cd817100f21d7c2c682070ac20e742d38b7b170e20bc05e805b16523a3c1b5841d08de0f6c59842078ebe2e62098c51b0a761d7c52e8589012e20bc09881ef9c8208ba0eece47005a27920ecca61178e277200ecbf303d600720d8c21306a63a0402b882c812f1d6c03c875f012e01d40d181d903620e2c45f802d042a27aa016c39d1b421e9c3d6883110fa0f1c0ee8803005a135c22d8a9083bb2e1c22d8b5a8363025c03a81b103461d7c45e8a1f04ee27aa0ecc097034601d451185631b421e9c4188e3916fd070e45e8a228363276c04b875f00ea05a41c581a313ae06c4242894e836336843d6898510fa39fa0b4c8bd0346257204bc1b102d2025c58a8561134a1e0c52041b183b2000c45f858900f21d7c2d081dd0ac20d240a181ef038601b40568207105e3a3c0d8866f046a295451b866314a22ffc35389d4846b15841e7821d15b507be00188bf12da158435741dd800622fc28d89db0a7620bc7208a61046a2bb20ecc75f03de081c0ec81dd071a241452841d98ebe0762103c56113ae2bac52e836d00b62dea0f7c75f07922bb20eeca2f079e29ba0e1c561117a070a098c82f1c8204c45984129817a04a45ce41d986de26620eac0bd1831072615d8101020a27f20e3c30d06ca0bd20e1c9dd05f227aa0cdc7490a1906261ae8188833315a43f24193986a0b9a0c8c515064505f62e982da82f72d5c3e24097853e025a0a4c0f50539051e05282c28237097c2a341158afa31ea083c3350de503de0cb81c2818b03144ed40e9987a0002062cfbd16fd028e51f8a3b071a290a04cc57909a2134c24a83bd114d023e6cc8e1d09be382a03fcb511c8e2d4a02dc0bd0e3d00d65288a61145e0e3452e401580be2e9a004c59f1265001600485a10366001414f877b012d001600a875f000900562d080090365001601180050b4200240d681150c960a7c04b81b3013200545ca851b053e025c00285a1001206cc04c81ad0c9604541a883710722005405188a100b600d424185371ba635b40ac8ce280b7009c7a88293011a051201ac1ed041a012432a817d0bd61c2442740158af212442cd85e917f6108c38887090d32175c04f4005853e025c2d08099001206cc1c883510eb606b44508015000a312426b8c7316ea02f413e824d0a0e2cc2015c59b0a1a14242f4812507961074143401586fe0a440468c5503d60e140748219002a24ea002c005005600242d081b30eb62e5405b803518ce25b40968992806b14ec41788311c8239142638009018900ae0048005028a16840d688a103660e443ad8351053e025c5db802b03da1d4c01385e30f1a03dc376886c80570a7c04b82650d7e1d3c0028749001205145ca85a10a6606b40bc81b307221d6c1a88099085616b410683e7003600d40c08c95005604b44b64035853e025c1bf8261066a099435085890b0200240c682c90df23c6420e843f00fe313463385a504e220bc4188e411c8a04c468f89ac800b166c26c85a1001206b42c081b307221d6c1a88099053e025c1bf8005011e02dc3e0810703da30ac12f8f5110e21e1c19d818d09fe0acc15b82e9041e0f9c00d8fe90cde00d408d819918ce25b42d286e710620c641b58e450e8226b201acccb19e232e466e8c9f197e33cc311805b006a0f4c359411b81c2344c0a98d08820f041c08d80c38b9e0e5a047c0050b36168400481ad1142) (ReplayFast.packedGroup 6 0x1e9c72280e702fe03642aa835e859f2fb45fc412782e6165c2938b29026a04ec2018126858f0c4416342c9877a14420b2c8bf0ece2b4a058c2c916b626e4058876104fe2cda001c00302ca0502166c0dd02090b263ae80b0858b0dfc6ff42c39c9218441c484b708460f1215fcb1317321bfc5c342bb835e09e40e34111800e066a07fc2bb0439021e043833a817f044405f80fe85771d5c07242b386fe175c1cc405f80be3dba12fc0df1a41095e0da817312d20e441c7825f0cb6095c77382b284af095c177425f84be1d2417f42b7883e10ca159c3710e92098a156ce1102cd0aae6898d0502aa326a14cc31705310a76327862e85331a7c08e81cd0562358a14acdc51b920fb466442938be226da148c30b061a081a0eec35d16d505ee29c817b1bc1059608181c2821306bc0b281dd02120722144c8770e0a22aa143c4490f5a21f41a785c916790a066c08cc902aa374a138c69107663dfa137c6990f4109b618f8c5f07f60fc4701426b8ed23742133c37b0559097619389ae84b715d413542598922126408f402b80562ab212ac05b03460482127cd031a2a057468e40bb849e02ec0af815d194d093e6598d8302b6353a0c8c27704de0642126c079061a092e0cd8243800e041211ec32910fd000e0018be48473000c17e423780061ffa11ac0030ff508ce00187f4845f000c536422980062ba210ec003172d08560018a1c8413000c5b6420780062bba0fec003163107e60018b2e83df000c59241dd80062d1a0ecc003170507560018b8483a3000c51e41c980062d3a0e3c00314ed070e0018b0c835f000c57c419b80062c420cac0031569064e0018a868323000c558416980062a9a0b3c0031565059600189fe8283000c4f841318006284a090c003143504460018b40820b000c4e940ff80062b2207ec00315cd03960018b92818b000c58240b980062de2058c00316b1010662586b0800b2fcc00287af017a07ac020819f0162032c0998749067101060e88040816300145f987af017a0d741a981aa8083031411f402f8d12301a002c00506ee0d7410981711dde2fcc0cf85d703123d440e988e90c0611a2002c21f033e2fcc002835306ae08e411981eb04120814072802f060a0cf40458041016215bc1808cff0f5a0d9c43e80b9122607f205cc9d716e22fcc350819f016e2c4c52e810916f62e1c07e879481632e6413f89da8083287c13f895c805f28043b58f57007a0104196866703d602c416885970d7e175c2d8802f0ae22f02017c1c9194a1a7c05c8d5b1aea32bc6ab8d790bf218a401740b19eae00f40208655037611fc05880ff0202227c59b40ff95ea267457d880b15e503965f98005046607ac36b820881632bfc48c8b38800b067c03e821301ca001411e803f016100163448057000903965f9819f03d6084c4458bed1eae05040e880c58fa2180c10440bd8426301473540b9823a329434f8d688147142c404850c81330ec45d78bbb1d55025e7bd8c9c812b0c9c7c04035806a0392044c003150e2cec5a7407f868e0644641825480f3000c5a6407580ea000c3c94075800626cc4c0826d132901b62cd819a80b7000c52d403980062cb201ac27f0025001e001800680572aa433b8675152d008e0658bb680130ddc1ae817104263bbc3ea80ad1d0206c430781f90b6608a4496882106261d24762400584260ddc77784f504260ddc7778e7703f204442b3823c8007001401c80030012269413c8a7a8013008c0048003006a01d401585a1119206d2004c005001100b61ab81cf095231ac297400980b600b40018b130012008c4448039000609ec53d405b805619c201cc02b00062bf2004c00300ea00d2001c02b0b4206d401180090b421d5c02d80030072048400480030b42008c01c81af00b5000e02d80090eae01b45c389d70006004e13c8ab680071484082830d0046000c41383b90df2004a036c05b001206bc18680230b42000c41387d503260ee437c80f904fe004c4e6405b80121d5c01589b716a202e40158023001216841c588270df200e412e8b4880731d5c3498827015a1f545ff87050996131421184251f120a041d0801b07b2105a009c55d067e1f9c44a883106421f641554009853e00b404b8349073a00d4009803900561684001806d00120e6c02d89cd04f22aaa02dc02300da0a7c1a4839d00720c342cf856102e216842488b29084a016c28a852900420abc06680950df21cfc183887b08d62c82036c29f06920e7401c817100da2b8413989cc80db0c342cf8349004612441088b2900f210941c3805b0fe2145461b40398b3e1584011858102e200ac5a4849104222ca44db8b4505be10944818195106220cc72287a30e7e1be409c8e95099a2cdc07c851502cd004e01a859f012e0e741a48561005a008c14f802b0b422b4c2c4851b00da20bc41888331d1e207c72287a30e821cfc33786f900260c340e3803900121c7403f89cd04fe09e45c388c9155501fe2c081710112075c2ad8487092a13ac09288a7013202a4204853680732b844cc86b904f229bc1b487d515a203e40b340138056008c569851b0b3e16845a4803900121c745a280130112043408982df0baa2caa009c02b15a616242c081710b421f540eb8a8b0ab601fc243801309d20f3459b403980562b344db8ad30a36162401185a1168a)) (q (ReplayFast.packedGroup 6 0x17442e78dad1d823fbc00b8429075a0b4c09140a79b5a3b0472c83ac80a71954329802b04b615dc2b886550ca610ac23f86050c0e173c276888b1d8206bc3048001043e09243db80d70402180c04987fd11d20d5c05382b100a60afa049c09319b6330c7cf8ce8812709b40df86211b7500ae304842b08fe00040bf86070c0618142e780e90eb210ac23f817f0596070c112842b059611fc2a2802b03ca2e54049807119b5070e6d18ec1177e0372074cce701f636b46d18ec103ca35045df80df01d225fa07dce0504da339a026c04d01f504ce2e78133002e3b020dfc26d1c0d06be7048ceb04da37da0a8cda70f421d52043c0870ab505060008d7d0076334a099c5d1077610a2098ce171c0a0f8c6ca411d833a2732084c151140104062fa828881c7040408840b384fe01e2028c0e500a2041413f875b00f10146028813b072202ca028c109052201440ea813103de070c1b181e880a3038c10380510281038e44881f911360852062c5e10b962392059c69f0006047411b8d6280cf019c46e82d6814f0c9c16a40a18af210e204ec02f08f901ce14881fd061206ba017c47900e61d7c06286db08ea11e412181b30cae022403a835d013a00bc3708241042e25c204ec47900ea0d740d98657018a0de423a8057014e0b3c0508133013a02cc5a58297067502ce062835d00ae195c36d81f1041a0b9432d409d86f208c411684691eb6153c11340898fa6027446881eb0656086404481cb016502260828243013a0aec0df8089043a09e444881690afa13da062c479020a0c1c13980fd08f211d41048307061611e408283830d8a03fc1a2824305220c1439c86db00ae15ac07182bb018a0d741098a8f0dc22f3430e8e6b0fd21fac37c808b014239043f182b712f20e940e8837d0fa60c9419d80f5110a08da071c30b051611e418386c501fe0d141218291060a1b845e687eb0fb2038c15481c506060a4436280ff068a2f343f58e450559038e23c8243020a0c1c148830b0d8a03fc1a28bcd0fde1e743f58e450dc20c1436d82ad07060d74735808b0f1639dc75181e1016e0b740a680e2861711e401c43078ebe11e403c430588f201ca181c35d0a5d023e2df807e8063023c01884e109ba363a180c18101750bfe05681aa83ef07dc58942fd9bf2382c1368cec832709f413f8192845f1ae4566827716a10646072819104fa08ba15fc2bf04fe329217cc59516510b3e0c082ce85eb06045e142e3801a2192135c6b704d6372c2738de284d7137c13541f78f6239041b987e903ed0596171816485df17fc0d542e9833a2d22171c2e3112638ba173c57119810b8e26f84dd1b3d0b861f383a881630fdc05842df87ea02c2037c06f01610b6e28e80b0852b0fc4058428187de02c2136c3ed016109961f580b084a70fa4058422387f602c2057cebf015d06c61b881b083af088c40240698ad601a2083c337020d05f62f0817c82370dfc08d4085810a15020d0cfa1092228c20cec5230161033e5a8819d17320d14067859316f506763ac80e482cb384c7078d910a1e13840b2416f84260d4c1b8833a82c30c0c2ad415d8b7e0b62038c0710161055e23880b0818f013406340b58dca02d20a7c5010a060a3a05dc0bb029d033610d80cd01c2307a066ccab02ba2b6205dc0cd017505460818b48829f02ec46a815102aa32a209ac15502de3632091c861024605440ad8cb6824735b46a88155195501fe03f841b016103360a7815702a632b2057c12308aa0982049c3cd016101963af81b500ca02c423a875f0b3e0eac3c286c501fe1ce41218f77062e024c12688bf004602bc00683b50f76235c2aa8885026902be03280b10ebe167c1d587850d8a03fc39c82431eee0c5c04986bd049a0334157801500ca02c43af86c501fe1ce412680930b3e090c18b83ab0f0a3ddc01180cd055e160401380f301d63b8c0eb8533015d033601188bf019a065c2ea81350762125444241358a6608dc6e78de109be3622057c4750cae0b62049c59f11e20eaa032c75d00ca1d7c121831680cb04d405780b706fa05cc0b081a705be01943b181a50526024c2a58a00812706745a98a8b012617043cd87e0833b0c2c13c8a8082c30414003813b80720c240cd4135827602bc0cb81350b7a0a0209ac0af033a04ec06683e702e604140d08161026a0eac36e85f5053a1bc442c821b999203846884161819a05820d0c3e7052a05867638fa3041904ee37184770ebe041400383e7036a2324106820f1f460b8209accc9119a3722057c75f026a0df40b9813b049a0b7c1498065015d04ee09d875d020904ee09a837d02e604ec18b8065000e02be2cc8477034a068436c88d7015e037209dc13b08ee0a0a09dc135072a05cc2cf86bd055e23cc1d58265036a0cac10d87850e420a0c2c085e5087e063209ac37d121204d409d859d07ce094c1368161034a068c0118105049a009c14186e30dc20eac2fa8699077e0fe20b0c37d121204943ae86c5031e041407f8243036a095401c819b00e20c240b0426d86fa242409286c5031e0c141368317034e041407f8255033601c40b0426d86fa242409d83e704a6090c13682010dae0992136c4770b7a09b216cc41904da02c2168c1730ab602140d04091882a024405841bf8e721b1407f417f874e02c2073c359037d03662bc856f069e) (ReplayFast.packedGroup 6 0x7ac0048ef8802f00ac0d18017028a0e4400e80bb0302011c0304017803a0c4c00b815f02b2011c0c0812301be3f5c692404782b2057c023801d0106061402f80e11a11020e0708d00802f06a4189801d005601c43ad8061010604bc10d805f108600bc2c080050d3608cc00b40838626018400e802b0346060406f861f010500260048004810734e40ad8d2080bf00740158355034604bc02f818c80c3007418080e10555011e00e81a90056068c0928153046a05541898301136100de0c6857d0a6500760d4801d0ebe03a4072401d872206a4015853300e2068c01b840f005e083c10680e503a6011c00e8235028a361436580df01c2361c69387cd1a09011e0d48071005e0394121813b03a6007600e80d6806f06a4121802b00e21d6c0d1803706d2195c1068083019a056409d8005008e01844218426819b0a0c15a821a8107054c11a8283043600140f88f66806f00dc09281530416086a01bc02b034600dc0a28046806f1d6c015803702b2011c03084270faa00144214061821a060441080dc808f03841058d06806f06a43ad80e5043602b400280d6805706a4121802b00c2011c01581a90eb608dc34f84010a72103c01780e5006e037c6a480e10d9a33f41508d4a808f00ac02380618a5201c2023c1a9000e068c04180cd0b020d540d187d5031a02a47a880610722011a041c1a9000e1d6c34f8237010503365b78b9f01a1020e0d4839101c2027407d8d1a8093018c438402b8352001c038812101061d6c0d1831300560124066880d0263081410680431cf103361898071024604fc07080cd1ece3d940f58bda819b033401782330d36093a024c083024201c40d4800700561d6c0d1800501a900ae18981a3005602b406a8049036100ae2c0835503460c4c0158137031a225c0548061008f3b4c512402b862604c402180471cf2077c512802a82630c4c40682048243020c0d48391024204bc0c08137024604fc44b809c825f32540af812e82470e4405d40838352001c1aa81a302e2048c60e87c11de603541b883910b362b0404180d100c6142c12c80ba82470e440918c950302037c4248c3882470e440af812f0302048a097c0df0cd9048e0ad815f04bd04861668c4d030221ca04ec09d090104060bc825481f73f5c10540e984fa059a071c0011ce9030e03f82c3011b31d463b822317610226000891e8047084c5f582608007000c3af8105004601e607e827701c9008e00181a304ae0e4404640038b3e06d403c81eb0006008c35e83ab0e521cbc15980010111008e0da8079031204140c980e48007008c3b58079036a167c001836105720404471402380f206d401180030afa1af479d87d311a20e8419a832b031a065c658889680f3030c03c409183820eec04840c3820a09cc07e400380e6000c07280b30209000e0d181210486000c061875b0439035e13b80fc81871ce411b888680e71d7c082824300e61d5c06b839b01c601e406181d881c70724139822881af1d5c10e824303361d7c569814303b101ce36280ff0e72090c3af8073062e08dc34f817b005e376a061c891033502fe28c89cc810f021c0b040b18b3e156a053c1fd017e04bc69b81971b01024e071812080d715cc2e140179a2a038466740018246181c32a80c31f46180c053806f0ca6000417e8749002e1b242de80e4802f024c67440018c12048c00086050c0e19540618fa3035e005c03580b10f7a215403785ed0dd20a8c381849f05d5030e32980170caa030a058c001028206bc359806b9b8a37241368cc880af0c9c25a405580ae015202ec06b1635015e02b8cd904a6338202bc295016237b202acdfd1c1e09b4679402b9ea221c42304017802e16fc07480178402182430386030ca619540008141002e029c2fd87b701ae017200bc02b00ae181c0f180170c36334a00bc02b0796015c28a86030caa173c02a8017026205346b74017840200ac0f1805500ae182430381410002181432a85ed0bf608943df8ed700e2005c1d7849f0a6a13e407d84ad196903ee6ac8d51044235c200bc0170209015601580570c120004301860519ce33ac6558225054e12b42db8017049500ae30486070282000410086030c0a194c32a85ed01f600ac02a8ce719c617ec25287bf1dae0ebc00b80e5020a09fc1c8807880ab03ec03780b11b7e385c2fd87b701ae188470c81bb1a7e015431487491c3903ee0378def1be6334c6dc85fb044a1edc06b86211bea06ec69d80550c5206746fc8869026901be0378def19a60a546f3406f80de02c41368e0080df336c1298ce280af015c30480010c0e050432a8603014e17ec3db80d700dd029e07d8df280df080430386530caa017602e86550ca6181c100806f037e188404987fd048e079c31480a705f906fe6dc826d1b75029e3108749012706fc6fa405d99a6336c661809300ba091c3fe40578caa12fc0f186090c0e050400082010c06194c32a85cf00ae10ac22e8dad1d8212e405385ed01ca14e424f81c304fa04120e1cf210f7e3b5c1d78cd31b7236341108df8814f23ac17a405780ae19542e885cf014d048e32a86530f8503a63298b9a80a708bc4db899904ea275a015cceb0162386a00bc42b0402182430186530caa11fc000802b043e015c27682490f6e035c12d8053002e024c3fe88e9000a0d4c1ab8316802f))) (q (q (ReplayFast.packedGroup 6 0xf5c057400780ce1754003411580f2016c01d8751076a017c08c81150baa1b0c47f82d8823300ec3a883b500be076c02d807905b223fc361821303710456086838301aa084c177411380f2014e086838300a5042e1d8805f0272042c18780b8821f02b408741118f320432041c083027e25da086c065136d0216042810c821f2264000409981320512086c05f0a7d01d624880748217020c49740bb882202ea058c1730161020604087ec820f01e45bd405180a20772082c081099902660428098820300144c240ff968a171454540fd9c821fa43d882a503ed039e02880e680eb01d406582c8801311fc00440fb8912146425740f780b63172078c001035503a602d828e81cb013c0e08c6b1c6103863ea81aa81bf20940d540dd829e052a037c41300dd035e5008b53194a221a00ac6310029034e2f08bfc801301fc00482d8810f026c04340a3809e117a047c08f0145010e0758043004d021e043803681a3020408784ce818b0f7c1ee85cf05c5008e7d18022811b18b400a400f8bb2173c32d82671d55002600780091d8d003e062891d0922023c040808d0ab604cc1e2831d001a003a062cd0d07820f0c2e7825105b102ee05d80c4819b1d242a840bb817637c41298e028177031414082df1bcd003e04080bb011a003c1cf40cb809e05dc734409b811e0054071809a818b37bc70082651c29000e3eb800280d701ac00140bd82ca000a05dc2e7000502e617c80028167049c00140a99d16000a053ced90005027e1388002813b0f44001409383ca000a048ce970005023e2ca8002810f149c00140858a5a000a041c52b000502062b8800280f31d7400140758b32000a039c1a5000501963b0800280c3069c001405f88e6000a02dc5af000501462bb8002809f15cc0014047858a000a005c0030ae618b400585a90d850006001875d000600040f5835d034a05c41bf805902920bb40278dc700a2041c02d8ea30b7a011a02dc0030b2e09a2028c0030b2e09a477f404f8006013c0b8835d00b20dfc2cb8759000207b40f58213125a38b45a580bd1dfd013e001817106ba01642cb800103d6046c3ea8e2d1dfd0006001802b002e0c5c01d835d042606942bb817100021f5405d814506fe013c0428260800300e4001802b002e0c5c10680510cae0004547835d034a3d8c7358003002e06942bb803d00763d8c015835d042605c41bf8059018a24b41428695023e0ec421c40518056005c18b82130b5a0dfc1314047800616542bb81710bfa01242ad403f8b76000a015c02b007b1d64001403b8b7a000a01cc5bf000500de0478002805f00ec7c9402b82e2084c1bb835d1dde00145f98e730bad009600185bd00430574001401d9702000a00bc1a90007000c082401580021962004c00d1d31001e0a385648007000c3af8008800706cc1268003000e0c5c00a8017047214dc0388cca802f00241268003000e0c5c0178017032e0a0a00bc009005e09340018007062e005456982af002e032c07e8273014d005e004800700060c5c00e859f002e0eac0694017801206d432b802f00e615f41268003000e0c5c00b802106ba042c0c682a1041d008600380090006005418b801d01a6000c3c28bb3005e1b1407f87390c32019434e401d8cae289200bc02f0302086a00ac24d000e000c18b80090d8a03fc39c80730922167400a8529070206d42be8017055e22ec168890d022a018c1d0401782e612442ce857d0ab600bc0cb83b7010223b200ac173001201cc248859d049a001c0018317036a15f42ad8071002a061c0c081b70582005c3e08fd30e5a1c9c00e8423087e0a74048401d813a332200bc08107020abc2b280210152091200ac38102e6002403984910b3a09340038003062e06d42be855b002a044c00b88ed0aca109404e4017836a00540c1800900e6044c086838102e612442ce800700060c5c2be855b0f82075c2ea8fd3182e1cb4393833b010e19ac63687c8802b05cc00480730922167400181b50afa156c0c6832b06ba00543e081d71fa61c9c00486c501fe1ce40038317049a01cc10d86e3013a10ec21e820f184a29ca00ac00911e601d2004c0170012024c00a8007003a039413e8277172a0dd402d80fd02e6000c09d816706a6084c0b780671072009401b803901e20a6c39a802a807305cc0b7859f01ee229a01bc01111ae305c015c3911aba23e46b24025925a0464021803d0479007648a80098012040200ac01500b6039406b80170006068c088829f0276024c072801d013a09f40b3817306a601643ad83911abe0b3c71680bd0cb5007600b80030346044414f80510b3a05cc0728b29071e109413e8167042607d200bc0b301c900560c781ad0366002600b801d0072002404581290171002600b801d000e04ec01c812b0012166c1c880150e9232cc1c8800706aa068c7c287c111da120c04e8581031a3aac7b585290c650056004801d007204ac003813b00f2027c1c880e5002e09f465980070eb60d540d1817105e200540b78eab032a071c0c688a30afa05a200ec00901ca035c259839106aa05c443c85850bae00741798001041900763988ec480131d6c003801d004a04ec0048078804b00741c88007032204ec1aa81a303d604c410682051cf2009401f8037017500763ad88bf025a0e440038017034632cc0a2802500f2) (ReplayFast.packedGroup 6 0x41c009800f002200f45cc400f80f2000c1c180cf166200ac35a400180ca06ac03c8001002e2d42000c04b002e0004523400d800601c416d803919c5000603c800302da012c00b8019167a2d142c9893f083e2b3401e8b530e6e00342b58675000200ac02e800f173a022c3d8864b0fc639143c78b490862128439d40198032012c00b800304ee043c566401980f2000c0258017006900560018a0116a616e45454011800601e450f8a5d12f203f4009400f80f2000c5a28b51148e01a472d8b9c801b000c07f80790379001603c864d000a2cc2001c065136e00f403c89db068a275c00189c1179e21f43c08a6704ea26ac4cc827b0201002e0bf8039007637ba003c0790922021a001c079021a000c0b189d6800701e402d803b0006001c0058015003200341f2814b0a021d541938331066600dc0c580dd00f5003603c800f0016001c00180c5000e000c00c803b021a0e0c00d8011001a01141df8051011e0124018401b80f2001c00180190076002c00a89d71a5e047408b401980f2000c00580070ea21fe4006801910ca008c3fe401980f2003e005803b0006005401b400b80b601e40038003007a00ec086838300160094071808d0112010432d832f09820ac402a8c71008a01440d5400b800e000c01d803905b2016c03c808904060c9c198823b00ae3204228806e800f016c03c80030076001c00581a11b5a02241938331001e080c11d805708a2115c037400f80f2016c001800b000e023432d80f7007606846d689d1007604341c18293028a09aa005c05b021a0e0c01d8003000e002c010804702a1002e02d809d1f4218cc76087f9001e196c070400780b6000c01d80070dd6002c00c872d18d600e421680c28033000c00587a10049002e03c80e2800f00e403c80030076038c3a687490c4e001c1dd826f05b1001e02d809302a202ea001c05b007604341c1805f000e0ec400c800300161d3420d88ff1d961cd424981048017016c03c800b1dfe014a005c0790076017c00383b100321d4403f800b042602bc00e40038036016c1bd83b100be189c3aa872904ce1cbc20d8c6b0c0a000a00dc3b100be00f400d81ab00ce007200dc079015a192c050800105ee034c361401980b6001c086838309222ebc06580190e62084404183a10355006602d800700be04e45d78491076200ec0868383003206ac7b180990c96117472f850c8033016c03c810d0706001c02f829302722ebc463803b01822ca424880cb0762127c01e821f0856275c0c783810032006c3a480cd00c618cc4a1802701663d34021871500520a34123801f198a00bc65d401f803e343c69a8077018e07ec026401f805e0b846968d0b0fee01dc42980c68037124432d851f010218146eb40198922034407588250bce01b472f8dd6800f04341c18007003e0064259801b00621d3401e829303562b9446082988063196c0d540198032006e00381750faa0d7408980ed00b10066086803b003e006c04f83830032017c07281ab0c8e196a00cc007003200ec02f85db1d3e0b6402d80070936176c00c817500620a3c00d801f047e02540ff8e77022500c674f803b00be104a00dc05b000e00640ba805f0076006c2ed849b1d3e2164037401b80b6007c313800702ea00ec02f803110b2006c20d4031803e189c0198031008f0dfc089403180b6007c47f80308067017c0e08c6b076617ba018c05f0076106c36f80b4803f001c00c803b00be00f408683830e921d44023801f015a037c4e88ef70062016c00c8ef702ea017c02780f31fca216400d80ba803f016c01e800700761d243a8804700be04341c1809f0e2603942eb88ff0c6e3004208806b006614244e8801f056202f407580bf0faa07346b9401f8032007c073807d063616d203ec2af035501ae02d8175007a00ec0278441051e08ac07780f301ea274405e80db185a0ac2023c079051a2fc4460869e800f01e401d810d0706017c003804700d601f422e809f1e460d04146862501e101f6035810d07060bfa035c03b000e017c03e80790076017c0398173008e1d443a48007007a04341c18063004e11740488341019a0a3409e862505260a62013c0ab014a009c288897680c701e404f87fd015602942ea8564808f016c003803b00be01ac06580470222196c051851f013e1a4405580630a222e8a051c05f00fb019c03740478c4e00ec02f80ad013e011c08981f30192106a035c00700be15542f780a90d2202b40514007876601ac03e80070147012432d8110800f01ac0038441009e02c4088407d821a01ac00384410706013c03e80b1035501f61d9807d0bae084c01d87510e92001c343803d0aae1bb424b862513a20ac40578119104202f203ec07900761d2400384410d0e013c361828d0c6e046476680d50a1e1274058406b80b601e40038687076605c403987d5051e3ba402480470c4a1b0c06a86370231011e02381128093147c71a400780b60ecc0868383000e189c133804912da0d9c08880ad0faa0a4c07c8ee900d61d5428f89d1017e295a035c1cf04b9018e01381db00fa01aa024c05b0766001c3138267007a04341c1817300e6196c7a182930a3e38d474688590b6a0a62003c0070bea044a003c0790ea20ed402f81150c6e1b0c003811b0092018c7a880a2823701e408a83b50ea218dc361821303b6)) (q (ReplayFast.packedGroup 4 0x1cc0028a01168a002c00d40038002018400280731402006c0038b4900060a1c004400380020184002800700e6042400d8a01007a2d4c00a80d7110e1be40be802d0005001e003800100c201cc0028a0102e6004422d810b16a500460008061000a2d1400d807314022cf4005c027001300f45a94007800e002c248803b00660022005c00100e60014030802b00722cf40188b4905d2025c005400780020014030801b00e600e4003810905d200ec0088d6c800f00c40b98491017200ec00380e9006601d406684da80232f0c008831b1e861264047401180de3b1c03f400f8ade1cdc0b58103057a107400b80fa801b00345694005800a004c08340058002004c0078061007a007c01780110fd6205c3268029006a008c0108019000a067c5f98891016e1a8400e80850422055c56940118026003c01e801f0f4e00942248011003a00e401d80d8806b19341638022805f0004030802e802f0e94053400f800201cc009801680030004009800e801301e4004403380f2026a001c00300f208ba018c071000500be0018079006900ae17d8002805309cc00140279016000a012c98b0005008e03c8b30804301e4575401f80f22e6200ec079170d006e03c8b50803301e4589401780f2287a009c27f0005004603c8b70801f000c03c800114ba) (q (ReplayFast.packedGroup 2 0x145008003000e2cf4004800b169100260008061000a2d140018007167a003400487a9103a1e9456980731402040c0cc802f0df2209c5a984650cde003a006c03f00be0032004c00100c200140398a01002204242108008802300040308005000e2cf400180731402002e01d800d010a0022003c00100c2) (ReplayFast.packedGroup 0 0x807300c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30795 : (runProg 6 (evenMask 217) (s30795,get4 s30795 0) p30795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h60 h64 h68 h72 h76 h80 h84 h103 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30795 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1024 84),(R (R Z5145 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1847,(R Z6202 u40 40),Z1847,Z1847⟩,⟨(R u49 Z2532 49),(R Z7769 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3946,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R Z1222 u20 20) 24),(R (R Z5451 u60 60) u124 124),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6634,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2764⟩,⟨⟨(R u12 Z471 12),(R (R Z4503 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1411,Z5615,Z1411,Z1411⟩,⟨Z2230,Z6910,Z2230,Z2230⟩,(R Z2968 u60 60)⟩,⟨⟨(R u80 Z708 80),(R Z4808 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5840 u60 60) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2364 109),(R Z7345 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1098 24),Z5188,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1894,Z6350,Z1894,Z1894⟩,⟨(R u49 Z2586 49),(R Z7804 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z281,Z4136,Z281,Z281⟩,⟨Z1321,(R Z5484 u103 103),Z1321,Z1321⟩,⟨Z2144,(R Z6737 u68 68),Z2144,Z2144⟩,Z2787⟩,⟨⟨Z510,Z4616,Z510,Z510⟩,⟨(R u29 Z1473 29),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2255 12),Z7042,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z776,(R Z4831 u72 72),Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5958 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,(R Z7493 u40 40),Z2435,Z2435⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),(R (R Z5244 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,Z6422,Z1956,Z1956⟩,Z2628⟩,⟨⟨Z314,Z4314,Z314,Z314⟩,⟨Z1350,Z5525,Z1350,Z1350⟩,⟨Z2176,(R Z6809 u68 68),Z2176,Z2176⟩,(R u127 Z2831 127)⟩,⟨⟨(R Z559 u76 76),(R (R Z4711 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1502 29),(R Z5727 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),(R Z7147 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1759,Z6034,Z1759,Z1759⟩,⟨(R u49 Z2490 49),Z7625,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R (R Z5310 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1975,Z6550,Z1975,Z1975⟩,(R u113 Z2708 113)⟩,⟨⟨(R u24 Z365 24),Z4364,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1383,(R (R Z5569 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2199,(R Z6853 u68 68),Z2199,Z2199⟩,(R u128 Z2880 128)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4769 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1536 93),Z5797,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z7241,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z936,Z5089,Z936,Z936⟩,⟨(R Z1814 u103 103),Z6118,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),Z7715,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z5157 u103 103),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1855,Z6218,Z1855,Z1855⟩,⟨(R u113 Z2552 113),(R Z7773 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,(R Z3992 u72 72),Z244,Z244⟩,⟨Z1254,Z5460,Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z6662,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2773⟩,⟨⟨Z478,Z4536,Z478,Z478⟩,⟨(R u12 Z1416 12),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2236,Z6925,Z2236,Z2236⟩,Z2982⟩,⟨⟨(R u80 Z712 80),(R Z4814 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1638 80),Z5848,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2383 45),Z7350,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3353⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R u24 Z1111 24),Z5213,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1920 u103 103),(R Z6369 u40 40),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),Z7819,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,(R (R Z4179 u60 60) u124 124),Z291,Z291⟩,⟨Z1328,Z5490,Z1328,Z1328⟩,⟨Z2152,(R Z6753 u68 68),Z2152,Z2152⟩,Z2803⟩,⟨⟨(R u12 Z516 12),(R Z4644 u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1485 93),Z5693,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2270,(R Z7060 u40 40),Z2270,Z2270⟩,(R u127 Z3038 127)⟩,⟨⟨(R u80 Z819 80),(R Z4845 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1734,(R Z5978 u68 68),Z1734,Z1734⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7539 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3454⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3795,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u24 Z1154 24),Z5281,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1962,Z6438,Z1962,Z1962⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z323,Z4332,Z323,Z323⟩,⟨Z1356,Z5537,Z1356,Z1356⟩,⟨Z2180,(R (R Z6831 u40 40) u68 68),Z2180,Z2180⟩,(R u24 Z2844 24)⟩,⟨⟨(R Z563 u76 76),(R (R Z4723 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z7160,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z906 u20 20),(R (R Z4881 u72 72) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1763,Z6058,Z1763,Z1763⟩,⟨(R u49 Z2495 49),(R Z7697 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3857,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),(R Z5423 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1994,Z6574,Z1994,Z1994⟩,(R u113 Z2720 113)⟩,⟨⟨Z429,(R Z4392 u103 103),Z429,Z429⟩,⟨Z1395,Z5579,Z1395,Z1395⟩,⟨Z2210,(R (R Z6859 u40 40) u68 68),Z2210,Z2210⟩,(R u49 Z2895 49)⟩,⟨⟨Z618,(R (R Z4776 u72 72) u103 103),Z618,Z618⟩,⟨(R u29 Z1564 29),(R (R Z5804 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2336 45),Z7254,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z960 u20 20),Z5111,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1820,(R Z6137 u40 40),Z1820,Z1820⟩,⟨(R u113 Z2520 113),Z7734,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1065,Z1065⟩,⟨Z1865,Z6254,Z1865,Z1865⟩,⟨(R u113 Z2556 113),Z7789,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z256,(R Z4024 u72 72),Z256,Z256⟩,⟨(R u93 Z1281 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6682,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2779⟩,⟨⟨Z502,(R (R Z4544 u60 60) u124 124),Z502,Z502⟩,⟨(R u84 Z1441 84),(R (R Z5644 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2240,(R Z6984 u40 40),Z2240,Z2240⟩,Z2992⟩,⟨⟨(R Z746 u16 16),(R (R Z4818 u72 72) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5860 u60 60) u124 124),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2395 45),Z7367,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1131,Z5228,Z1131,Z1131⟩,⟨(R Z1945 u40 40),Z6378,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2604 113),Z7835,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4196,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1337,Z5499,Z1337,Z1337⟩,⟨Z2159,(R Z6766 u68 68),Z2159,Z2159⟩,(R Z2811 u63 63)⟩,⟨⟨Z531,Z4668,Z531,Z531⟩,⟨(R u93 Z1490 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2290 u76 76),(R Z7099 u40 40),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4850 u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1749,(R (R Z5998 u40 40) u68 68),Z1749,Z1749⟩,⟨(R u128 Z2473 128),(R Z7543 u40 40),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1165,Z1165⟩,⟨Z1966,(R Z6502 u40 40),Z1966,Z1966⟩,(R u84 Z2664 84)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4338 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1360,(R (R Z5548 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2185,(R Z6839 u68 68),Z2185,Z2185⟩,Z2867⟩,⟨⟨(R u12 Z569 12),(R Z4755 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1527 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),(R Z7180 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1788,Z6074,Z1788,Z1788⟩,⟨(R u113 Z2507 113),Z7703,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3873,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u24 Z1205 24),Z5429,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2002 u40 40),Z6590,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2736⟩,⟨⟨(R u65 Z446 65),(R (R Z4411 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R (R Z5595 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2219,(R Z6865 u68 68),Z2219,Z2219⟩,(R u113 Z2933 113)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4799 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),(R Z7270 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3319⟩,⟨⟨(R u84 Z970 84),Z5122,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1827,Z6150,Z1827,Z1827⟩,⟨(R u49 Z2524 49),(R Z7742 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u68 68),Z6270,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2576 49),(R Z7799 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,(R (R (R Z4040 u60 60) u72 72) u124 124),Z267,Z267⟩,⟨(R u93 Z1293 93),Z5476,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6702,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2783⟩,⟨⟨(R Z506 u76 76),Z4584,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1468 29),Z5658,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2246 12),(R Z7011 u40 40),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4823 u60 60) u72 72) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5869 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),(R Z7375 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1141,Z5233,Z1141,Z1141⟩,⟨(R Z1950 u40 40),Z6394,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u113 Z2614 113)⟩,⟨⟨Z307,Z4240,Z307,Z307⟩,⟨Z1344,(R (R Z5506 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2171,(R Z6772 u68 68),Z2171,Z2171⟩,(R u127 Z2818 127)⟩,⟨⟨Z555,(R (R Z4700 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1496 93),Z5715,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z7121,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3158⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R Z6014 u68 68),Z1754,Z1754⟩,⟨(R u128 Z2478 128),(R Z7589 u40 40),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1187,(R (R Z5300 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1971,Z6534,Z1971,Z1971⟩,(R Z2675 u124 124)⟩,⟨⟨(R Z352 u103 103),(R (R Z4357 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1369,(R Z5562 u103 103),Z1369,Z1369⟩,⟨Z2189,(R Z6845 u68 68),Z2189,Z2189⟩,Z2872⟩,⟨⟨(R u12 Z579 12),(R Z4763 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1532 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),(R Z7219 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z926,(R Z4899 u72 72),Z926,Z926⟩,⟨Z1801,Z6090,Z1801,Z1801⟩,⟨(R u113 Z2511 113),(R Z7708 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3877,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1215 24),Z5439,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2073,(R Z6610 u40 40),Z2073,Z2073⟩,Z2750⟩,⟨⟨Z459,Z4452,Z459,Z459⟩,⟨Z1407,Z5603,Z1407,Z1407⟩,⟨Z2223,(R Z6893 u40 40),Z2223,Z2223⟩,Z2946⟩,⟨⟨Z671,(R Z4803 u72 72),Z671,Z671⟩,⟨(R u93 Z1591 93),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z7290,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3328⟩,⟨⟨Z980,(R (R Z5135 u60 60) u124 124),Z980,Z980⟩,⟨Z1834,Z6178,Z1834,Z1834⟩,⟨(R u49 Z2528 49),(R Z7746 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1030 84),Z5150,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1849,Z6206,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z7770 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3984 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R Z1224 u20 20) 24),Z5452,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6638,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2768⟩,⟨⟨(R u12 Z472 12),(R (R Z4504 u60 60) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1412,(R (R Z5622 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2233,Z6912,Z2233,Z2233⟩,(R Z2970 u60 60)⟩,⟨⟨(R u80 Z709 80),(R Z4809 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1606,(R (R Z5844 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u109 Z2365 109),Z7346,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1107 24),(R (R Z5190 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1905 109),Z6358,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),(R Z7808 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z282,Z4148,Z282,Z282⟩,⟨Z1322,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1322,Z1322⟩,⟨Z2145,(R (R Z6740 u40 40) u68 68),Z2145,Z2145⟩,Z2790⟩,⟨⟨(R Z511 u76 76),(R Z4624 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5685 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2257 12),(R Z7045 u40 40),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R u80 Z806 80),(R Z4834 u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5962 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7514 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,Z5245,Z1146,Z1146⟩,⟨Z1957,Z6426,Z1957,Z1957⟩,(R Z2649 u60 60)⟩,⟨⟨Z316,Z4316,Z316,Z316⟩,⟨Z1353,(R (R Z5529 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2177,(R (R Z6810 u40 40) u68 68),Z2177,Z2177⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z560 u76 76),(R (R Z4712 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1503 29),(R Z5728 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),(R Z7148 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3183⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4874 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1760,Z6038,Z1760,Z1760⟩,⟨(R u49 Z2492 49),Z7688,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),Z5419,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1976,Z6554,Z1976,Z1976⟩,(R u113 Z2713 113)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4376,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1390,(R (R Z5574 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2203,(R (R Z6856 u40 40) u68 68),Z2203,Z2203⟩,(R u128 Z2883 128)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4770 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1554 29),Z5798,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z7245,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3304 128)⟩,⟨⟨(R Z957 u20 20),Z5093,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1815,Z6126,Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z7716,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z5161,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1856,Z6238,Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R Z7774 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,(R Z3996 u72 72),Z247,Z247⟩,⟨(R u29 Z1255 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2090 45),Z6666,(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2776⟩,⟨⟨Z491,(R (R Z4541 u60 60) u124 124),Z491,Z491⟩,⟨(R u12 Z1419 12),(R Z5630 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2237,Z6948,Z2237,Z2237⟩,Z2989⟩,⟨⟨Z715,(R Z4815 u72 72),Z715,Z715⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5850 u60 60) u124 124),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2384 45),Z7351,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z5214 u103 103),Z1114,Z1114⟩,⟨Z1924,(R Z6370 u40 40),Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z7823,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,(R (R Z4180 u60 60) u124 124),Z292,Z292⟩,⟨Z1330,(R (R Z5491 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2154,(R (R Z6756 u40 40) u68 68),Z2154,Z2154⟩,Z2806⟩,⟨⟨(R u12 Z518 12),Z4656,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1486 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,Z7061,Z2273,Z2273⟩,Z3041⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1735,(R Z5986 u68 68),Z1735,Z1735⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7540 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3456⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u24 Z1155 24),(R (R Z5282 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1963,Z6442,Z1963,Z1963⟩,(R (R Z2653 u20 20) u60 60)⟩,⟨⟨Z340,Z4333,Z340,Z340⟩,⟨Z1357,Z5538,Z1357,Z1357⟩,⟨Z2182,(R Z6832 u68 68),Z2182,Z2182⟩,(R u24 Z2847 24)⟩,⟨⟨Z564,(R (R Z4724 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1508 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z7164,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨(R Z907 u20 20),(R Z4885 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨(R u49 Z2497 49),Z7698,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3506⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3861,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1200,Z5424,Z1200,Z1200⟩,⟨Z1996,Z6578,Z1996,Z1996⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z434 65),Z4400,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R (R Z5581 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2212,(R (R Z6860 u40 40) u68 68),Z2212,Z2212⟩,(R u113 Z2921 113)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4780 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),Z5807,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),(R Z7257 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u84 Z967 84),(R (R Z5112 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,(R Z6138 u40 40),Z1821,Z1821⟩,⟨(R u113 Z2521 113),Z7735,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z5173,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u68 68),Z6258,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2557 113),Z7794,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,(R Z4032 u72 72),Z261,Z261⟩,⟨(R u93 Z1286 93),Z5471,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6683,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2780⟩,⟨⟨Z503,Z4556,Z503,Z503⟩,⟨(R u84 Z1444 84),(R (R Z5647 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2241,Z6985,Z2241,Z2241⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z747 u16 16),(R Z4820 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,(R (R Z5863 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u45 Z2397 45),(R Z7370 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1138,Z5230,Z1138,Z1138⟩,⟨(R Z1946 u40 40),Z6382,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2605 113),Z7844,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4200,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,(R (R Z5500 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2164,(R Z6768 u68 68),Z2164,Z2164⟩,(R Z2812 u63 63)⟩,⟨⟨Z550,(R (R Z4684 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1491 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z7101,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3045⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4854 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1750,(R Z6002 u68 68),Z1750,Z1750⟩,⟨(R u80 Z2474 80),(R Z7544 u40 40),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1166,(R Z5290 u103 103),Z1166,Z1166⟩,⟨Z1967,Z6514,Z1967,Z1967⟩,(R u84 Z2667 84)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4340 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1364,Z5553,Z1364,Z1364⟩,⟨Z2186,(R (R Z6840 u40 40) u68 68),Z2186,Z2186⟩,(R u128 Z2868 128)⟩,⟨⟨(R u12 Z573 12),(R Z4757 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1528 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z7181,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,Z6078,Z1789,Z1789⟩,⟨(R u113 Z2508 113),(R Z7705 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3874,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 Z1209 24),Z5434,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2067,Z6594,Z2067,Z2067⟩,Z2742⟩,⟨⟨(R u65 Z447 65),(R (R Z4412 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z5599,Z1403,Z1403⟩,⟨Z2220,(R Z6866 u68 68),Z2220,Z2220⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4800 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),Z7275,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3320⟩,⟨⟨(R u84 Z971 84),Z5123,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1828,Z6154,Z1828,Z1828⟩,⟨(R u49 Z2525 49),(R Z7743 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u68 68),Z6274,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u49 Z2577 49),(R Z7800 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z268,(R Z4044 u72 72),Z268,Z268⟩,⟨(R u93 Z1299 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R Z6720 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2784⟩,⟨⟨(R Z507 u76 76),Z4596,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2249 12),(R Z7013 u40 40),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u80 Z757 80),(R Z4824 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5875 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7380,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R Z5239 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1951,Z6410,Z1951,Z1951⟩,(R u113 Z2615 113)⟩,⟨⟨Z308,(R (R Z4243 u60 60) u124 124),Z308,Z308⟩,⟨Z1345,Z5514,Z1345,Z1345⟩,⟨Z2173,(R Z6795 u68 68),Z2173,Z2173⟩,Z2820⟩,⟨⟨Z556,Z4702,Z556,Z556⟩,⟨(R (R u93 Z1499 93) u125 125),Z5720,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2297 45),(R Z7129 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4866 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R Z6018 u68 68),Z1755,Z1755⟩,⟨(R u80 Z2479 80),(R Z7597 u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1190,(R (R Z5304 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1972,(R Z6538 u40 40),Z1972,Z1972⟩,Z2681⟩,⟨⟨Z354,(R (R Z4358 u60 60) u124 124),Z354,Z354⟩,⟨Z1380,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1380,Z1380⟩,⟨Z2191,(R (R Z6848 u40 40) u68 68),Z2191,Z2191⟩,(R u128 Z2874 128)⟩,⟨⟨(R u12 Z580 12),(R Z4764 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1533 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7224,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z927,(R (R (R Z4901 u60 60) u72 72) u124 124),Z927,Z927⟩,⟨Z1811,Z6094,Z1811,Z1811⟩,⟨(R u113 Z2512 113),(R Z7709 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩⟩,⟨⟨⟨Z218,Z3878,Z218,Z218⟩,⟨(R u24 Z1216 24),(R (R Z5440 u60 60) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2077 u103 103),(R Z6614 u40 40),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2751⟩,⟨⟨(R u12 Z460 12),(R (R Z4460 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1408,Z5604,Z1408,Z1408⟩,⟨Z2224,Z6894,Z2224,Z2224⟩,Z2953⟩,⟨⟨(R Z693 u16 16),(R Z4804 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2361 109),(R Z7312 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3331⟩,⟨⟨Z988,Z5139,Z988,Z988⟩,⟨Z1838,Z6182,Z1838,Z1838⟩,⟨(R u49 Z2529 49),Z7748,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R Z5154 u60 60) u124 124),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1850,Z6210,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z7771 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3990 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R Z1226 u20 20) 24),(R Z5456 u103 103),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R Z2082 u72 72),Z6654,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2769⟩,⟨⟨(R u12 Z475 12),Z4520,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1413,(R Z5627 u103 103),Z1413,Z1413⟩,⟨Z2234,Z6921,Z2234,Z2234⟩,Z2978⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u24 Z1617 24),Z5845,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2381,Z7347,Z2381,Z2381⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1108 24),Z5208,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1906 109),Z6362,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),(R Z7810 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z283,(R Z4160 u103 103),Z283,Z283⟩,⟨Z1323,(R Z5486 u103 103),Z1323,Z1323⟩,⟨Z2150,(R Z6741 u68 68),Z2150,Z2150⟩,Z2793⟩,⟨⟨Z512,(R (R (R Z4639 u60 60) u103 103) u124 124),Z512,Z512⟩,⟨(R u29 Z1483 29),Z5688,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2260 12),Z7046,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3025 u63 63)⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1712,(R Z5966 u68 68),Z1712,Z1712⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7523 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z5253,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,Z6430,Z1960,Z1960⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨Z320,Z4319,Z320,Z320⟩,⟨Z1354,Z5530,Z1354,Z1354⟩,⟨Z2178,(R Z6829 u68 68),Z2178,Z2178⟩,Z2840⟩,⟨⟨(R Z561 u76 76),Z4713,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1504 29),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),(R Z7149 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z883,(R (R Z4876 u72 72) u103 103),Z883,Z883⟩,⟨Z1761,Z6046,Z1761,Z1761⟩,⟨(R u49 Z2493 49),(R Z7689 u40 40),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3850,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),Z5420,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1989,Z6562,Z1989,Z1989⟩,(R u113 Z2714 113)⟩,⟨⟨Z406,Z4384,Z406,Z406⟩,⟨Z1393,Z5577,Z1393,Z1393⟩,⟨Z2204,(R (R Z6857 u40 40) u68 68),Z2204,Z2204⟩,(R Z2889 u88 88)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4771 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5799 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z7246,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3305 128)⟩,⟨⟨(R Z958 u20 20),(R (R Z5099 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1817 u103 103),Z6130,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),Z7725,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R Z5162 u60 60) u124 124),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1858,Z6242,Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z7776,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z249,(R Z4012 u72 72),Z249,Z249⟩,⟨(R u29 Z1266 29),Z5464,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2095 45),Z6674,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2777⟩,⟨⟨Z492,(R (R Z4542 u60 60) u124 124),Z492,Z492⟩,⟨(R u12 Z1425 12),Z5633,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2238,(R Z6951 u40 40),Z2238,Z2238⟩,Z2990⟩,⟨⟨Z722,(R Z4816 u72 72),Z722,Z722⟩,⟨(R u80 Z1644 80),(R (R Z5854 u60 60) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2386 45),(R Z7354 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,Z5218,Z1127,Z1127⟩,⟨Z1931,(R Z6371 u40 40),Z1931,Z1931⟩,⟨(R u113 Z2602 113),Z7825,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z4184,Z293,Z293⟩,⟨Z1335,Z5492,Z1335,Z1335⟩,⟨Z2156,(R Z6757 u68 68),Z2156,Z2156⟩,(R Z2809 u63 63)⟩,⟨⟨(R u12 Z519 12),Z4660,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1487 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2279,Z7084,Z2279,Z2279⟩,(R u127 Z3042 127)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4847 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1736,(R Z5990 u68 68),Z1736,Z1736⟩,⟨(R u80 Z2468 80),(R Z7541 u40 40),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1158 24),(R Z5287 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1964,Z6494,Z1964,Z1964⟩,(R (R Z2654 u20 20) u60 60)⟩,⟨⟨Z343,Z4334,Z343,Z343⟩,⟨Z1358,(R (R Z5539 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2183,(R Z6833 u68 68),Z2183,Z2183⟩,(R u24 Z2853 24)⟩,⟨⟨(R u12 Z567 12),(R Z4753 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1509 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),Z7165,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z908,(R (R (R Z4886 u60 60) u72 72) u124 124),Z908,Z908⟩,⟨Z1770,Z6066,Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z7699,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3866,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u24 Z1203 24),Z5426,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1999 u40 40),Z6582,(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z440 65),Z4404,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R (R Z5584 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2217,(R (R Z6861 u40 40) u68 68),Z2217,Z2217⟩,(R u113 Z2927 113)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5808 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),(R Z7265 u40 40),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3317⟩,⟨⟨(R u84 Z968 84),Z5113,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1822,Z6142,Z1822,Z1822⟩,⟨Z2522,Z7738,Z2522,Z2522⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1867 u68 68),(R Z6262 u40 40),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2558 113),(R Z7797 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,(R (R (R Z4038 u60 60) u72 72) u124 124),Z262,Z262⟩,⟨(R u93 Z1287 93),(R Z5473 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6690,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2781⟩,⟨⟨Z504,Z4576,Z504,Z504⟩,⟨(R u84 Z1450 84),(R (R Z5650 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2242,Z6987,Z2242,Z2242⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z748 u16 16),(R Z4821 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5864,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),(R Z7372 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1139,Z5231,Z1139,Z1139⟩,⟨(R Z1947 u40 40),Z6386,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2612 113),Z7846,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z298,(R Z4224 u103 103),Z298,Z298⟩,⟨Z1342,Z5501,Z1342,Z1342⟩,⟨Z2165,(R Z6770 u68 68),Z2165,Z2165⟩,(R u127 Z2815 127)⟩,⟨⟨Z551,Z4688,Z551,Z551⟩,⟨(R u93 Z1493 93),Z5711,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z7118,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4855 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1751,(R Z6006 u68 68),Z1751,Z1751⟩,⟨(R u80 Z2476 80),Z7559,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R (R Z5295 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1968,Z6518,Z1968,Z1968⟩,(R u84 Z2670 84)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4344,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1367,(R (R Z5556 u60 60) u124 124),Z1367,Z1367⟩,⟨Z2187,(R Z6841 u68 68),Z2187,Z2187⟩,Z2869⟩,⟨⟨(R u12 Z574 12),(R Z4759 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1529 93),Z5759,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),(R Z7207 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u84 Z923 84),(R Z4896 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1799,Z6082,Z1799,Z1799⟩,⟨(R u113 Z2509 113),(R Z7706 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3547⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u24 Z1210 24),Z5436,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2068,(R Z6602 u40 40),Z2068,Z2068⟩,Z2748⟩,⟨⟨(R u65 Z452 65),Z4436,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R Z5600 u103 103),Z1404,Z1404⟩,⟨Z2221,(R Z6876 u68 68),Z2221,Z2221⟩,(R u113 Z2939 113)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4801 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2358 109),Z7284,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3326⟩,⟨⟨(R u84 Z972 84),(R (R Z5124 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1832,Z6158,Z1832,Z1832⟩,⟨(R u49 Z2526 49),(R Z7744 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,Z5185,Z1091,Z1091⟩,⟨Z1871,Z6278,Z1871,Z1871⟩,⟨(R u49 Z2578 49),(R Z7801 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z269,Z4130,Z269,Z269⟩,⟨Z1304,Z5479,Z1304,Z1304⟩,⟨Z2133,(R (R Z6723 u40 40) u68 68),Z2133,Z2133⟩,Z2785⟩,⟨⟨(R Z508 u76 76),Z4608,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2251 12),Z7017,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2999⟩,⟨⟨(R u80 Z759 80),(R Z4827 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5879,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),Z7390,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5242,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1953,Z6414,Z1953,Z1953⟩,(R u113 Z2616 113)⟩,⟨⟨Z309,(R (R Z4244 u60 60) u124 124),Z309,Z309⟩,⟨Z1347,Z5517,Z1347,Z1347⟩,⟨Z2174,(R (R Z6798 u40 40) u68 68),Z2174,Z2174⟩,(R u127 Z2822 127)⟩,⟨⟨Z557,Z4704,Z557,Z557⟩,⟨Z1500,(R (R Z5722 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2299 45),Z7133,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4868 u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R Z6022 u68 68),Z1756,Z1756⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7599,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1191,(R (R Z5307 u60 60) u124 124),Z1191,Z1191⟩,⟨Z1973,Z6542,Z1973,Z1973⟩,(R u49 Z2682 49)⟩,⟨⟨(R u24 Z356 24),(R (R Z4359 u60 60) u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1381,(R Z5564 u103 103),Z1381,Z1381⟩,⟨Z2197,(R Z6849 u68 68),Z2197,Z2197⟩,(R u128 Z2877 128)⟩,⟨⟨(R u12 Z581 12),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1534 93),(R Z5792 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z7239,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z929,(R (R Z5070 u60 60) u124 124),Z929,Z929⟩,⟨(R Z1812 u103 103),Z6106,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),(R Z7710 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1217 24),Z5441,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6618 u40 40),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2754⟩,⟨⟨Z465,Z4494,Z465,Z465⟩,⟨Z1409,(R (R Z5605 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2225,Z6898,Z2225,Z2225⟩,Z2964⟩,⟨⟨(R Z694 u16 16),(R (R Z4805 u72 72) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5833 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),Z7323,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3335⟩,⟨⟨(R u84 Z1017 84),Z5141,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1845,Z6194,Z1845,Z1845⟩,⟨(R u49 Z2530 49),Z7751,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5155,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1852,Z6214,Z1852,Z1852⟩,⟨(R u113 Z2551 113),(R Z7772 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3991 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R Z1227 u20 20) 24),Z5459,(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2083,Z6658,Z2083,Z2083⟩,Z2770⟩,⟨⟨Z476,Z4534,Z476,Z476⟩,⟨Z1414,(R Z5628 u103 103),Z1414,Z1414⟩,⟨Z2235,(R Z6924 u40 40),Z2235,Z2235⟩,Z2979⟩,⟨⟨(R u80 Z711 80),(R Z4811 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5847 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2382,Z7349,Z2382,Z2382⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1109 24),Z5210,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u109 Z1917 109),Z6366,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),Z7818,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z4176,Z290,Z290⟩,⟨Z1327,Z5489,Z1327,Z1327⟩,⟨Z2151,(R Z6748 u68 68),Z2151,Z2151⟩,Z2797⟩,⟨⟨(R u12 Z513 12),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1484 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2269,Z7057,Z2269,Z2269⟩,(R u127 Z3037 127)⟩,⟨⟨(R u80 Z813 80),(R Z4836 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1723,(R Z5974 u68 68),Z1723,Z1723⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7531 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R (R Z5265 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1961,Z6434,Z1961,Z1961⟩,(R Z2651 u20 20)⟩,⟨⟨Z321,Z4328,Z321,Z321⟩,⟨Z1355,(R Z5534 u103 103),Z1355,Z1355⟩,⟨Z2179,(R Z6830 u68 68),Z2179,Z2179⟩,Z2841⟩,⟨⟨(R Z562 u76 76),Z4716,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),Z5733,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),(R Z7150 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z904 u20 20),(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1762,Z6050,Z1762,Z1762⟩,⟨(R u49 Z2494 49),Z7691,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),Z5422,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1990,(R Z6570 u40 40),Z1990,Z1990⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z408 1),Z4388,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,(R (R Z5578 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2209,(R (R Z6858 u40 40) u68 68),Z2209,Z2209⟩,Z2893⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4775 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1556 29),Z5800,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2335 45),(R Z7249 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z959 u20 20),Z5100,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,Z6134,Z1818,Z1818⟩,⟨(R u113 Z2518 113),(R Z7733 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z5163,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1861,Z6250,Z1861,Z1861⟩,⟨(R u113 Z2555 113),Z7779,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z250,(R Z4016 u72 72),Z250,Z250⟩,⟨(R u29 Z1267 29),Z5466,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2096 45),Z6681,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2778⟩,⟨⟨Z495,(R (R Z4543 u60 60) u124 124),Z495,Z495⟩,⟨Z1440,(R (R Z5635 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2239,Z6982,Z2239,Z2239⟩,Z2991⟩,⟨⟨Z724,(R Z4817 u72 72),Z724,Z724⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5857 u60 60) u124 124),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2393 45),(R Z7362 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3370⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R (R Z5219 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1943,Z6374,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z7830,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4194,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1336,(R (R Z5496 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2158,(R Z6761 u68 68),Z2158,Z2158⟩,Z2810⟩,⟨⟨(R u12 Z522 12),(R (R Z4664 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1489 93),Z5700,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2289 u124 124),(R Z7087 u40 40),(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4849 u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1737,(R Z5994 u68 68),Z1737,Z1737⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z7542 u40 40),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,(R Z5288 u103 103),Z1160,Z1160⟩,⟨Z1965,Z6498,Z1965,Z1965⟩,(R u84 Z2661 84)⟩,⟨⟨(R Z347 u72 72),Z4336,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1359,Z5540,Z1359,Z1359⟩,⟨Z2184,(R Z6834 u68 68),Z2184,Z2184⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u12 Z568 12),(R Z4754 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1510 29),Z5745,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2318 109),Z7177,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u84 Z920 84),(R Z4887 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1784,(R Z6070 u40 40),Z1784,Z1784⟩,⟨(R u113 Z2506 113),Z7702,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3868,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u24 Z1204 24),(R (R Z5428 u60 60) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2001 u40 40),Z6586,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2734⟩,⟨⟨(R u65 Z441 65),Z4408,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,Z5593,Z1401,Z1401⟩,⟨Z2218,(R Z6863 u68 68),Z2218,Z2218⟩,(R u113 Z2928 113)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4782 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1580 93),Z5809,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2339 45),(R Z7267 u40 40),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3318⟩,⟨⟨(R u84 Z969 84),(R Z5119 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1826,Z6146,Z1826,Z1826⟩,⟨(R u49 Z2523 49),(R Z7741 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5176,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1868 u68 68),Z6266,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2575,(R Z7798 u40 40),Z2575,Z2575⟩⟩,⟨⟨Z263,(R (R (R Z4039 u60 60) u72 72) u124 124),Z263,Z263⟩,⟨(R u93 Z1292 93),Z5474,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6694,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2782⟩,⟨⟨Z505,(R (R Z4580 u60 60) u124 124),Z505,Z505⟩,⟨(R (R Z1462 u76 76) u124 124),Z5653,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2243,(R Z7009 u40 40),Z2243,Z2243⟩,(R Z2995 u124 124)⟩,⟨⟨(R u80 Z755 80),(R Z4822 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5866 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7374 u40 40),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,(R (R Z5232 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z1948 u40 40),Z6390,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u113 Z2613 113)⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨Z1343,(R (R Z5503 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2170,(R (R Z6771 u40 40) u68 68),Z2170,Z2170⟩,Z2817⟩,⟨⟨Z554,(R (R Z4699 u60 60) u124 124),Z554,Z554⟩,⟨(R u93 Z1494 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7120 u40 40),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,(R Z6010 u68 68),Z1753,Z1753⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7580 u40 40),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1186,Z5298,Z1186,Z1186⟩,⟨Z1969,Z6526,Z1969,Z1969⟩,(R u84 Z2673 84)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4356,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1368,(R Z5561 u103 103),Z1368,Z1368⟩,⟨Z2188,(R Z6842 u68 68),Z2188,Z2188⟩,(R u128 Z2871 128)⟩,⟨⟨(R u12 Z575 12),(R Z4761 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1531 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),Z7212,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u84 Z924 84),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1800,Z6086,Z1800,Z1800⟩,⟨(R u113 Z2510 113),(R Z7707 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1211 24),Z5438,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2070,(R Z6606 u40 40),Z2070,Z2070⟩,Z2749⟩,⟨⟨Z455,Z4444,Z455,Z455⟩,⟨Z1406,Z5601,Z1406,Z1406⟩,⟨Z2222,Z6890,Z2222,Z2222⟩,(R Z2942 u125 125)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4802 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z7285,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3327⟩,⟨⟨Z979,Z5125,Z979,Z979⟩,⟨Z1833,Z6162,Z1833,Z1833⟩,⟨(R u49 Z2527 49),(R Z7745 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z5187 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u45 Z1873 45),Z6282,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),(R Z7803 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z4132,Z270,Z270⟩,⟨Z1307,(R Z5481 u103 103),Z1307,Z1307⟩,⟨Z2136,(R Z6724 u68 68),Z2136,Z2136⟩,Z2786⟩,⟨⟨(R Z509 u76 76),(R (R Z4612 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z5677 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2253,Z7029,Z2253,Z2253⟩,Z3015⟩,⟨⟨Z768,(R (R Z4830 u72 72) u103 103),Z768,Z768⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5954 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7395,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5243,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1954,(R Z6418 u40 40),Z1954,Z1954⟩,(R u113 Z2617 113)⟩,⟨⟨Z310,Z4248,Z310,Z310⟩,⟨Z1349,(R (R Z5518 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2175,(R Z6799 u68 68),Z2175,Z2175⟩,(R u127 Z2828 127)⟩,⟨⟨Z558,(R (R Z4710 u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1501 29),Z5723,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),(R Z7145 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4872 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1757,Z6030,Z1757,Z1757⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7605 u40 40),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3843,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z5308,Z1193,Z1193⟩,⟨Z1974,Z6546,Z1974,Z1974⟩,(R u49 Z2687 49)⟩,⟨⟨(R u24 Z359 24),(R (R Z4360 u60 60) u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1382,Z5566,Z1382,Z1382⟩,⟨Z2198,(R Z6850 u68 68),Z2198,Z2198⟩,Z2878⟩,⟨⟨(R u12 Z585 12),(R Z4766 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1535 93),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),(R Z7240 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z934,Z5088,Z934,Z934⟩,⟨(R Z1813 u103 103),Z6114,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),Z7714,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1221 24),(R Z5446 u103 103),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6630,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2757⟩,⟨⟨(R u12 Z470 12),Z4496,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1410,Z5606,Z1410,Z1410⟩,⟨Z2229,(R Z6909 u40 40),Z2229,Z2229⟩,Z2965⟩,⟨⟨(R Z695 u16 16),(R Z4806 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2363 109),Z7344,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3337⟩,⟨⟨(R u84 Z1019 84),Z5143,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1846,Z6198,Z1846,Z1846⟩,⟨(R u49 Z2531 49),Z7761,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30795 ok30795)
