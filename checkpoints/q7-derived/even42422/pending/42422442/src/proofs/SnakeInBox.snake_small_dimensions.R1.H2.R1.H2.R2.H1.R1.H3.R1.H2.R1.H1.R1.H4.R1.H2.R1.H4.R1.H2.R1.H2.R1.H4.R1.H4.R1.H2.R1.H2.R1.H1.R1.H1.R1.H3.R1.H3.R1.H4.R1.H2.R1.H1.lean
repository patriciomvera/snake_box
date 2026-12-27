import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s30655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 6641539521041959993372) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309039) (lf 116561655005256) (lf 4228309039) (lf 4228309039)) (node (lf 794719) (lf 130855172161606) (lf 794719) (lf 794719))) (node (node (lf 2751668233) (lf 3309929) (lf 2751668233) (lf 2751668233)) (node (lf 11068532865973856059428) (lf 6715371534432717832222) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 90169080578056) (lf 57729259986953) (lf 57729259986953)) (lf 16443613413)) (node (node (lf 14161191059) (lf 774711505823563816) (lf 14161191059) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 819747496258879528) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 7674737324360576057356) (lf 6510223433) (lf 6510223433)) (lf 1958063)) (node (node (lf 48932092846089) (lf 15033983072) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953443865) (lf 864786791067549742) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 7969822183543728963604) (lf 1777753) (lf 1777753)) (lf 3162371))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 6715389547731715719196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11806492703664705601592) (lf 138553498501216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976450695256) (lf 15570305128) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 5033287691) (lf 3416479) (lf 5033287691) (lf 5033287691)) (node (lf 61026049810471) (lf 7895990176750040891422) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035271) (lf 738665114269679624) (lf 128107132035271) (lf 128107132035271)) (lf 16577798375)) (node (node (lf 99516339658901) (lf 864785697394393132) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 7896161319033439420456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 91268994875406) (lf 64327403610133) (lf 64327403610133)) (lf 16443662515)) (node (node (lf 972861642219094152) (lf 8264852997332330070040) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864792845495894168) (lf 138550143057966) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 119311441764505) (lf 135249997512726) (lf 119311441764505) (lf 119311441764505)) (lf 3457297))) (node (node (node (lf 11074084997) (lf 3408207) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 810733699934355484) (lf 11342766245) (lf 11342766245)) (node (lf 55531042086981) (lf 11006861348) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 8781695104366632828964) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 94567463469188) (lf 954852741401444376) (lf 94567463469188) (lf 94567463469188)) (node (lf 131403384938639) (lf 7822284265248361283614) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 8560262102494514708488) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15638241481)) (node (node (lf 47832447000599) (lf 13087653934) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 7084369473998944649260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 8560036925811680657422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1135041812513849524)) (node (node (lf 85837127663780156267462668) (lf 8264925054926368129048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 123157382692916) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 11006902308) (lf 778323) (lf 778323)) (lf 3359007))) (node (node (node (lf 4764917767) (lf 3539291) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160329) (lf 9298059818845317169180) (lf 128105521160329) (lf 128105521160329)) (node (lf 118210990497927) (lf 118755846742104) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 7969930296323065118788) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95668115988618) (lf 1008913529384468508) (lf 95668115988618) (lf 95668115988618)) (node (lf 16308936883) (lf 138549069316126) (lf 16308936883) (lf 16308936883)) (node (lf 7449747471) (lf 91268860657676) (lf 7449747471) (lf 7449747471)) (lf 13429788191944845590604)) (node (node (lf 6715326495144419672198) (lf 12886237248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 1135001672419475500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 7674521155976508391444) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672658288700)) (node (node (lf 999903581552459926) (lf 8265042148516679974936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107741) (lf 138550679928886) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 129754720993336) (lf 8389402717) (lf 8389402717)) (lf 3391789)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 7895918118056491204636) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 1008922871206674508) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 127557308317776) (lf 778271) (lf 778271))) (node (node (lf 92919001325701) (lf 3162479) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611234469) (lf 8264898036627138740254) (lf 11611234469) (lf 11611234469)) (node (lf 57730333745221) (lf 108860778528776) (lf 57730333745221) (lf 57730333745221)) (lf 16443547813)) (node (node (lf 1220629) (lf 810740302842593320) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 864783492532666408) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 9002983962463372509196) (lf 5839167571) (lf 5839167571)) (lf 16040927441)) (node (node (lf 10330573028832560971784) (lf 6715317487938654404632) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107974313) (lf 9298023799943902789678) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348809) (lf 7305793440084505690132) (lf 53332287348809) (lf 53332287348809)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 7895981168451274506268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441222253865304120) (lf 1044920334828765192) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 123710025179345) (lf 135255903092846) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 7084360459103108497438) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 7674674271766769500168) (lf 128106595147913) (lf 128106595147913)) (lf 16040911047)) (node (node (lf 99516339626117) (lf 1008900885470511148) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 123156577386536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 114358739402766) (lf 134704738771155) (lf 134704738771155)) (lf 2007157)) (node (node (lf 237595) (lf 7379454317788934766616) (lf 237595) (lf 237595)) (node (lf 499755) (lf 8265006135112823734324) (lf 499755) (lf 499755)) (node (lf 123709622493385) (lf 972859991474765846) (lf 123709622493385) (lf 123709622493385)) (lf 3277077))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 11342766217) (lf 7084369465202851627036) (lf 11342766217) (lf 11342766217)) (node (lf 97926681079912863791333380) (lf 15570526312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 8560118003799113007142) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 734173611149213724) (lf 1171471) (lf 1171471)) (node (lf 1433769) (lf 109961766567966) (lf 1433769) (lf 1433769)) (node (lf 630859) (lf 6051171644292049518604) (lf 630859) (lf 630859)) (lf 7449976939)) (node (node (lf 118207768879251) (lf 954862087988478004) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 8264961094718503436332) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 9002839848374808018958) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 990895282651873428) (lf 8264952076524132401176) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1400987) (lf 8265006136212335362102) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 114360350015526) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 10469605404) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 9002641686692668473352) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 8560226107782356140102) (lf 7047258181) (lf 7047258181))) (node (node (lf 5435940877) (lf 878294296917508126) (lf 5435940877) (lf 5435940877)) (node (lf 1482805) (lf 94569274638376) (lf 1482805) (lf 1482805)) (node (lf 12322848423588385046542) (lf 114358605185036) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 13429788191944442740780)) (node (node (lf 7896026205551489900678) (lf 1135017068199903304) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 123156845821996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 114359142055956) (lf 122610110881943) (lf 122610110881943)) (lf 139104597409980)) (node (node (lf 319523) (lf 10201169944) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 1008911876090331200) (lf 16980123837) (lf 16980123837)) (node (lf 6241820701) (lf 108864805060676) (lf 6241820701) (lf 6241820701)) (lf 3359023)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 6346436651858344083484) (lf 1368103) (lf 1368103)) (node (lf 1564855) (lf 15033172044) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 135253889826896) (lf 1827031) (lf 1827031))) (node (node (lf 900803497552822404) (lf 3195253) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12684992677) (lf 774706002426953758) (lf 12684992677) (lf 12684992677)) (node (lf 48933703852041) (lf 129751499767816) (lf 48933703852041) (lf 48933703852041)) (lf 7986815079)) (node (node (lf 46732801187861) (lf 92369916100648) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 900812289551695912) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309199059) (lf 6051198666989325418510) (lf 16309199059) (lf 16309199059)) (lf 1941713)) (node (node (lf 101715094462601) (lf 6198817661073102192664) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703145) (lf 1008901980485681198) (lf 106115288703145) (lf 106115288703145)) (node (lf 48933972287513) (lf 7969885233938512265236) (lf 48933972287513) (lf 48933972287513)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 6715398554930970476572) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 9396248588) (lf 565315) (lf 565315)) (node (lf 123709958095064) (lf 6789149506826970382372) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 3020136461) (lf 734172511369134104) (lf 3020136461) (lf 3020136461)) (node (lf 11142328850567594819598) (lf 9297969747952281223198) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119310502109321) (lf 7674728314962298044424) (lf 119310502109321) (lf 119310502109321)) (lf 15503777959)) (node (node (lf 7822122132367603810436) (lf 810743601377476654) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638441930791) (lf 7895990184446622285868) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237781) (lf 130851414065166) (lf 121510599237781) (lf 121510599237781)) (lf 13724904574675183108148)) (node (node (lf 1302683) (lf 6715389545532692463640) (lf 1302683) (lf 1302683)) (node (lf 516123) (lf 954862082686812212) (lf 516123) (lf 516123)) (node (lf 1008925627905638600) (lf 108862657576996) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3408153))) (node (node (node (lf 1105927) (lf 3178841) (lf 1105927) (lf 1105927)) (node (lf 11342749833) (lf 8264961085922410414108) (lf 11342749833) (lf 11342749833)) (node (lf 1026937276696404162) (lf 16510050422) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892547) (lf 1044926381605847078) (lf 1892547) (lf 1892547))) (node (node (lf 385039) (lf 783715955829489692) (lf 385039) (lf 385039)) (node (lf 1581229) (lf 10603823134) (lf 1581229) (lf 1581229)) (node (lf 44535388872717) (lf 6789068428839538032652) (lf 44535388872717) (lf 44535388872717)) (lf 15906726059)) (node (node (lf 100615582834823) (lf 864791194952532022) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015777091735) (lf 7896071249239915102252) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254343) (lf 8560172033800502018062) (lf 65426915254343) (lf 65426915254343)) (lf 16577781943)) (node (node (lf 10551816850382935736334) (lf 7379517368183718068248) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 963870381587398710) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 130853024677926) (lf 1810587) (lf 1810587)) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 9298113862040845713436) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 6124958618387998687240) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 8560262142076933308496) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225023080049508360) (lf 878297595452440606) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 29140480991253) (lf 7895990182247599030312) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448841) (lf 130851279847436) (lf 5436448841) (lf 5436448841)) (lf 15906676909)) (node (node (lf 31337759301653) (lf 1597516) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813353) (lf 810743595539005486) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 135249863294996) (lf 118211661586583) (lf 118211661586583)) (lf 16510730462)) (node (node (lf 1466531) (lf 9298113859841822457880) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 116561118134336) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 129755526299716) (lf 15101305045) (lf 15101305045)) (lf 3522863)))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 8264898035527627112476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 70925010313297) (lf 135254426697816) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 900812294652502148) (lf 3187075) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15906218125) (lf 9297933719155262193694) (lf 15906218125) (lf 15906218125)) (node (lf 119310502125765) (lf 9127854088) (lf 119310502125765) (lf 119310502125765)) (lf 7449927719)) (node (node (lf 99516071190675) (lf 783720904101576748) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 109962437656616) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369477) (lf 7969669057857863204878) (lf 48933972369477) (lf 48933972369477)) (lf 7852679219)) (node (node (lf 119307280490633) (lf 6715326495137909162008) (lf 119307280490633) (lf 119307280490633)) (node (lf 7084382990303170461848) (lf 117659421818926) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 12691792317210438467608) (lf 91269531746326) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 8264925057125391384604) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 747675606019432462) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 8560118002699601379364) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 810737553325326360) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745419407) (lf 8264961087021922041886) (lf 11745419407) (lf 11745419407)) (node (lf 128107132035209) (lf 7969885227341442498568) (lf 128107132035209) (lf 128107132035209)) (lf 13282128667113555558440)) (node (node (lf 7822230220957885309060) (lf 878307492130979886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 30239992635415) (lf 7822230229749414133804) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206549) (lf 6125057700878335901710) (lf 134705007206549) (lf 134705007206549)) (lf 139104664461493)) (node (node (lf 10478020865789331144716) (lf 8264916047727113371672) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564861) (lf 8265096207105371308084) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 129753378816036) (lf 778333) (lf 778333)) (lf 3391773))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 8265006121918684200988) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026937276495052932) (lf 972891879123910736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 1044936277210497080) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911367) (lf 864780749122306076) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 100344237589254090412032012) (lf 9002677717688710758412) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613)) (node (node (lf 118208171532435) (lf 105564055633984) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 954857684640301100) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 9002902898769591320590) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1007731)) (node (node (lf 105014031999119) (lf 9297978751853001097240) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 116560447045686) (lf 4094074909) (lf 4094074909)) (node (lf 999920077649821850) (lf 108863999754296) (lf 999920077649821850) (lf 999920077649821850)) (lf 3162407))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 9298167905236374257692) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 8559928836122088685576) (lf 57729796874311) (lf 57729796874311)) (lf 15906709733)) (node (node (lf 1543675923) (lf 89620801486878) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 8264952085320225423400) (lf 64325255864357) (lf 64325255864357)) (node (lf 663625) (lf 738667313292935180) (lf 663625) (lf 663625)) (lf 1957999)) (node (node (lf 48932092846103) (lf 14228676692) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772715033) (lf 819750794793762862) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002144061571222) (lf 7305658332095684329492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135255903944894)) (node (node (lf 88255274414891845003001860) (lf 9298167903037351002136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 9298167925027583557696) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 114362497499206) (lf 14832803997) (lf 14832803997)) (lf 3359031))))) (node (node (node (node (node (lf 286727) (lf 3211577) (lf 286727) (lf 286727)) (node (lf 99517413499013) (lf 7084261378811794538524) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 123158724870216) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 134153707094086) (lf 6510338079) (lf 6510338079))) (node (node (lf 4899151881) (lf 3342697) (lf 4899151881) (lf 4899151881)) (node (lf 11068532857727317475340) (lf 7084306415907579953182) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933703852101) (lf 91268592222216) (lf 48933703852101) (lf 48933703852101)) (lf 15906676933)) (node (node (lf 12013723795) (lf 878296496611885096) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 8264961092519480180776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206729) (lf 7969885229540465754124) (lf 15101206729) (lf 15101206729)) (lf 16040960233)) (node (node (lf 10330573011789929414664) (lf 16912769148) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11511025036863824265240) (lf 7822284274044454305838) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348821) (lf 8560117993903508357140) (lf 53332287348821) (lf 53332287348821)) (lf 3187075))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447522) (lf 7084324429206577840156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11806492703664705601592) (lf 10402988040) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976450695248) (lf 130857722298476) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 8264925058224903012382) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 6789149491433807593480) (lf 114912455614601) (lf 114912455614601)) (lf 15638257863)) (node (node (lf 117108525703317) (lf 878307491996762156) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 116559507521576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 101164599672846) (lf 64327135043605) (lf 64327135043605)) (lf 16577880275)) (node (node (lf 972878684850667668) (lf 86871619387416) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845361676440) (lf 8264961099116549947444) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622509769) (lf 10067378198) (lf 123709622509769) (lf 123709622509769)) (lf 3490065))) (node (node (node (lf 13221568645) (lf 3440975) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 7896017197248293535772) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412128261) (lf 12349300792) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 9076870031144286797860) (lf 1892581) (lf 1892581))) (node (node (lf 94568470126730) (lf 10939990040) (lf 94568470126730) (lf 94568470126730)) (node (lf 11745468585) (lf 8265006123018195828766) (lf 11745468585) (lf 11745468585)) (node (lf 8560262142083443769480) (lf 9003056017858387312648) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638241449)) (node (node (lf 47832447049751) (lf 819754099167117364) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 819749695282135084) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 9002758783581515202574) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1103514964915290292)) (node (node (lf 103914386137229) (lf 95667712540696) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 9298167918430513791028) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 101166210285606) (lf 778315) (lf 778315)) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 954848888547278876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575462789314) (lf 76974940848136) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 8560226106682844512324) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988614) (lf 10940022812) (lf 95668115988614) (lf 95668115988614)) (node (lf 12282388627) (lf 774711499985092648) (lf 12282388627) (lf 12282388627)) (node (lf 7449698375) (lf 101164465455116) (lf 7449698375) (lf 7449698375)) (lf 13429788191944845590572)) (node (node (lf 7895918115861830975622) (lf 13087801408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 116559775957036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 90169885884436) (lf 135804250415315) (lf 135804250415315)) (lf 114852675792889672121417788)) (node (node (lf 999903581552459918) (lf 109961363914776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 109964048269376) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 134152767569976) (lf 6510321693) (lf 6510321693)) (lf 3440941)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 8264852999531353325596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581247) (lf 14227767372) (lf 1581247) (lf 1581247)) (node (lf 15101321431) (lf 129756331606096) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234445) (lf 92369580261406) (lf 11611234445) (lf 11611234445)) (node (lf 48933166948361) (lf 114358336749576) (lf 48933166948361) (lf 48933166948361)) (lf 15369543845)) (node (node (lf 29139004497941) (lf 819747502097350696) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 8265006128515753967656) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718215763) (lf 972854493916626956) (lf 7718215763) (lf 7718215763)) (lf 1958121)) (node (node (lf 84122774184073) (lf 8264843990133075312664) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 109962840309806) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348761) (lf 7674728321559367811092) (lf 53332287348761) (lf 53332287348761)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 8264916049926136627228) (lf 1384489) (lf 1384489)) (node (lf 12953575609) (lf 666609712476880908) (lf 12953575609) (lf 12953575609)) (node (lf 123709890961617) (lf 15972958318) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 810734799445983262) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311039013061) (lf 8560117987306438590472) (lf 119311039013061) (lf 119311039013061)) (lf 16040911015)) (node (node (lf 117108525670533) (lf 1008913530458210348) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 9298167911833444024360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 118756785979406) (lf 119311307530389) (lf 119311307530389)) (lf 68727329415221)) (node (node (lf 253979) (lf 8264898033328603856920) (lf 253979) (lf 253979)) (node (lf 1007677) (lf 105565196386356) (lf 1007677) (lf 1007677)) (node (lf 123709622493337) (lf 91270471270436) (lf 123709622493337) (lf 123709622493337)) (lf 3162391))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 15637749927) (lf 819740899189112860) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 15838961772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 828753599491670054) (lf 1876131) (lf 1876131))) (node (node (lf 3154239499) (lf 878288799225069596) (lf 3154239499) (lf 3154239499)) (node (lf 1581231) (lf 954849988058906654) (lf 1581231) (lf 1581231)) (node (lf 128656485138570) (lf 6789041407241773760524) (lf 128656485138570) (lf 128656485138570)) (lf 7315742763)) (node (node (lf 87421443301511) (lf 1008905283517022260) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 7305793436785970806798) (lf 48934106587207) (lf 48934106587207)) (lf 16577880279)) (node (node (lf 990895282651873420) (lf 98966247473176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 855787295240175770) (lf 105565330604086) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827037) (lf 118758396592166) (lf 1827037) (lf 1827037)) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 1134992876326453276) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 5534662808028219293704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 8560262136579375169606) (lf 7047258149) (lf 7047258149))) (node (node (lf 5435940873) (lf 774708756708950046) (lf 5435940873) (lf 5435940873)) (node (lf 31339638579237) (lf 9297933724652820332584) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879407054862) (lf 118756651761676) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16980484331)) (node (node (lf 7896026205551422750854) (lf 116559171977292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 9298167914032467279916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 118757188632596) (lf 135804250415303) (lf 135804250415303)) (lf 139104597278908)) (node (node (lf 1351843) (lf 1134990677303197720) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 12885524544) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 114362363281476) (lf 8389369933) (lf 8389369933)) (lf 3408175)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 7084306414808068325404) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 1135030259721961548) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 13959692368) (lf 14967038111) (lf 14967038111))) (node (node (lf 900812293645844612) (lf 3277173) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11611185293) (lf 7895981169550786134046) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874249) (lf 130851011411976) (lf 57729796874249) (lf 57729796874249)) (lf 7047274567)) (node (node (lf 83418980732527781374738436) (lf 107213658619944) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 7822320299542938452008) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 9002677718788222386190) (lf 14430134419) (lf 14430134419)) (lf 1908945)) (node (node (lf 119307280507017) (lf 6346391613663047041048) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703129) (lf 11677564974) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287234073) (lf 8560262109091584475156) (lf 53332287234073) (lf 53332287234073)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 7084333436405832597532) (lf 31338833174537) (lf 31338833174537)) (node (lf 581699) (lf 675618011243266062) (lf 581699) (lf 581699)) (node (lf 123709958095056) (lf 7305658340891777351716) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5167620109) (lf 878288798956634136) (lf 5167620109) (lf 5167620109)) (node (lf 11745452199) (lf 7084369466302363254814) (lf 11745452199) (lf 11745452199)) (node (lf 128106595131529) (lf 7969876220142187741192) (lf 128106595131529) (lf 128106595131529)) (lf 1908841)) (node (node (lf 7822230220957885309074) (lf 819750800632234030) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772698647) (lf 8264925065921484406828) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771141) (lf 134149948997646) (lf 134704738771141) (lf 134704738771141)) (lf 139104664576213)) (node (node (lf 1269907) (lf 7084324427007554584600) (lf 1269907) (lf 1269907)) (node (lf 1007679) (lf 1008905279020564532) (lf 1007679) (lf 1007679)) (node (lf 1008925627905638552) (lf 114360215797796) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3424537))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1006706695) (lf 1006706695)) (node (lf 15637749925) (lf 100066027552796) (lf 15637749925) (lf 15637749925)) (node (lf 954873085387358340) (lf 16509788278) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892515) (lf 7674728341350577111096) (lf 1892515) (lf 1892515))) (node (node (lf 3154239499) (lf 878297595318222876) (lf 3154239499) (lf 3154239499)) (node (lf 1581225) (lf 1134993975838081054) (lf 1581225) (lf 1581225)) (node (lf 59928820162573) (lf 7231790286609372577804) (lf 59928820162573) (lf 59928820162573)) (lf 16040943819)) (node (node (lf 118207768879239) (lf 1008913531129298998) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802505339063) (lf 8265006130714777223212) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 7674737325460087685134) (lf 48934106488855) (lf 48934106488855)) (lf 16577650871)) (node (node (lf 10551960965571011592206) (lf 819738700165857304) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 1008906378532192310) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 135251071254566) (lf 1827027) (lf 1827027)) (lf 3260709))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 117658213859356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 6789041405042750504968) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 972891877311971408) (lf 7852564549) (lf 7852564549))) (node (node (lf 149538950201356) (lf 810737553727979550) (lf 149538950201356) (lf 149538950201356)) (node (lf 64324987412517) (lf 8264925063722461151272) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223437) (lf 134149814779916) (lf 6510223437) (lf 6510223437)) (lf 16980484269)) (node (node (lf 48929945346069) (lf 138549404860492) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 8264952088618760306734) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 7231862348601457147924) (lf 135804116066455) (lf 135804116066455)) (lf 16510730430)) (node (node (lf 29140078370853) (lf 117657945423896) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 9298113881832055013440) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 134153572876356) (lf 16980386013) (lf 16980386013)) (lf 3375413)))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 92369446043676) (lf 100617059377319) (lf 100617059377319)) (node (lf 70922862583865) (lf 138552693194836) (lf 70922862583865) (lf 70922862583865)) (node (lf 70925010280529) (lf 14496563288) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 6715398556030482104350) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 6125057697579801018376) (lf 128106595147973) (lf 128106595147973)) (lf 7986798631)) (node (node (lf 99516339626131) (lf 878297596391964716) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859460773) (lf 954855485617045544) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158341) (lf 8559964868217642598414) (lf 64327135158341) (lf 64327135158341)) (lf 111830139851395719213236274)) (node (node (lf 119309428007061) (lf 711652309108768792) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495992488) (lf 9298122879135705120814) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12691792317210304249880) (lf 101165136543766) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 95667980976156) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 10403102742) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 8781478931584518651940) (lf 876645) (lf 876645))) (node (node (lf 95118293049477) (lf 819744752580083736) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 100066161770526) (lf 16040452263) (lf 16040452263)) (node (lf 128107668906121) (lf 8560181037701221892104) (lf 128107668906121) (lf 128107668906121)) (lf 13282128667113555558440)) (node (node (lf 1237015) (lf 95668450983982) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 8264952087519248678956) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470204565) (lf 8560027918612425900046) (lf 134704470204565) (lf 134704470204565)) (lf 139104664330421)) (node (node (lf 10478164980977407000588) (lf 94568200896536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548467) (lf 116560312827956) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 130852890460196) (lf 761939) (lf 761939)) (lf 3440925))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 12416524425) (lf 105563585773596) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 1044949473161969744) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 7674737355146901635140) (lf 1990851) (lf 1990851))) (node (node (lf 783713206178758790) (lf 89620667269148) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7717953587) (lf 9298122870339612098590) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947084) (lf 82472767504396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 59930564993069)) (node (node (lf 100615985488007) (lf 107215269232704) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 963864884029259820) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 8560226076996030562318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072701)) (node (node (lf 122606218043535) (lf 864774696439644184) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389107765) (lf 117659958689846) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 114361557975096) (lf 1810525) (lf 1810525)) (lf 3211559))) (node (node (node (lf 1677795335) (lf 3211625) (lf 1677795335) (lf 1677795335)) (node (lf 59927477723173) (lf 138548935098396) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 7674512142180183867400) (lf 44535120453641) (lf 44535120453641)) (lf 16443580645)) (node (node (lf 82814444134824463330082835) (lf 1008913529518686238) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864341) (lf 98967321215016) (lf 64325255864341) (lf 64325255864341)) (node (lf 794705) (lf 7231952416195958210572) (lf 794705) (lf 794705)) (lf 1648378493627318318)) (node (node (lf 31337759285257) (lf 14362632278) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 7896026214343152943150) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076770979996205891734) (lf 7231952420594004721684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 70926889394241)) (node (node (lf 88255274414894044026257412) (lf 138548666662936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 138551351017536) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 118760544075846) (lf 16980353181) (lf 16980353181)) (lf 3408183))))) (node (node (node (node (node (lf 548871) (lf 3277113) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 711654508132024348) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 138551887888456) (lf 4228243487) (lf 4228243487)) (node (lf 778327) (lf 135253218738246) (lf 778327) (lf 778327))) (node (node (lf 4899282953) (lf 3195245) (lf 4899282953) (lf 4899282953)) (node (lf 11068532865973856059404) (lf 7379454321087469649950) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874309) (lf 101164197019656) (lf 57729796874309) (lf 57729796874309)) (lf 15906676901)) (node (node (lf 14161207443) (lf 783718705078321192) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 100066832859176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034097864) (lf 7969930265536739541004) (lf 15034097864) (lf 15034097864)) (lf 16040960209)) (node (node (lf 10330573028832560988180) (lf 16913031292) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11511056563710483300376) (lf 8265006131814288850990) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 48934106603593) (lf 8707691946493453205524) (lf 48934106603593) (lf 48934106603593)) (lf 3195139))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 774704902915325980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441222253865320508) (lf 936833943771676680) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 12987084341976450662480) (lf 134156257230956) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 61027123585063) (lf 95668115193886) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107668906183) (lf 8560036922513145774088) (lf 128107668906183) (lf 128107668906183)) (lf 15638257831)) (node (node (lf 99516071190661) (lf 94568939356204) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 8265105207707556298792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 107761669537806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 972878684850667656) (lf 9297870665461944008728) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516157) (lf 100067638165556) (lf 516157) (lf 516157)) (node (lf 123709622509721) (lf 7674674279463350894614) (lf 123709622509721) (lf 123709622509721)) (lf 3522833))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 8264952078723155656732) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943860034904130) (lf 13154607172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 7231952430489609371686) (lf 1925349) (lf 1925349))) (node (node (lf 774704907278172292) (lf 13087473688) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953444525) (lf 105563719991326) (lf 12953444525) (lf 12953444525)) (node (lf 8560262142083443753096) (lf 1044909888931430408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15638012073)) (node (node (lf 84023517546404981246148614) (lf 864790095440904244) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 7822239236948668891180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 7674674275065304383502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298262528114529304756)) (node (node (lf 846763051944411276) (lf 7084360455804573614104) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 138550545711156) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 107763280150566) (lf 1007711) (lf 1007711)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 963856087936237596) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 6051162634893771505672) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 8560262135479863541828) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 13087506460) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 7895981175048344272936) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 107761535320076) (lf 7449665551) (lf 7449665551)) (lf 13429720636300764741676)) (node (node (lf 7896026205551489900690) (lf 13423108168) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 117659287601196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 101165002326036) (lf 119311441748119) (lf 119311441748119)) (lf 114852565098911132447113276)) (node (node (lf 8191210140077751713934) (lf 954846689524023320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 954868679756578880) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 135252279214136) (lf 6241820749) (lf 6241820749)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 86871887822876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 1135023662652096588) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 130855843250256) (lf 1843423) (lf 1843423))) (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218155) (lf 9297915704756752678942) (lf 15906218155) (lf 15906218155)) (node (lf 57729259970569) (lf 118756383326216) (lf 57729259970569) (lf 57729259970569)) (lf 1892455)) (node (node (lf 46731190542357) (lf 864783498371137576) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 105564391079976) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704933395) (lf 9003056020057410568204) (lf 5704933395) (lf 5704933395)) (lf 1958097)) (node (node (lf 101715094462613) (lf 85772107743256) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 954858784151928878) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332425) (lf 7969876226739257507860) (lf 53332287332425) (lf 53332287332425)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 94568469331996) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559225) (lf 666609718919331852) (lf 12953559225) (lf 12953559225)) (node (lf 1013431976714764496) (lf 135256305746036) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7453250302387237781643) (lf 3211649) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328842320922066958) (lf 8264952079822667284510) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035269) (lf 828737106817253384) (lf 128107132035269) (lf 128107132035269)) (lf 16577781959)) (node (node (lf 117110136348821) (lf 11544059948) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 138549740404776) (lf 1499191) (lf 1499191)) (node (lf 121510599237829) (lf 127552879132686) (lf 121510599237829) (lf 121510599237829)) (lf 64329148440629)) (node (node (lf 221203) (lf 92369177608216) (lf 221203) (lf 221203)) (node (lf 516147) (lf 9298023803242437673012) (lf 516147) (lf 516147)) (node (lf 119311307448473) (lf 101166076067876) (lf 119311307448473) (lf 119311307448473)) (lf 3211543))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 7822239228152575868956) (lf 101716168335497) (lf 101716168335497)) (node (lf 125908377215173) (lf 16375832692) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 7969885243834116915238) (lf 1925351) (lf 1925351))) (node (node (lf 3154370575) (lf 756694358065217564) (lf 3154370575) (lf 3154370575)) (node (lf 12953428137) (lf 963857187447865374) (lf 12953428137) (lf 12953428137)) (node (lf 42336231399437) (lf 7674485122781442850828) (lf 42336231399437) (lf 42336231399437)) (lf 16040960235)) (node (node (lf 100615985504407) (lf 12080930868) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669491) (lf 864785691555921964) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587159) (lf 7674728318260832927758) (lf 48934106587159) (lf 48934106587159)) (lf 16577880247)) (node (node (lf 8117414155484147122316) (lf 9297969744653746339864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 109963377180726) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 127554489745446) (lf 1810643) (lf 1810643)) (lf 3178789))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 8265096193911231774748) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 78074452492296) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 9002983994349209714758) (lf 7852630117) (lf 7852630117))) (node (node (lf 5435924489) (lf 878296495940796446) (lf 5435924489) (lf 5435924489)) (node (lf 31339638579221) (lf 7084333443002902364200) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920488879407022094) (lf 127552744914956) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 15906726061)) (node (node (lf 1253401) (lf 116561319460940) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 138550008840236) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 127553281785876) (lf 119311441649815) (lf 119311441649815)) (lf 139104060407996)) (node (node (lf 1368227) (lf 8265096191712208519192) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 1135012667535753280) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 118760409858116) (lf 6241755165) (lf 6241755165)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 756690504405811228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564847) (lf 16912449612) (lf 1564847) (lf 1564847)) (node (lf 1826975) (lf 127557845188696) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906218149) (lf 8264916051025648255006) (lf 15906218149) (lf 15906218149)) (node (lf 57730333745161) (lf 134149546344456) (lf 57730333745161) (lf 57730333745161)) (lf 7047274535)) (node (node (lf 83418980840614172431630340) (lf 1008898686447255592) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 7896107275837910876200) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 82472901722126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 130857723298000)) (node (node (lf 119309428007063) (lf 6420178589958019465240) (lf 119309428007063) (lf 119309428007063)) (node (lf 101716973658265) (lf 1135002771931103278) (lf 101716973658265) (lf 101716973658265)) (node (lf 12691792317210438565912) (lf 8707836061681529323540) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 783712102170083356) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 10403037198) (lf 1614019) (lf 1614019)) (node (lf 123709958062288) (lf 8560036937906308562980) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 5167751181) (lf 774708756306296856) (lf 5167751181) (lf 5167751181)) (node (lf 11745452175) (lf 819741998700740638) (lf 11745452175) (lf 11745452175)) (node (lf 128107668971721) (lf 8560172030501967134728) (lf 128107668971721) (lf 128107668971721)) (lf 1621353597059760200)) (node (node (lf 7822230218758660702340) (lf 878301994572759086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508519) (lf 95669054717996) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307415701) (lf 135249460641806) (lf 119311307415701) (lf 119311307415701)) (lf 139104664576181)) (node (node (lf 1269899) (lf 774702703892070424) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 12080218164) (lf 417835) (lf 417835)) (node (lf 977398781112287384) (lf 118758262374436) (lf 977398781112287384) (lf 977398781112287384)) (lf 3473689))) (node (node (node (lf 1543577607) (lf 3277145) (lf 1543577607) (lf 1543577607)) (node (lf 101716168319113) (lf 864776895462899740) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026930679425286276) (lf 1048603) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 8707746009480191049784) (lf 1990891) (lf 1990891))) (node (node (lf 3154370575) (lf 810737553593761820) (lf 3154370575) (lf 3154370575)) (node (lf 105564794618024) (lf 116558836432926) (lf 105564794618024) (lf 105564794618024)) (node (lf 59928551661581) (lf 7305577262904345001996) (lf 59928551661581) (lf 59928551661581)) (lf 16040943787)) (node (node (lf 118209782161559) (lf 12215148598) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 105564659515436) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 7969885230639977381902) (lf 65426915254295) (lf 65426915254295)) (lf 1112522164304265398)) (node (node (lf 10551960982613777399830) (lf 8264961083723387158552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 12214435894) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 11141120038) (lf 1827019) (lf 1827019)) (lf 3309861))) (node (node (node (lf 13355901063) (lf 3195235) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 9298122869240100470812) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 7231763262812585050120) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 9003056057440805912656) (lf 7852564517) (lf 7852564517))) (node (node (lf 149538950201352) (lf 819744752982736926) (lf 149538950201352) (lf 149538950201352)) (node (lf 33538930286629) (lf 95668786282536) (lf 33538930286629) (lf 33538930286629)) (node (lf 663629) (lf 135249326424076) (lf 663629) (lf 663629)) (lf 139104127590573)) (node (node (lf 31337759301641) (lf 138551552344140) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558569) (lf 98967723868206) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571270) (lf 7969732111551181389844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16510599358)) (node (node (lf 55528894341157) (lf 9298122867041077215256) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091037) (lf 117660629778496) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 135253084520516) (lf 15101304989) (lf 15101304989)) (lf 3391797)))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 9297915703657241051164) (lf 100616656707719) (lf 100616656707719)) (node (lf 70922862567481) (lf 123159664394326) (lf 70922862567481) (lf 70922862567481)) (node (lf 106390194929471084095537232) (lf 129757942218856) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 7084333437505344225310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 6789140484234552836104) (lf 110514274869385) (lf 110514274869385)) (lf 6912794663)) (node (node (lf 117108525670547) (lf 810742501865848876) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702859460757) (lf 1008898681950797864) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 675618018021261326) (lf 64327403610181) (lf 64327403610181)) (lf 16577896691)) (node (node (lf 119309428007049) (lf 7822131139562495524888) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845495992472) (lf 123156980039726) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509781) (lf 108861718052886) (lf 123709622509781) (lf 123709622509781)) (lf 3375377))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 9297942725255005323292) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 11006148635) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 828752499980042276) (lf 942183) (lf 942183))) (node (node (lf 774704907278172292) (lf 864780748853870616) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452239) (lf 9297978755151535980574) (lf 16040452239) (lf 16040452239)) (node (lf 8560262142083443769540) (lf 7969930263337716285448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1621353597059530792)) (node (node (lf 30238650343447) (lf 963877534318641198) (lf 30238650343447) (lf 30238650343447)) (node (lf 93694038668630720082395158) (lf 98967589650476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 9002749776382260445198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041812513980628)) (node (node (lf 10478164998020038606868) (lf 9297933715856727310360) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 9298113875234985246772) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 134151425392676) (lf 761931) (lf 761931)) (lf 3473693))) (node (node (node (lf 4764852231) (lf 3440987) (lf 4764852231) (lf 4764852231)) (node (lf 15637881001) (lf 9298023790048298139676) (lf 15637881001) (lf 15637881001)) (node (lf 5839069255) (lf 1044953871208480856) (lf 5839069255) (lf 5839069255)) (node (lf 1990819) (lf 7969885260326791331908) (lf 1990819) (lf 1990819))) (node (node (lf 86871016292486) (lf 954852741669879836) (lf 86871016292486) (lf 86871016292486)) (node (lf 12282405043) (lf 123155906297886) (lf 12282405043) (lf 12282405043)) (node (lf 7449747527) (lf 6789077436038792790028) (lf 7449747527) (lf 7449747527)) (lf 59930162339885)) (node (node (lf 118208171532423) (lf 954868685058244672) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642742935) (lf 1008900880974053420) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 936826796409225230) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 70926889558125)) (node (node (lf 855771350710796430) (lf 8265006119719660945432) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 123157516910646) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 118759604551736) (lf 6510321749) (lf 6510321749)) (lf 3309863))) (node (node (node (lf 2751537159) (lf 3228009) (lf 2751537159) (lf 2751537159)) (node (lf 59926403915789) (lf 6346436652957855711262) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 82472499068936) (lf 57730333745223) (lf 57730333745223)) (lf 15638241477)) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299813) (lf 7084369471799921393704) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448841) (lf 7674674273965792755724) (lf 5436448841) (lf 5436448841)) (lf 1958123)) (node (node (lf 48929945329673) (lf 14362894422) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542169) (lf 8264961095818015064110) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 7305739396888977145876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 211114890592352)) (node (node (lf 99517413531813) (lf 6346391615862070296604) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 13422395464) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 127556637229126) (lf 1826911) (lf 1826911)) (lf 3424567))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 7822131141761518780444) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575607) (lf 963886874261880908) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 13288603718) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760605869319544422404) (lf 3244397) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532865973856010252) (lf 756691603917439006) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120437257) (lf 107761266884616) (lf 44535120437257) (lf 44535120437257)) (lf 16443547845)) (node (node (lf 7748434236364146507923) (lf 878297596123529256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 7379562412976084877352) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 936825696897597452) (lf 1728595) (lf 1728595)) (lf 1958125)) (node (node (lf 10330573028832560988168) (lf 5829873772398985314328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719541) (lf 105564793733166) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 9002839851673342902292) (lf 48934106603545) (lf 48934106603545)) (lf 3219847))) (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 7822194192156302082076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441222253865320504) (lf 972862740790706184) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 12987084341976316444752) (lf 135255768875116) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 9297942726354516951070) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125705) (lf 747672313524437000) (lf 119310502125705) (lf 119310502125705)) (lf 16577847527)) (node (node (lf 117110136316053) (lf 963864889196724268) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 117659019165736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 108861181181966) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1108019665060905138)) (node (node (lf 972878684850651272) (lf 6346436649659320827928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499763) (lf 864790089602433076) (lf 499763) (lf 499763)) (node (lf 119311441666201) (lf 7969885235038023893014) (lf 119311441666201) (lf 119311441666201)) (lf 3522835))) (node (node (node (lf 11074117765) (lf 3539279) (lf 11074117765) (lf 11074117765)) (node (lf 12416524455) (lf 98966515908636) (lf 12416524455) (lf 12416524455)) (node (lf 97926090784102505085681668) (lf 13288824902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 7674674288259443916838) (lf 1990885) (lf 1990885))) (node (node (lf 94568470126724) (lf 1134996726496591896) (lf 94568470126724) (lf 94568470126724)) (node (lf 1433773) (lf 9298023791147809767454) (lf 1433773) (lf 1433773)) (node (lf 1663051) (lf 78074720927756) (lf 1663051) (lf 1663051)) (lf 1049465172316979368)) (node (node (lf 87421443301523) (lf 98966985867316) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 7896026213243641315372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834291348) (lf 8560117990604973473806) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1135041811574325428)) (node (node (lf 990878240020267148) (lf 810731500911099928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 864791189114060854) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 108862791794726) (lf 680011) (lf 680011)) (lf 3473695))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 1008892084881031196) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 6789032397843495747592) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 7969930297422576746566) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739465) (lf 756694358199435294) (lf 1006739465) (lf 1006739465)) (node (lf 8929043885775664726162) (lf 8264916056523206393896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920488879407054918) (lf 108861046964236) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 13429788191944845393964)) (node (node (lf 7896026202252887867526) (lf 13423370312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 9298122878036193493036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 107762072190996) (lf 122610110881991) (lf 122610110881991)) (lf 139104597410012)) (node (node (lf 303139) (lf 963853888912982040) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 963875879145537600) (lf 12953559197) (lf 12953559197)) (node (lf 8389369941) (lf 12349079608) (lf 8389369941) (lf 8389369941)) (lf 3506477)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9297870667660967264284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 14362001484) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 134154378182736) (lf 15101321375) (lf 15101321375))) (node (node (lf 756688309476966532) (lf 3539315) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739125901) (lf 7084324430306089467934) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333810761) (lf 127552476479496) (lf 57730333810761) (lf 57730333810761)) (lf 7449944167)) (node (node (lf 46732801155093) (lf 900812289283219496) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 9298023796645367906344) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 81373390077966) (lf 14430150867) (lf 14430150867)) (lf 1941737)) (node (node (lf 119307280507029) (lf 9297861658262689251352) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107875993) (lf 963865983540887598) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287332377) (lf 7674737328758622568468) (lf 53332287332377) (lf 53332287332377)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 9297933718055750565916) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115624304824) (lf 10403020812) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 16509829238) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 3277185) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 98966650126366) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455598217) (lf 7305793433487435923464) (lf 114912455598217) (lf 114912455598217)) (lf 16577781927)) (node (node (lf 6641530511650192507012) (lf 13087637548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772796967) (lf 7084333445201925619756) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007239381) (lf 129751902421006) (lf 134705007239381) (lf 134705007239381)) (lf 68727329169461)) (node (node (lf 1286299) (lf 6641602569237720039448) (lf 1286299) (lf 1286299)) (node (lf 516139) (lf 109963242962996) (lf 516139) (lf 516139)) (node (lf 123709622395033) (lf 107763145932836) (lf 123709622395033) (lf 123709622395033)) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 12416524453) (lf 7896026204447548293148) (lf 12416524453) (lf 12416524453)) (node (lf 117111478853765) (lf 16509747227) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 8560181054193896308774) (lf 1990887) (lf 1990887))) (node (node (lf 253967) (lf 774708756574732316) (lf 253967) (lf 253967)) (node (lf 1417385) (lf 1008893184392658974) (lf 1417385) (lf 1417385)) (node (lf 59928820162629) (lf 81373255860236) (lf 59928820162629) (lf 59928820162629)) (lf 15906726091)) (node (node (lf 118208171548823) (lf 13087703092) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091751) (lf 7822284272944942678060) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 7969876223440722624526) (lf 52232775720983) (lf 52232775720983)) (lf 16577781975)) (node (node (lf 1302559) (lf 7084369463003828371480) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 954863182198439990) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 129753513033766) (lf 1810635) (lf 1810635)) (lf 3195173))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 116558702215196) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 6051171642093026263048) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 9003056051943247773766) (lf 7315693637) (lf 7315693637))) (node (node (lf 149534520999944) (lf 783715955963707422) (lf 149534520999944) (lf 149534520999944)) (node (lf 64325255864371) (lf 7822203205952626606120) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 129751768203276) (lf 1712209) (lf 1712209)) (lf 16980484325)) (node (node (lf 13745439023113) (lf 1335372) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 7084360467899201519662) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 134150351650836) (lf 135804250415255) (lf 135804250415255)) (lf 1139544861982818492)) (node (node (lf 1400995) (lf 116558433779736) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 8265096213702441074752) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 127556503011396) (lf 8389369885) (lf 8389369885)) (lf 3506479)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 7895963154052764991516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564831) (lf 117661971955796) (lf 1564831) (lf 1564831)) (node (lf 1843297) (lf 134154915053656) (lf 1843297) (lf 1843297))) (node (node (lf 900812294652502150) (lf 3449251) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12684992653) (lf 94568603549726) (lf 12684992653) (lf 12684992653)) (node (lf 114912455614661) (lf 135249057988616) (lf 114912455614661) (lf 114912455614661)) (lf 7986864231)) (node (node (lf 86321931657363) (lf 11275624488) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 8265042157312772997160) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 6789077437138304417806) (lf 1744981) (lf 1744981)) (lf 1990771)) (node (node (lf 101715094446217) (lf 6641539518842936737816) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288604825) (lf 116559910174766) (lf 106115288604825) (lf 106115288604825)) (node (lf 12691760790363645214744) (lf 90170020102166) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 7895990175650529263644) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 9530466318) (lf 1630403) (lf 1630403)) (node (lf 123709823844560) (lf 747687706687225892) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 42334217805837) (lf 878297595049787416) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 7896026205547059920926) (lf 12819226791) (lf 12819226791)) (node (lf 119311039013001) (lf 7674737322161552801800) (lf 119311039013001) (lf 119311039013001)) (lf 1621353597059760168)) (node (node (lf 7822230220957683957892) (lf 864786796906020910) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 7084360466799689891884) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771093) (lf 9530507278) (lf 134704738771093) (lf 134704738771093)) (lf 139104664461525)) (node (node (lf 1286173) (lf 7895981166252251250712) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 1135006070465986612) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1008925627905540248) (lf 127554355527716) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3293529) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 7822284264148849655836) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670170696942895236) (lf 1269888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 8707800052675719594040) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911371) (lf 819744752848519196) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 9298113863140357341214) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 7969660049559096819724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1071986469458493610)) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 109962706092076) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 8560181040999756775438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1024123)) (node (node (lf 10551960982613777399822) (lf 100065759117336) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 1135007169977614390) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 107764488110136) (lf 1826971) (lf 1826971)) (lf 3326245))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 123155772080156) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852103) (lf 7674485120582419595272) (lf 48933703852103) (lf 48933703852103)) (lf 6778560549)) (node (node (lf 149538950184968) (lf 878307491057238046) (lf 149538950184968) (lf 149538950184968)) (node (lf 31339638464533) (lf 810740297004122152) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 9396289548) (lf 6510223433) (lf 6510223433)) (lf 1135037413930598572)) (node (node (lf 48929945346057) (lf 14228414548) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558553) (lf 7084369475098456277038) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191327264458147414166) (lf 8560027921910960783380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 15973728446)) (node (node (lf 88255274378863047984037892) (lf 123155503644696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 123158187999296) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353237) (lf 13154385988) (lf 16980353237) (lf 16980353237)) (lf 3424565)))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 6641602571436743295004) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 138552827412566) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 135255500439656) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 783713201681711134) (lf 1433647) (lf 1433647)) (node (lf 119311039013063) (lf 8560027915313891016712) (lf 119311039013063) (lf 119311039013063)) (lf 16040927463)) (node (node (lf 86321931657349) (lf 819749701120606252) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 11274911784) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 90169483231246) (lf 48933972254741) (lf 48933972254741)) (lf 16443662547)) (node (node (lf 828746454143238280) (lf 7895918115857467949080) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 833265998702641304) (lf 9298167915131978907694) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441764553) (lf 118757322850326) (lf 119311441764553) (lf 119311441764553)) (lf 3408145))) (node (node (node (lf 10000343173) (lf 3359055) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 6715425576528734748700) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412161093) (lf 11007123492) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 8781532974780047196196) (lf 942187) (lf 942187))) (node (node (lf 85771370446980) (lf 89620398833688) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384971407) (lf 864777994974527518) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 8560226073697495678984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1621353596925313064)) (node (node (lf 47830836387863) (lf 11678277678) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855654) (lf 9297969755648862617644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 7674593210272011567118) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135041812513980596)) (node (node (lf 10478164998020038606860) (lf 7895990173451506008088) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548443) (lf 117659824472116) (lf 1548443) (lf 1548443)) (node (lf 1007709) (lf 135250937036836) (lf 1007709) (lf 1007709)) (lf 3490077))) (node (node (node (lf 2617434119) (lf 3490139) (lf 2617434119) (lf 2617434119)) (node (lf 15637749897) (lf 109961632350236) (lf 15637749897) (lf 15637749897)) (node (lf 98531217821732469624815622) (lf 118755846455323) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1597603) (lf 8560181070686570725444) (lf 1597603) (lf 1597603))) (node (node (lf 95667109314694) (lf 1008895937198424092) (lf 95667109314694) (lf 95667109314694)) (node (lf 12148170899) (lf 9298167906335885885470) (lf 12148170899) (lf 12148170899)) (node (lf 5436399631) (lf 90169349013516) (lf 5436399631) (lf 5436399631)) (lf 68726792233005)) (node (node (lf 118209782210711) (lf 1008911880586788928) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 11543347244) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 8560262105793049591822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 70926889558077)) (node (node (lf 999886538786652302) (lf 105563317338136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107757) (lf 9298167919530025418806) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 127555697705016) (lf 6510321741) (lf 6510321741)) (lf 3375405))) (node (node (node (lf 4899020807) (lf 3260777) (lf 4899020807) (lf 4899020807)) (node (lf 11068316684945203691532) (lf 6420223629252828135454) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166964745) (lf 7674521149379438624776) (lf 48933166964745) (lf 48933166964745)) (lf 15638241445)) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 7379517376979811090472) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 8707691942095406694412) (lf 6510223437) (lf 6510223437)) (lf 1958119)) (node (node (lf 48932092846101) (lf 15033720928) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339638497305) (lf 100067235512366) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 7674674278363839266836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 211114890362944)) (node (node (lf 99517145063557) (lf 6420178592157042720796) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592287) (lf 8265096218100487585864) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 129755660517446) (lf 6510338135) (lf 6510338135)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p30655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1daa782c0fd02613bd626485df09b13bbe0a7861303c9031e30a84170eed030e061800b018d3b6e27f80f29d3b103c74e47b38f661882762c6110ea61dd2707c1ab080604f40ea4dff8356101406a81d69ba30ff478a4d698e6e1ccc3304c3b87be1b7c3b149d187aa17842ff87d78c461ece212878790da21bc40d41e1836207823c2c60d0df7102c3bb46978c0e06ac09f81d304ab156c3c587c482731dac3b6871d0d021982099c133001a04e204cc1eb00821a2418a82550419025e04c8009012d11ae033809688cb0134229435d800e1e1c3c2424b8da6132a071c0a7018101f603a807c80ff225c3d9407d886e15cc356846a80a319f4228400380aa015c02c805300fe01f4076824b1bf2349c6ce8dc700a20ae40f684650d1a1abc355800304420d7407146918cd607da071c0e303b61de2001c0511dee37f4001800104823bba232c0511dee37f40f6800300020894114824106be36c4702866b0d2237fa125c05500ae014c0288437049630ec68a8d9905721ac4071846b1dba184c20781e0849710dc076805700a6014412586971a52372423286b11e163b7234bc24b00fa01fc02b805300a2119434b8dd10d523b1477584971b891a5e0288f1f0e1a34c2232c4651a420af46e8446585760ae4698424b886e03b403e807f00ae014c02880030002092c6948dc9057207b43588ef71dba0894704835504821a3c6ed8db30cd61f5c35d8deb10f61e1c3e781f903ee0bdc17c827d1ad2383c705804d0a763c12125c07d00f601fc02b805300a2119434b824b1dee3c7c69646979dfa3732125c1ed0d620ae469684a104963bd478b4465886e1a5c03e807b00fe015c02980510df63b6c6908ec501c6371424b846502be053c4e84edb80a21ac476d8f1f9dba1ac421b8f0b81c6057c23546fb8d1e01f403f805700a60a7c78587110df6373a785c2b90d62014476dcedb1dd53bd678582269db707b424f84971a5634943eb8edb1dea347c26a8d0f048234bc02582950d0a082a78ec4110ee53c6e29b85b29def07b4352824b0449001600280011ded3c6617283ca9e2f10dc25086a308d13c561ea842490073c044014f13913221e2788ce8114d202d45164f0f81fa059a785c1551351201644588048d2f015402b805300a20cb478586971a2a366415c8edc9e170cb4076807d00fe015c02c805300a2000c0008df91a4e371c15c81ed0452088434686a5048237f4777cdb10cd637fe35d887b0f0e1f3c0fb827d0e2237fa34bc0ed00fa01fc02b805300a210dc7858dc91a421a5c06f800b1d8a371424b8eeb0c86115234bcf0b00ae01440768dc900a6348477e8dcd00fa01fc14f82bd1ba23b1477784971dd61c443568dcf0d2e374a762c0511dfa373421b8f0f08d61ab47624f0f80a23bf46e685731d8b374c76284d50e22373a785c32d01da014c0288edd1e160ae46944f0b80a20cb476e86b100ae014c7858eef1e1b125c7754f0b865a01440f686b1044e3b7403e807f00a60aec15c824b048234c469687d71a3d3c2628785d89e0f1a0c2284f058d061162781c6bb11133c0443d47838d16013c22a46978d2e1bee33286c90d7621e43c188890df520a6431882890a7214c780c89b0f9d3bfe38e87549dfb128477dc6a31dd53be6025831f02691f5e34786690006000476d86bb016a220c0fb87898f121f5a056c1b501593bd628f8ef4856f0adc15983ca9deb001400086690d1e3bd277bc6691deb1aec760844a90ab222c42a4ef3886e1192775c43708cd3b8e21b8eea8f231f2c311879110e11f0677187c09de31e343e34ec58d223b12777cd2505723712776c2290d561abc3bc4eeb8d62119a774c6af044d3b9e07e81609d1317d47444ee587e2072241fc83f1dc722ac4324ee18256047401241c98bf2072276fc43708d53b760f686b104513b6e3478ec49d9f06bc7674895915620fa3d4c88b0f51221e44a88869db31c7439e4ed79136208a76ac6b1044d3b4e432884d91562132422c7b910cd1e363c688448fc322843f047938f2620fc2764ed1913e219a3c5c78b109d3afe0d78ebe9d9f0f9c0e54ecd9052218c3ea4ecb8b2e3b26411889b10a53b1e3fb88970f753afe2fd8ebe9d8b0014000866908923b0e35d8ec19046226c43d4ebf87ea072a3dfc7bf114d3af60f781f107953a863ab8ea09d7708c46df4ea387f63a8a75cc78d0f4203ca75bc8150f7322843dc47a3903603cc3c7c78f0f453ad618288150feb22843fa4eb3887210ec2ec4eb187be17bc7434eaf8a12156a756c2dd04d20fac1e54eab835217bc0de4ea9913e2052753c3ed024210a2752c1cb038e0fb409a4ea385b20d02750c5ef0ec13a7e09381a69d3b06c40a681e09d371a1c22b4e998f9a3a5e44c87d881c3038400980e2903b1e4440e47f18f221fc2439c78310e619023f6c88d0fd91fa645587e89d2b03f401241e38362078a749c50f0a81227e450889e9d2306ac1ff842503ae3a3e4098e8d91561f023e4c86f0f913a2e3208879113221ca744c3f103951efe3c787be9d0f06a405881bf1d0b03cc741c7b911421e7a740c0b101662d7a73fc6010c4507260d78123039139f632a864d036207840a7814d0ea910a60d781c8884f10a41d284269cf706a42f183d3037939e60d5860307fe0752313c08d034d189631385b90c4939de1bb83fb084d) (ReplayFast.packedGroup 6 0x21dc32045c990c21722406c85d0b91202e42c85c89013216c2e443b7901a0eda3d3c80b076d1e0640483b681f71e9c07d40078f02001a7dec1af1f793e9635484629eeb16747ba4f5b80c63e921b4c43706d10cae21b832a9ea307ac7a84f3183da3cc20fbc67103ed3bbe3068f5a99a700dc669443983623bba125c439049540363048dfe9e2f08ec78b4465886a1192783c4351e0d014621a80509d1306bc74441078366041a139c1ef04e508960f68224844707b411144cb8872132a0e2c1af0389071e0d781c6839b06bc0e6420f83d6083a106c1eb041908260f58208841707ac105422183da0882229c43508a5116621a845888d310dc23442e783e20b9a28ac43b0a29081e0f5820683bf06c40ef41e5836207920eec1b103b93a861f08ea088ab10d422a4451886a11421afc07306bd3f663568fd89f5b07bc7d64ef780de3bda762c4111d893b7603b8edc8f0710d43c1500b878e0f0c1b1446b849211aa804c1470049400612480929feb12247fa4f978bf204d210bc69503d23cb410b480f81fa3e5a2a7c06903da092415c82248a9b1274775433b87b20ce419d83b7101e207c43085970b36153c2a685e30b91217e2e483b72002217a7c4c4891f11401e01c8f88a00b01ac789c6a91dd51f6634987d91e263d52801c6831f6d3ab62068eaca00321bc4064fff85d204d27dcc2351f7120b62e685748fb307a421987d9105a085c22f832d0a92059a1a4c34907953ff6124808e9ff7096c0474ff9808612c47c14ff780ce059c006808e9feb00e478a8ec11f113dde11a8f76909f1724427855a8d3708d434d8f2d9e5a1aea774c08f0016037a1afc1ed06be3ba27f9c35d105d3fc60f683570d5e088a113c1ed044e08941a482b69edf1ab47b74fef90ce212645088489f1310c43348f889dab091c76a488380ae1aec4418fe29fdb3adc20f4fe188663f827f5c2b91e89112e218844a9fd3199c35d4fe783d2085a7dcc1e90d2a3ee27d6c6d11f593f961f783ca845301cc0f6835f04513b560f68ed49fc700ac0be80869fc3154c22f4fdf8b92213e427889710b93b561aa8ed49fbb199c7aa488391061e6a7edc823010d3f4e0cb8fd29efb01d47be452b8a5617627ecc43700ea15cc234489b8d46119e21b806b08cd09860ce8260910b226c4424fd7803603927eac1991fa700fc04a4fd18c1a18ca403c8ab100e0eda7e7c2cf01793f3607c81730a3e00e408a4fcb87d60ca27e4c25f012d3f1e1998fa49f8b06647e1c03f01212146416889910a2165a7e0c4370d4612a42334fbf83da3b522a3c18b0129150e2a185cd0a8d115e21a84569f7b17e40e34fbb807a024a3d5c8990f553ee619982169f6f10d402484549f6b0c5c29b8742856b0ad41e5431186220c241e5469b83d21a6a1a9c6c90dc90d361a683531f313ece39283ca9f6303e40a24f7d8d4610dc2528f7c9def0ae477b4faf853e037a7c9cf9310653eb615a828d015209ca1cfc18d073d21d644d88750c813cee0f682268d371a6c79d4fab882a0f2a7d4c431005e112a787c18d1e1d3cbe3dc87c290473cbc4114fa7805e15f27d2c1e90d3a085a7d1c19d04b6025a7d0c4171f3f18540f04f9d91021aea7bbc33305f620047bb4f9b80120064343853308ad15a634a83331eee3cb42b44f99852e0a2c1e54f97862e04d27cac7550d4e1e127c9c8630fb93e4614c80c08ad3199435d45658ad215942ec457d886219cc28e844a8af715ec2e9857c9dc701dc7714f8f8b423e3628785789f171c7434386609f13147c2254f298d0e14cc7944e9b886a3a6a7c3cf5500b222047c2c0870f33218c3cc4f838326019c04a43698d5a01ac234436786ce0f041b44f81807a3d027bfc67b0d8d3c5e0f38f169eef07a47bb4f7d8ada11a27bdc00d001205827bcc00902c53dde34a805f042d118e21b846284c3098425d8096865701c4233432786560eec1934f758be23dce305862e9dab01dc76a4f71824617e42a04f6f8ad6118a5d6cf6f175a0f7c59b4f6f87aa0f3c1e88b3e9edb172c7b5c4110ee905a601e808f002603020b2c169002a05927b4c37b1ec13d9e7b38f691b6e08e46ef4f69847a08fc6d64f67991e321411d8c809ecb07ac02382069ec70ffc30187b29ec3272c1c08baa9ebf03f409747478b5218ba3a0c7470c8e1d027aec5f30a0618ca7adc3b90eed3d663ab85eb016a30ec36f82851eaf22943f2c88d0fc93d5634986ba9ea7099c1574f518d16083a7a7c71d0e7d3d3638e86870e7d3d2e20683609e9303f40b148419072228442048839022220a7a3c4f5182107de0f3803304fa07da7a2c0a301bd3d0605180c0823b04747a042298d5e08a231bc0df04d6028c14e46358c6e172c31a4f43876e207c40747fd912e1ff27a0c5f90851072e0d781ca9e7f028c05f45118a221c9a448c89b11213cf60f7826b00493cee19a82169e73005c3304f378866018c22f48939116224a79ac2dd07953cce0c9846a9e630934355806904491f3e3e78f2f91361e5a796ce9710f13cae41688990f29212e44b884a9e5310d4258804308ad3c9e1db88131156201a210c3fd08411126218844899a700cc01d8cd29e4b22644164f2383ce07da790c06701213c7e2188669090a112238fc71f0bb13c5e17b866b006e07e278ac66909121aea400c3830fb222644004f0b8e76)) (q (ReplayFast.packedGroup 6 0x43be3068630a1db066c31850eb8ffa1f12874c5f321a5439e3438454a1cb1aac11150e39d7e17ec14c876ca1c3048419250df8a1e15da86ec7290649436e109833ea1b3182c2d28630a1af132427550d5824e0c923ffc7ed0ffd434e379876ca1a3229c41e861ca19f3bc427550cd8c1e3a72865c6ad08c5432608581bca18f170c26d50c5825a10a2294c5290bb1430e2fa9010a1830b6440350bf8c16167431850bd8d4a088a3f8c7f1108d42ee41d87bca1731ab423350b79022229a85ac689041142ce26585d8a163229441d84da8f631ee43d850af8096081a856c67f041142ae2fa8ecea1530824103864300120892853c5f50395429603a8ef2a147101c1c6842e9db702d406681d71db642863d087c69e93062c7a4509f8cfe4276020820aa137419c17c87a8a1270cc48494e9580da3a5284cc69d04293f963a1873d05ba3f9283bd0770795425e29b8ef89faf01b47eb816a8007000c04350958d2a015c7e68fe705b21004849c7810fd60aba848c0711e25423e7ed857c9f1300ac7f188231f11406629190188a6301bc298508d8f322204845c6950d75422634a8f14a10f00ac245903aa10b011c10545678d16159a12bc04b04ad3f8633b8fe0a107184c0f147218e420b9a840c0451c8140de345804f206d41fe0258689063e083283ec04908a541ee015817b115d41e6345804f08b1092e053824aa0ef1b541395075805e021a839c6550c8a1d0a838c56d09322742837c24f062a08322b3c04f08ad15862b385610bb1045608a81f89f3b1e647ce506d8a6a1192256c67d095a3eda7fdc04d1ff5095e12b867f20d70c4c106506785f2419a834c6770891128635184a0a0cf19d40fc506585ba0d92401c06d0c6d1ea64018382822b1ea408a50638d32085257fc36706662bfa830c67f0d8d1286250832a894b1a8c25286c6a0bf41741138643041a082c1838289056e0f2c1a78220a0bb0a441878206a0b71ac4112505985120f2a82bc06901293c860c98f20a0ab3b0c2244c3b80ca028c61d505386662c12828c03905ee07e2827c4bb008209647c1504d80be0ccc7f35041807611cc82081f8a09740a443d50498b9615e2823c643041541160938e92820f052408350438cfe082a820cf0110f63d5281fc5d30c5d40f601d867720760bdc415878903f140ee28f844aa07319dc7918ecd089540de79d8225041a3ab41055035808612bc04950338d16082a818c293041521460b9843380c2154c428409d81f2027401884329fe7019c0c8808e886710cc7f98060a05f0104103502d8d2a40ae78b866b1e053ff60348ffca0533c040fc502780d612a4049501b80d63f023d4c7a90fa5404e02184b301253e0601d866b0d7221ec7808f2304ea3e02803c66b0d753ffe15e8f449fc300ec22581f90a2e3ffa7e6c695046e08527dcc7810ff60d027d7c057046e3f8a78fce9718763d6c00d901a904f00e44134c3b8d3a018c74b8faf042914c61608c3a8a5714c42954007800e347a030c0611fc10a3e1478d638da2358a77ac6211012219a764c2e50a21390e79288790d69390629d84589c7f1b546b1c0a504e5001e00380691b66092474384e11b75310676086b4987b145c2d9459b899e3c7a003c0071a3d111e2cd8ec9088d001e8098006904f147c2234007a00e001c2548db08d7b10441e54007800e347a1a5c5f30ecd0cee3dc8e7a8227199c35a40cb8cca1ad2003cef51b56001c68f40a18696059a04fc05f1f71001e80384a70d7a36d40358db31c7e001c4468fc6800f401c0c881971b6e05b423686950862016c0f48d97188230f46b18039103e147c07c8821104e001c74b87a910aa028404f80cb1f9a044c19d82189c7f401c24e8dae9c7700f404746bd9b66401c236849d00d6016c2708e411dbe1ab43548e431c7e1af471d50258be214fa811c46d0c71408620b901f8c2a078a720c4e11dbe1aa4720501d8cd2085a80dc32d02cd3d6601a8f58a03319cc22550178cfa115280ac6a10d8d40060349000a027137c6d9501187ce10a2807c40903b9401e68f8fdd1deb3bd46d946bf849201a474346bd8cd21a6a31cc6bf0c721af20efc60f03bd3fee29d8e9a9fbb01ac7794fc79a3e03a466f4f8b9d823da27c3cf690cd200e443d8ed708953da633486b89eb3134478f4ef589be36c2776c60f03c53a9626880350cd23b0c78f4ea38bea071a743c2bb18771aac11249d18d6211a2113c247044d22be2408f8691571dec4e848a1835e3a9244cc3dd1d0d1a6e34a869a8ad308d42b4489787be3d62447c1ed1dd9223601e8ffa911701947fd487788fa3f72437c4351f1521b60318fc690c710647b4469183ce1a42430c757187521762798ef4837b06a40de41d1835607420ebc1ab03ad1d963ab876483f7079c0fd41f983ce07e20dfc1a9037d07060d481c0837306a40dc41bb835206ea222c4310889111e218844690b70dbc75141d5835607520e9c1ab03a508660f4821888bf10cc22f421583d208523b0c7570ec11d8e3ab8762903f122480340fb903e03ea3e5c81f0f951e9640f87a4907b21bc436481190de20f23cdc8110f35215e43188569067218c419483b911a20ea3d0c88d0f411fde44b87f690132284404478191421e0241cc8a11071202e455880a8ff322ac3fc4859911622ba003c899000d1c6e447871a8c83) (ReplayFast.packedGroup 6 0x43ea911c6df244548f60fc8e991fcd44ee2d6913aa477181c0eb523987fe075a91bc609246b033c7485233819e075a44bc3d521fe225c45483af24632074212522f881e0f2a818c047206148b606882aea18b0fb4862522b8286181c0ea52298bde452a913c381084d48961e3829ca44702d414252218dbe33ba90fc8110fcd4876157921b8fd2204a90cc12107da073290bc3ed08513b6e2028edaa1031a1c840505f8486417a905d20924150d1623983449f271a747c951a98d2a46a28b9c1af22e5454e3009152a2f70f748bd518d80ae46328c3c033230d3e262448f88a08319dc8204ea5890a3a9280ec489203947b63438450a39717fc8f6517f8d1e032a8b5c67523954476208911ca29b143c8a650e389e645aa870c60722fd43261f690e0a1130fcc871503b87b24322001c029000540e611a90889f5f12547d74f91807640e23acc0392075028608180a0835b01247c840fb835a03ea38dc7590e353dde0b88f76a42b0f748be51e587c247927f5c06f1fd541a601d9068a133018c84c50f78bce43da909c3e922313e9e2458fa6a03300e480c4ee7831a3b9a7a4c0671e911d961ef8764a18b17e486252118be643ba82ec24f20b941c603a90709edf10dc7b7520f88123bb2906c3e703910a6e342829a81ff0c3407f4e418d0e3902819c04f206544ae1f4912aa29317ec8a4509f84b2427a4e8c07713a13d460278f50a417185406391eb1d3a1a9c3aa52098812457a8bec5ed22f9481e2f68fed22f9481630785ab0c61480e0e5916f0181480621481cb01463b82095c12b039947fe40e8dd0a1bb0f842f787b9113e06f486e8ea08437086c7a54f6b8c1a3daa8fec3d1083d47ee2f4914aa3c717b48f151f9827a39e28fbc5ff0bc6188212ac25503a947d60eb90a101e947ce1f681c8a3e3181c09f81d4a3df162c31251ed8b063aba8f5c615082e1dd28f4c4c90bca17228f3c14d081e0d828f2c5ef037d431e2f680b301e61e743cf8e8d1072431c0eb51e3816606fa8f0c4150e021dca8efc6090eea1dc41fc86f9219e075a8eec41703b947661da83fb23b2107a8edc3fb04ce107c1db91d9865e0aa28ebc04104a246da14dc0470536083a1a2c02f0cd222bc34986691eaa00bc43d88791dae3c94225858723210d0e1a283ad06851c86016866b115d03fe07f87209f9b015c7e64fe19dae3c047f04e41809a39028eac4b31135474e01d86770895407611a901ca3a3019c07e818b02cd3e4e0308f932099473e09f81411575473661780e71869472e17f81f8a32b1a0c8ca51c980123baa8e3cf2d0429471619982169e4700ec33b8f229e73006479c4f85a0a205ec7c287d4a0a319dc82841458f9a1eac0a251c3821e07e28e0c6690891463e24b918ea37f012c8db51bd809e46da8ddc155034546e60c5808ea36f0a548894fe390463f8a837c68920dd045633a82ff0229246646880b112311f3e3e78f16a36b1a1c8ca51b38a661d0a8d8c2bd01c146be34c848504623a928d6c355044146ae2d785a508c546a633282370d71469e2f783e10ec546967478422a0b701dc82d51a381aa30d28d0c77b18ad1336266880aa33f201c432519d8d06010c2578454a337127484851438096450a8ccc5492321465e3cc88811ed14656255853308a1464e32a86f6a323016422f518f8d0611528c6c2330302021a8c5c64d0ded461e8c381f6a313127c78951878faa1e64001514f8c06453a7d8c549065a01540b78fb0a30b1a94112518387fe108a8c0cf0110f61ada8bfc13f03a53c2e2fb83ef1e1540de3588077206d45f605b81bea2f713cc2ef80b7037e42ec8b551798d061a0429e51778ffa205a8bac6d30bb145ce2fc80ab0bb145c62f190c8a2df3afc022913082b305640ae8024a2db143c2cf853ea2870c7c8a1516b8bbe43ea8b4c6ef0dd619828b3c7350e721982745c6dd0db63a2a8b2c40f0c26057c0f051638c9e190c3a151618bc6452a8afc613029e07828aec40f02b607728adc5e322962114310515989f618048abc5e3229645564228622a2a7033c27d81d70f8218928a8c7a510e1453e0eb82878f821882141c28707520a0a8a6c5a12275452e1ee80b1037d3a2e74586b8a2930fd43b545638ac617628a3c5090b0e149a880c5fb220144c62fd9130a28b0f4488151438d12083a89ac5fb226945060918fbca22b0fb488a48618bbe4344430513f8a12202a89ec701227144763a9911ca277048c29f5139882a1dda89bc5f51d4d44d60909130a26717cc7e8513187ea10a2897c83b0f8d44b62059120a25717cc3b651298d5e088a893c267112d44963978304a2470fa43b650ed8bea0f9c214840b0c1a43b4217512187c60e4c217511f80de0882155c26704260aaa87ccfd913a20d8a451d0f9114544760aa8364a2371fdc1815119881610ba88bc6110df5445609081c4a2271a1410547f1855e1fc427550dd82124372080c1010e461452773c35500e63b9a888c8070fbe0a02887d10b055d44363428208a2171f243f7510984260aa285fc5f1217d441e3f482aea20b1a24342876ea207099c14247658dbe17ac3b2510187ea1db287fc5eb10c143f61fa81c88fc70a1418287f70fc543ee26484daa1f3212c293421f843e3d2a87bc3db0e5e1d82874c3f321d143d63418456843b08741b050f39d521d8a878c4c909ad))) (q (q (ReplayFast.packedGroup 6 0x306496f8c110f7a02cc3f282cf16d2030c133914504fe1b6436e81f90ed2009c221873908b2339290dd26b08364bac95f8a2b018e1be490d8f0b245928ae20f91fd07a628aa916c813102a1fa43dc92e5147248b451552e587a630248f191fb16b9486e5b592e5243647f2975c41b257e10e61f5926b0362105c06391eb1d7a1bf437f874925d61bcc3b487350e7210e2975ca79173e0f4c068841f10264acc1678b2aa5d349ac53b83d3084a20543dc92dea5cf0f4c8f152e5973e2dac916c26724594b8e5958213173d4b8637c8749248d4b7e53b91e318214b7620b861525754b6e0ca81e0a18f0ffc9244eb1952a18248634b1795ce28647588b16a5b307c49494e5389aa394a96bc7bf23c94b562ed8ea6a01309b41e5433983563a343f48339100d052e0a59008a5a7019404952d19416033451c52cf8e9247aa758c4f91d61106e174841aa59b105c064901e9d733ae43e352cb81e61e3c3f34b33966648a451c52b9a5722d22964c4f908ba13a2959c7f90fd2084c1ba92b2a58f069c0d1806701250cfe2d0850f1ee10a861da82a1067d4b162f783e10fd606f21a3c2a9076a0d1a393c0d90e4d42de87f90b7247d4aae1bc8802a4770334202923aa523106c5fb51db9a46447c6e148038426370a3f5c7bf1d41106e4018bc108361fac955929123b54b0e8a292c18fca1ef28edd2c124ba0f543ab8b69173a2f7456e925b03561f1c74687c90fda204c8ed52c1859e4adc95fc0e124ba348a95ec0c923b94a4620b861524ce4aec0638b9d0df2034494852bba552445295cd22914a14ade59492b586ea2f72959d0db076a0aa2958ca5123c62f4a21cc75524d210e2957c21316514aae20d8bc110061fac95592ada4ba038494f8d22a5572f04401841b0fd6499c94f9284a553078c0519256a4cf105c30a925924ce031a939d27317a613d407952678dfe1bf41f584170c2a06c40f1925724ce028c93dc3eb0de2081414e47eb8fd64a9c95483d524b649ec3e152a98fd64a9c070841105ba0a361f5925d186a0f2c1328b9d15ba0a3488752a78c2a3a723f5c7eb018e1fac20882dd24ba0384698828d1e3a1d4c95390c52517496c5b48a7725161f0a953c5b31a5627dc952cc1d0b0e3062146cc3504ea0fac7cc83cb198e0a341448d2f06424a5c68f86c90ce200cc0fd87d1110e1b9426a8e411a4949660f180a924ad1fae37c87eb24ba03846918b9d13ee2b741c0910f1652099c1678b688fd71be420892590fd649d4948cb9d16d229dc1fe8267252248a23f5c1b108220b741f683cb04ca1be41ea8b9d07fa0344157927b0fd5496630a81b108220b741f5925907954a8e08d81290049106e20d929d254543265678609219149fe55c860924fd4a8e93e870107aa44e45ee8add0bfa033c0eb8e8d1026107c1ba82c916514a8639e8326a4ff2ae493f81d6a53f2f741bb89f6a53b1c04063441b9006106c5e052339d6e1092452c3272066150a20dc7012272031c2eb85fd1d5a106c44e88a51d1a20ec863923f219348cc56750c7a4662a5220dc7012272175c7568ec5018e0b7420d8b69218e30427a3ce8f03ad106e0638b691822106c36f8de10e223d1c6ed50c78eca1b7c3948add1e8e4324863441b912e106c60e8add13ee48fc89791f0a47f17ac36f923ea5370ff41ff8aa2a53305640f0488f911e01bc80f5297878e0ef4191472781ae0092170c2e10e4d4a56025820a925724a44958660a5270b7c012480390062fda887d00d080a443a948d1070f6d204613383df0bd61b7c05a92230fce204487d433985520ce40e8528f9d1a075a942c3d525094a3640a928b8f7248a2944c7290651490e3a89242a18f29dc06783ff218d4a1e7408a76a2fb1e3c40d48039782200c8be83d506da0b541c49285a4d6107c40a927b8fc249ea941ce091b6608c46e452819a42347c1188d2ca4e310a493881caa2fb0b2494083a107aa0db438080c724fa107c40a87b92272172c75383d516d230448be8a76a5031c0489c80c7071617f459489f715ba3d1c04083ff019e47d293fc0cf157149f61ff83fb157149ee5ce8b691822099c9115279808e410a93bc081248149d6064901f24b949ce0688b7ca4d70ff4935523387fe48ca938c045018149be0e58429008a3d027f8ceb7084d3cc61098d2090072fdc4018707052a1c3c16382cf018e0f541b680e124ba3cc41fc8411083e204c7468ff124db347c696823d046231b49268d20a4d70fec5be52699e72198400f80dea4cf185420b81e324ae3af400f80a90cc2499617083caa4c7050c0e84c0994da478c60452618c8e190c3aa5225a44a0ca2401c803058e0f541b680c7173a496c1fe9254a4bf221c3e84ff195e640345444f319fe21dca401c2cf058e0f541b6870b10063cc41fc841f10263a3492d4f31900649748d892610bae4164696925f1a3e3cc4594823d18d9498640191b10eea3fc67f8925f9a5a30d46909059165208c468f480387d606c430a841720b2078440181e2a4bb03440678aa2a4b72e748068adca4b309ac92bc1e103c601b406f52559d1e107a82cc3eb060e4162929c01b02cd3a6674c81f8a4a31c8c330524f80ca4772926c0690441492e0548272a493033c30481d6a48f185420b8778a48b04b40e652438e9a1982920c0d109ea03d2900c5f9240148fe05a90fb89ea) (ReplayFast.packedGroup 6 0x302601f81308ba329dc5ce92d107de174478587690db232941ee80b104ce3024142d2c105094bee1088362a03f0ddc20f416180da0582599c065011d1cd63028895109a13ac2e3855a8ba329dc968873b16660c540618b9d194a0f74058826718124bec3de87b91d1a1fa43f28815050a1b64994814d07fa1744208901f0e694ca61f7876d0bb62fa406884f511314c9e1ee929f240e3042968cb3325a14a2e610831525150d9616e8364a643133c834531f845e0aa2989c08115e53d5e3aa92468ecb0f7c3b28f5724454c0e309815f03c941963a99064a5f71edc60452eb880a3a343f481d7055e17f49754c0987ba47ec60447eb8fd648a22e2c5c50f6d4ae6960827e994b0c545b44ca3a4960f2a64dc6810cf61c5253ccb6b016229e25cfcca3193608ec6524b2b952a02c4505433996562b9c50c8a890eae0f7c133833924512cce205928e91c32e7c5be8aa311c22cca947c3e3085d2f7e5ef92b915721edc2028609251d31ce0768c7286730ce43db52f9a5f632146e182371bbd4bd620b8ebd26354b8e30a8eb2a5571a7c981527389ea499e06880f2a17b0c5c89847d19d6e108a18ac2cf0629174694f926b083d09563038254862b4be418a87d10de617423e8c3eb22620c5c3e845d1858e1742470c4030729174697c83eb0ba21da23d8c7b1031122b62f492aa8ba30b4418a92f9263e2fdc39c83a105ba0db41f5876d0ba210449338f6d1d7a402494d88ad11c2490a401ce3b007a4b8a18ac2c706291f462fd8ebf05321dba19bc40323e90c5616892f90eb60fac13a82e90de60cdc98f927303620c5416e83cb1f324c4c1448323263237843e88ce2862b4c7c16889d510060c54585487d910e21f2401c2d1263e27544018315a4d64be437991010629200e5c28c6b1792493440149d593aa4bd458547d19b5a00cc33881fb0fa2221c31d84d51c82375a19bd2f921120b4498f9273066e42f499053258bd20f4c955c10d03790cde2078b0b170a0cdc95553238462370a990c3f9062949ce168931f24e62fda635cb0b13ba31ac5e4531f85a24c760a68bf6843f054410f531ba3d6031c30a86a708394c6685e8bf6a62f102421753159832043453b531387d60f2c1448320a5eb4bd45ee46f587d61ce437a8768a2533a3492440ad8baa02e405646a587c2478a19bcb0b04222e142078bc9044644a488f8221249a1a9403980d1066d4c461f08eaa9e630334798530f8a120952741c0cf1d054c362398cb6a49f019c927527f87c249fa985c0d11a694c260f0806d03c54c1e0478e3b007e0712982c73d06454c0e3508778a3b700f40484c6b81020de4642433798d6476c19b8d34a5ff019497f808ea603019404992ff8016036a741d1e51d0603ba97ed2fd047208cc6d552fd990608b464052fba5f608d41198c8ea5f7373411f8c82a5f30b4496852f786160f2a97ac37913ed3ba60328ee898d731ac68b823f1a354bce7258ca7047238da978c23b1b554bbe1f5820302520c82955c9dd25562f22976c06f00e63452968d2d117ed4bae37c8776a1cb43948948772a5d300340b352e580d23cea971c013017d4b7e23686ba843b056c10e52d188321b7295fc7f90f5d22a691888a89d5f161c757436582be0d9295bc13d068149162fc9244a56b17ac2698762a5630204594528987f60ddc211527f9d563a840849288a4e742f495f49d593aa0e041bb8b0293ab27541ba89aa93c3020404289e0a4db262c50c926d01023212447c615082e223a936c98b06ee2942934d2e317bd407e063901f0df20324157522d87aa1d8290dc7530ef144e6070925d1a6d432675883caa17b27dc1c08b289d63185492c46e99026109a373cfed037118ee374863b0dcd0c5653b8c1107a60c52748c3a9083d254e0a781a29257033c75c441b907243ea0a6c14d0242106c8988c208b8b3a3406683390b8a075a47dd23323c510e679791e2883b3acc09c43959e5e49220ffc1ff06410c567f691e2851b0334748414d88360a341c5814d058e103416e8701253a478489c874d0ea2172c2eb831507de1db475e83cb01861bac377916904de3ce449588e111f6037405880cf198d0c5694e8a7916d62b7c1ff92490f861ee490a8c12851b106c20e828d058e0db4380929d227249f42e58a2b1026205474687b910723ac461083d107de3c2c3b68c0921921b6405a85e521f50a3620e839505aa106c20e839507d649ac1b6828d0de61da418a8439115a28645288a3925a2084c070926d217a3482456c3d3083e204c40a8e8d0f72478c864477d87860a7221cc3eb0de61db42e88769082e031c21c8ebd0dfa1bfc4a99166851b49ac5ef8a79173e10e41e98adf083e204c746900c829b107416e828d0dba0fbc061814d01c249749438cc68e6b038492e90c90166331a0a6c4110362053406383cb23ba110e37e924a851b107416e83eb0dba1bcc3b68769059e1cd439c84430ba2172c1f582dd05d210447b687771d7a1d4437e926905191b7620d8c20888706c40a691e7081e0f2c1b286af04da3ce4112441d883a110c52883d30e02031c93e92b11e5e49fa221c41d058e4a741fd844305924ada221c0c31456338c4098e8d1d6202d4864441d883a29441e992b117a61ef405987a124e51076974841b05d2486c20e92b7256a29dc5ce877d184222b41f78f0b1e02)) (q (ReplayFast.packedGroup 6 0xd6c081522b87f648aa1cfd1eb07ce4c5c20b861503c20d6481080c7035e040c1e582b1059a3e641cf81c48687084c15687ff0685428600590a0a64f18443bb53238036005406d52519d6649442ec531d9e72007c06d531b85ce0f2a641c40306e20b64641410382064c6639282e6a62b0b642018c829d0702c40408e82a62707cc5854ea99d52108294cc61325314c0e1bd8bf6825717e41f880bb0255443606691f494db042c5364ef19de24a1a85ad0b5221a1da24eac2d913a94bee1e78304a5eb0f3c1e88b3a8ec70f543b1478184ce0f5c3c052b785b20dcc95b43b785b20eda974c37306094b46005801b02690a063f0878105e60a0216bc7c30f8e1e043f682d725f60aa221cc43924914af61b79254a4570dbc91549d587b2275489c52b1803a005c06d45d181c2343a1dac3b505ae174415452ad8036005406f512586e60d02860c40121813e3e3a98f8e9d8f0f6489c8ec72249446e5fb911b17b90b96172836286070b64181529f8036003405f5291803602fa945c373060123ee1e988fa94db043c5365287899213d427549d58222275288dc36f1781110e74684428f4f446c3d35285819e438293ac5ed21f549b636c9122a4d33b1c0dc525d81c2331a90dc41124353aae96682ae85e3103c981427f85e209fa221c81323f906160c287ba85f70f8417d42bf87f647f2158c2bf08850ab615883af05590bee3dc889f1d560bec750522ba456216a892c111224948ae8bb841ea2df1c2c063513987b217a408881bca1d70fec2114eb1807e04ba74cc403245532963dc81bc9907050c303834121d60752595c67b0e7d2c5e58b8ba306f62f2258bc37106ea2ea24eacec7060926e60068015011d0c5600e800f017d053618a814d19060fbc4dc82dd081a27540d785fb079609bc9014a79a646377a515c047008a0c824eace99029a320c4dc82dd07de0c540619287185e27541c482b719c23c2c1f78eb11652333c18b83130ed2337c387823119d9275618a814d1d320b2c53c82c9263126e664183ef029a26e40d884131d7a27542fd913122de046c30a91392041275658b89d5029a0a7c18a82e91d322dac9438ca493ab0c5406149b9862a320c4dc8ebf05d2053414f8e99162e2dac6528b2b13aa0ffc5158d63a252204a652cce30742093c123825d04b608ac66f8ce119da32946314c6b9e5e48524eacb53016229624dcc9b9059205324dccb171d32320c18a89d513720e848b791010e2205a47a08ddb190a03ac69149b99d322c5c4ea83151ac60e846358c8524fa49b499389b8a4b70e4c9094d4599fa32a40738d44a30342f497480c0a2733acc39350bd80260024060476f87de1cec2fb876e807b00f48004eb1a62a27da74ccb1726390c361f6830c82b7056c02083209907320c6104ca788da41a2186c121061a4452652cfcd0cd600b474c4c83962e0ba49484b6ba53e2fda58bc2cb029929e6061928719c5278611a8ca691c30fec20f47df8cfe19ec19343918caa19343aa4339a1d60cf20adc3212652082a0abc15b02ae0092184c4032491053618a814d06120e1c1c482d486130ce41848315029a4ab416a824704ba096c127822b25e90ce618483ef029a0c5420590bd255a4a1c93a8c2f198e3af40708615018e495c38386fd0dfe007c8b3876886130c243ef814d062a0ba419c83ed038a0c4c16a824704ba096c11592bd062a0e449688b6a87230c240a6831506da329494280b517d10ce618487df062a053416a824704ba096c127822b2516185420b831505d21ddc383870d250e4c4a184c40b029a0e441f187df21ca49d419c81af039607142e5831706121bec1e587071d6244e40708d211a6634bc3ae92688673102c93a814d072243941f183930fbe0c5417483390362185406391eb1d62495c98481e10e0e1c3438583cb0016023c03e8307014215bc26188e114f22c5c4f08bdf991e320c1188c8091c333846768c63046e4c4a19cc8e101c22f7c690840104260ce23efd1810fbe0c540a682d50456093c12d825d048e0ba4070925d1a4234b463690851a3d460630a84172551428600480de8fbf02bc18a814d07260e442059275263640848508c6d23024ac43ef50a1829a0e4c2059275015e01e4850925aa637028c98d80e0a4b72234927925aa637185492b531399c233b46318cdf19d233bc016866b03f2124c780887b23514bd675f831505d24a1c95ecce119da318c8428cdea55b42f40615181a626270285ed0bd2291421634a866b005a46040fc4d639c7600f400980bc937326e40408ae693f317ec0d7910126361b34063495f82764af20ffc3ed025207fa36ec3d1084917461088360830b01fc0c2430da6524214190414d8ba21b7488085fb07da06bc37592f513f2257c0a685d107da1b748a49101062a06bc8988ebf061a358c1e584112559257e36e85d122021bac1f686d91e1617ec4fc81af062a257c5c28b5317de2fa498d85e5016a2b0c806912f21f54ca6190868906491e963d280f68dbb27e436e89f917f20c545a9931f970a20445f4530f881e0d8a968c0b518250876207821ca45f0b7491752c180f6020c10b49f98ba20fb488c47c98c0e161c98743b78f920eda4d0c0b50dbe0a0a3efc9f9137226844d583df04ce1014975900d0f3a1f7c3e380ef04fe1fb498f47658eca3042850d0a101dd) (q (ReplayFast.packedGroup 6 0x7c4b380bf258a4b5c4b680b30a0633a29fac011036e007c05f8f3927ea342c0598970a58b259c9fe85a92589437616e838721b94ff64c093fb92e23ce49fd88670f72227c8f284d5234d4fee96b85ef1cfd4fe60849310a5af00440db801f017e25c421a80b325ae33926f8c4d31be14ebe2798970a5af134426792d6a58b10d421d85f1275e14fc394810925894ebe21a843b275d4fde3068eb298af315c314862b1d654b5e96b91a6a7eb147428f92c49e7310d46fb4891886e10d4248847f1cb5213e79c80de8e631234334884e869f3d642428c4086930d3c1a4463f90f6221444886e50c7e1cc27e9c0691fa54fce02a802d02ea08e404353f18c1e18c201ac66f006915566958d290c3634da2a8c5511b3a155470245518aa615446d04df39be6359c28e8d6e9be7148428f8df2a7df14fc87385408c5f17c431753ed8076112a336c66d1dae21ec06551b980ce46e278ac23700ae471a760c29f1f9915f62be8ec11e294f562518e34806b00d49ea53eb82f210ca9f4c32d0a924742427c87b10f2220476b8f250f321a4c0178fa927c2464422485090c0a13242f2884ea7cf0164015817b010d4f960ce8096a0d7012c83553e380ee46229f0c05502ea41d29efc02f0b350a6e18f829aa7bb21ec31c53db8cd212347d453d9808e0a4c7a04fdb9fb63ea29ebc665115d117e34a805710f2220474b8f250f323d6c22f814120e94f5626a8448a0eb123483a46b78cca1ada9e9c56d2149165e0bf85968cdb19b428e84cf08894f460348041048a024a9e7c6871d254f369299256a79704c48908136a79319a42398f54a78f0f9c0e253c58d461b1a129c67f04a60a5410453c38d9209f437251c78d2a471a9e0cbdf047a08dc6d553bf87fe180c3eb53bd819e13ec9a953bb8c1e10240f052f3805e19bc2254fbb896e3eea7c9c22d1f25151e033803f0a8d18f631e8730900320047ad4ca1a5e608cc1168ca0a773242c486836f12114ede0328090a4f3094c93c53b5852640ca93cc29324f13cde34e8f36a5cb0cb49724dc39b5a370c1178c8483f700ec0fd53b384fa32429d8d2331cf54ebe2f8853ca75b182c86f53ab8376211430f514787d21da27f7c5dd0bfe451c7f7861ea533102494c53a9827a100c1434e938be21674749522587d607f491253a7a6223cbc0ea51f1a0763cbc8f850d585ba0e2c86a53a58826185481081e1028e1c9a9d1c4150ee54e863518462a73f035486748a3a1ee1cbc451539d903a109a4fcc3f513f144ee2fc913a8e4308f439052638806498a902c3e7262d45c62f89204a2d700dc8b5509587b245c278fc23721291f6603187d8813b01b478f405d80ba027287cc07521f14e6e532858314c51f461e987d0a73315b49c84cb39966121466053979376162c5b2476187be1d829cac3dd037d1f463e881be820f0464083514f819a453a3dfc7bf21fd4e4e1ff91f0a72301d42344b219c62188a58ac35f0ae92c4e2ef85dd163516362c68b130b062c522c6c58d0b122c829c0d37f19664e04660538f8c4a4e363c38426a717006c00680c0a7131354674538781520f2a530c5e10bc62982922c3ed24894e162468e60a45f06c4917538387a606fa9bfd37f1cca11d4735538188e632e29bfc481091a39725c6c5df0bba2f92588c5df0bba2e32501d15b1405041e28981068a0314045884bf38bc217745f9537d9d1e1b729bdc5e30bbe1774531537995aa160c56c520787ba481a8c9c64723254a8e1f692d9064a0c8c0f592a2a6ef07ac0f68262a6eb02cc4fe537388aa003c330537185ba462e208836085bf192c32c86f6820f0b7c0834a798c86462a288c5e10bc6177c53543c187821442297ca791b59036e005800901b514a629785289047208c8c64a718bc2178c2ee8a709ca7394c72b536f97d62d5490a8a5aa6db399c738848119794dae1e083b906514d3e562934f151539261e983d107aa28ba71ccd231bb603a46714cab995638e467480e7191538e607480eb18c538d60358041012538c63e081d4995734a466380ed18d90a1e301828703a9327e05a80b114091af616e86bc993b017c8e24b9f993e32ac64e8231047a2e7a655cc9f047e08d45cf4c9d993a08dc7184c9f993e32ac1168239173d32ae724822f1955327e71c8e350466327a9b4d34713e6160c4f7536787fa22a29a4d34917e94d960a785a70aed4d8e0598a22a6c317849afc5df18294d762f085df17d94d6e1f681af25273af494983caa6b3193c321873ca60b07ac0f89304a6af1ca4454c3d5115248b29aac9a30b1e2b52982c65d0c964c129a9c60307fe4d4631187c103ad4d3e1ba8abaa69b277c2c78bf0a69746940eb514f880a453a588c4ff1621436e20090da981b17842ef85dd18194d262c18bf0a68f162c2c78c16a68b140427f8bfc8aaf17fc2ab53438b162fd2929c01324a54d0632d86510ea94cfe89c8f2f1d314cf632d86490e854cee0d8907703c94ce62fb8d690ed54cde92a924888870dbc2218308a66b3d9485781c4a6671e34943441d835e1072998c123039910762fd841ca65f1a2439f514d8bf245327c2c02f1f094cb62fc81caa2330f9c88c531da5624c74330507782060f2a0b0d32302c10b8e00d82e320ed2c5e58b8b0315f20dbc585532b882e06bc1fa8ebd13f1047e05d811f03890d6e1ac839c8207) (ReplayFast.packedGroup 6 0x90481b4f3984a24f5212cc04104b13c6e7f190869dff01a41248fd49147179c4514ef18086114a759c02d00aa021a73fc0fd031600fc7f048898d1e222435b4e018cca26026ccc66b1301315e1b790ea85870b0c04949f9892a2c624c2c2b923592606153805b238d25f60338979831602424bac197012d25c627d8e7e92c70ffc1e985e3246606fa21bc50f0b3a14f20ddc10d03750b961e383bd06410a0e0f98282804726b457d837d1619007e0068f7880331c7417240118046500c0088019003e18344b1862b086e031c06e496d87fe454a19dc33b10cd259e1e7837d0845258e00893f7078a1dda4abc3d51ec5253e306877092833c2c2d9493d84723e1249cc4110eed24d696d9316925f185437d491b9ba638a41538d3492270e1c9094907810247d2481d4231b81028605083ca8ee7102c3b940238046260247fc479092632ba21bc8ff002210dc6fc8d2709c2380247fc01111fe137c26e8d3091ff34a400884e51c190046011898118ae004247bc5e70a12043c45148d3881e0782465cfdf1d5d004601189810022007c05f88ff11ee007c00c870101be408437c89710166232c46980d50c123bc480648ff89ea25c247bd40319d218ac3148c2f1d6523c626490ce91db084c6cc48e9a4aa4e4a472c58f2755231626884cf19dd22de77f877491670ffc36e48918c02187a3d8c3fd0849197e6f593891c15195e75c81d68ca3178ca2445fd8bc60f4c9df45198e1a34a227bc8ad021a1ec221dc83b10d508962c59447272503963bd922c8047197c011801901ca08944fc942507ea45242fd86110876058c47f83f5229217ec21d943f2292185c8988f1b1b3e25f409f88c488773a9c0e4933c844b25c44ba822501ca06bc21d92e309e6504427b443b89e60894a08843b09ef261447f83d5277d10ee07285f909e6180411294110c46219c438889f103a06bc4c2897921fe43dc497894f1e72231494489571d5a37444a044358f0e108a072c43b0cae23944b68437086a03947038df712ce11bc986443b8cae239411285e3282203944b388910b0210ec89e84f711fe180c3288e8d10ca4ebc30f44f7a3d63a74a15443b844a259c44885810bc617f430a88ff09ee0ffc30f912910c9039611285e303520394459861511fe0ffc92483d30f861ee48f1897081cb006421a801f0b9617dc89e93af12e225e44a08601087623fc072865101aa3a343e58d25186e219428c91e8887710dc21d936523d63a749a04657844a195c47285e307a6231445b88b30bee18049d7865b12f122de46285e30c2e008c00c86110c2a50fc0b1897d11fe04fc1ff8d9f23e216cc785894e9167006400f913d1d6625040d880e5234623fa32bc6570449196e2c7861f108a22b232bd41112d9194647f900d12810cdea23900c844b13ec00c801f11ee24e406e8963044a23a432b80190022007c16882cb04e623b447880d10c920cdc04788b3010231b2324c5e311310cde20580230cb6232ca0d81af07ce0e4c1c6931a844b180400f801901ba1944324801105a20b2c1058225066e241c4818edb12250cde16582d1019e513407a833723ea1e743cf84051d1a1ee448d893522c23b14a0c88b721c224f2a0cc38d28315136690822f046e36cc3898d3a92b708bc6d94939882e185400f929d24ad248e163925691ef006400f82d305920b3c06f89391246256c81088f692b7180476d895a9e73105c30a801f1d3a495c0f087011e7125d62f085df12e9512e0689286a893187c4229094a88f1f0430f5445880a47c2a21c387085d510680684c901aa13cc867510d880a4432a1fc8c50b1625f2a1ec5fb07ea50dea1b9100a8770fcc3798768a1a70fcc869543987fa107aa1bc6f3240550d640a91fca867099c887c0d5221d50c66f98d6aa85f1bcc891542d87ea0732a15c6510cb61d54a14c41722bd0c961f78324a84f11d464753658c264d92a12c1af0bf63aca944c3d5251121862798860a61b10dc703930d08e63882a11cc99045e3752a10c70d018d507e94388950f6d507697e8dc2a83744644655419a232234aa0bc6df22f55056433889f21ed504e27f8622a8231dec4c253ab821a4eaaa07c0df2041146628c861ea807500ca06c5030c69096612c820ca81717cc306862c92db25b44c24c57835e315aa04c0d1198d501e0678d36a80b182c2bb54039122259a841c4092105500630793ff8bea18c2448d3ff11221c4ca008437280612246fe5403886e10d46f45401886a11c423e8deea7ff22449ff843708e2120c6fc53ff886e10d44488deb08ee37a29fec2c901bd4fee2e5842891234ff49fd889104be38529fed3fd08e610d46f653fd886e37ea9fdc011003211b40498890a6ff4dfc23f84950916397a962c6110bb13d5e238847d1969224621a8f57258a11fc238889108fa1c4c65a53f5891232ea962cf5711224b1421b8435092a122c3898e5ea58b10dc21a8f57112232bc244871319753d5e21b84351bda37ec23a8c8c9643180c2018b209e73194432d814f1ead25b64b688e498af17d49fb496d92da4ff479c84371c0e4b142388c571c354c363898e12a58b10dc21a8df708de381a448c891086e10d496252d7891a4c32962d2c5195e11dc65852c5890611c465b4891891622423dfc7bf242925b69fd898125ae25b462bcc571c2525b69fa8011036e))))) (q (q (q (ReplayFast.packedGroup 6 0x70c0c4807f1d7a205c1fc841e8f0f1e1c21341f583ea3afc325865d0e7e33cc46181eb19be19d40f68ce10456097412d8ced2582318a0fac1ed19c207ac66f822b0c96003c010865d025e333c01b88b5119e0bfc0fa8cf311621d0c088825d04b633b4631869500ae3f9c3ed87dd1dae1e649ed8faf19ca14cc67548cf83da33840f58cdf0456097412d8ced18c619ac34a8057247907d60f68ce103d6337c11581f505fe042c0878cf311ba097412d8ced18c61a5402b817d01063f9c67587db0a66470c67248b5923a22d408588ce91a307b40f58cdf19c208b4671474581ba07b400781eb085a337c6708917046208bc6768c63204e1c4c3858ce719d21374678442d801e007406040dd81ba245c3a2892d016210b40578411128e3af448888d107ce24dc4b5902111de0ffc6b191fc922310b43a2892d016a07ac4b58c3f01a202bc45f825b122130fe8108d2311f3033447c496b802e007406f494783624ac462191cd04b6308a3a2c2c90e89236e09f8d14917f347c13e8d2e8e8b037448b442d925a0db40f580b5016210b43a2896b11b607bc0f888bf0795236e61f827d189522fe46d88bf07da0f9c4a3837d12b125ae05880b5015e0b7c4adcebf11b524463888caa8e8b02d406e895b01d2039c48881ed001e005c0f587451b5632046d9825f01221c443868db708da36e47008dba8e8b09f40f6800f002e07ac4b580910e8a098a4b5c1ed08da1b144b58dcf1c3a382c33589810e1a388a4b5c7110e0e37247048d991c19256e207840d2562101c0f6800f002e07ac68f8d2104fa34bc16a895b0e221c1c9bb8d2d1a5234c404891af09ba349424e8d2692b71034958870f1a5d1d163878c90885b50940578ebf085a260c0579141222a02d44a3872f12d51bde1dc8360885b02bc88a864b0cba3afc8a087450cb207ac6de827d0dee389206ec0dd085924861f38ebc885b24844ad8c93254e10b2649c22b03da003c00b81f103d6370a4adc9211c7202c405a80af03da07ac216838b1926479c076895b0e261c449e08e1d04fa36da4adc1ed03d6256c6e44c93832e0674325800f0cba07ac46d894722823afc0f9874512d611646f98db4885b02d4115800f002e023c64992fd080e10b445f808118463af28f3c1ed03d62f7c640870f2765324e05880af287e0e1ca26942311b12486115800f002e324c4758e3923ce023c45a80811846513c490944d25f9513e2039337885a3af297ec22b0745479e1c5838d123a24841ff83cf266d370e6e191e7011d324e8b292a70456194c0f6800f002e07ac04788b501022f7c389870b1dbe322c64984dd1911037611581ed001e005c0f881eb06da4bf404791e70456003c00b81eb03da4bf404980af003a513c115800f002e07ac0f692fd01260074116823b1b9a12e46e480e901ba3482a27cdab046a36dc25c8db301ba3f1a71cc22b015e07b4007801703d600742978dc3012612e406e8e38a89b1064057943f284a508e115801707da445475f9307214e0534a118c98a87f07b40f5807901024bf46e1838b116a02d445f542b920202c4466542591c602c4496542392c21dec4c1512585b244922e7c36f26290ef637585cf0eee172c2ea876d077a1b5a2e7c3b907861db42e786d6a08b43ac78e4d7f8e9e4c6a4eac36f13a935861e7837b083d32a6380877898ff1cec8224c7b98f631fc6d2817b1ac131ee6548c7b02ea35fa654c17102de32a2a0fc0f522a2188a657cf57195d506e0098009017d3eb6204860f26124eec90781b107d244ac2178fad014146968d281d48fa317b405987d0a8331d5c2f388088b8f17b408681bb087e1ef43dd883b109613642e38524a823507c8f154038c0a13e422e84ec9257492427d892aa77f177c27f93bea7ef04fc2c58286a62f104c98b53ed8276074276cc67b1db14f563e08970a75f454407a53ab8b161882366c6cd0ee94e9637c8784a1c3078c98490e0a73f17fc90053898e9e1d2c33053738b1647da3c3c7870c4143ce1ea90f308494d6e306840b0ee94d0640a933d82121ee498853399d1a39e2990c0af1d114c6e3088770a62f183c776801103c14c3630685f30eea1b343bb52e3a73e4032849c5f521dd1f2609f87c89b2f0d54926469b9eb6424c84c454d8cd215346d74569846a19942b4869b042e365c6df832d00ce03f48e887d90ae636c2846c66900ae08dc8469074a5b3028c0228010a547078c1dc81caa53301947e24ff19fe2452a366c6a70eda1b3409c51c3806e3b5c78091c327d93e1e01b86b91f0e21ec0879028a52719dc28f93eca48705bc759523380e23bca916ce111a6a03ac64b52018bba1882718c6031c62187a396c67308623c8c0fc872d1d151aae35582bb0692088a74ac6bd0ea91b3e36780a7099500460088e94a3e300449d251c780224a628d6c01126e5468e00892a2a2d3004496c516780224a4a8a9c01126b544a6008933882af00440ab414b8022052a393c0110e4d43ae0089242a1c30044900415980220562867c01122d1412e00891669dc300447704f3d80223cf26b4c0111ad104e600881388cc300443304025802200927f1c487264108e634a80570cd608e40168fe31fce40dc04383732096422a81bc66b1f393f8e34a866b04723cb27efc2991e813e16775864d09951536035854c8c7b199c31e8fe89ef3) (ReplayFast.packedGroup 6 0x13de2f983b90eda1c4489943c5a1d200042f986590ca6008432e801d2422183426585a50b561d5428a8775078a176221bc5f3001e07bc00b801d07de459c3b685d70e2218ca211d12b0e0e1e121b4c42b1a450d860d88816865337ac96b8e08864322e40668eb8831b0f842f093b105fe22a206ec77b07c2109440a87b923ca227c2f089270bfe1f5c95a8924818b0f843bd83750845016e007802106d20634190859d0262016c06e859d1162192c32e873d1add016e0f8864b06d20c8432e859d0e7a0634010800f026207ac19483b9086e0db449b85a308ae160430588e307a625dc3bb87750ad61c3406288c712d2043402d84f6864306341b4832106c242fc21b462f91860ddc4aa44378c96003c010865d03d604c49504361864206341b4841906c23b1400243618c96003c010865d0e7e04bc74988b112890c860c6836908323b141ce83690c160634007802103e207ac190836102620ca41dc87770e1a18d21b0c6590ca6192c32e85f10c5e10da190c6590ca6192c32e873d062e17c42878744831b0da447186590ca6192c32e85a5064206341b085f10a1e049c3a2c53f0c5f233c28191ac86c3192c32e873d11c60da4190818d06da0f4c3a2836112de481c49689372682107a1b0c3d31fda24720c6c64b0cba1cfc0c688b112ee25344ea8ec512a906362d2860b0be210dc749818d21be0d84317432186420da447189830c96197439f800f03e2253488e895505b20dbc76389770be210dc467850308a91d1647987448643260c19083eb018b031447149118bde0f4c2128911115123e6388829c86d30da447183d311e61d144a488fd087225ba16fc8f912750316496800f003a25bc16f80c5016e48824a4c6530cba43344a3c75523d51d161ff83fb07fa23bc866893286d3230c471898306d2252420b87450bde194c00780210cba251c8f5892d0eaa0fac097894d02163e7c1ac8d6492931d142f7837d129a0fac496894791e6031c49f86f907fa099c8a587b70fd23aaa1b4c0170042058c461894706da0ddc1b48954928f230c1e9897b11fa23a61ff88e8928b03746c3493783e207ac7e5491da5ce25ca488c729102a4cf419348078352204c40a88070f7209dc9ca432183e207ac19048f38c1a44f246ec7490f910c861908127260923562d1863481cb1784072474583621d12467c60b0b3a18b2460c0b1037122f62c79200900317844544745882e3af206ec0dd1002230206ec0dd0e8a252245dc5fb28590016002894312a20df445d48b98c0637fa458c9831047208c4a6484f890a4152411c72f12ed205e20483e91d79200645c811111611d1608588dc8ceb07b400b802103e2058c98781668ad3183c00b801d03be078420980de8a9b0fc406044bda7822f7c6e6822f1b6d0d8e0f681eb1b82375411887131c4104de00780210be217d409b43618ca6005c78641f585b23b1a06ec10d021e235202dc05b1b1e121c6c4405b88ea11ec6c54005800a0dcc1b788bc800b22e41bb8944800307b4007801703e207ac00e832d01ba1d140fa80050e52016c1b1841106c212f48d18327017a062c66f8ce1012211b433a822b0d8a33b431c821710f6000481444bd929a0d8e00281f501ba003c0f5801d01820d8a225c017003a503a1b4c1ed03e2462a1b1ccdf05f2338a18ec0d1019e23ba02dc74503ea07ac0f682630d8a07ac0f682630e260b244b286590ca6192c32e801d109e24fc27c80d11a5100160fa874501ba0cb440b831d081e103495883b90456003c00e836306d2200428b853b119e11b4411808d04be23cc002805b018233b202dc46d11e6016c2a684bd0e2215a422548f383da003c01081eb1b5637346e28fe127b9153632981eb0d2a3f9c74b88790d72401c2a640059a4634ac6968d250d2a0012411c1ed03d6208a467c53b0c9607b4007865d03d600744798263119e1c4c39f8cab218a02f2479c1ed001e005c00e8091039223ca400d2b107720d8c1b4864b03da003c00b865d003a1cf43a1880108ae233c048812111e7062c05e8cdb19c2338c6758ce500be407412f8cec919f07b400781eb003a098c389870f1956440405e480183da07ac40088238d8a098a400c01d001e0084046813101823afa313c4fb1a5115a602d866b042d112e0f681eb1b5a36ac6db8d1f1b72016c2b443698c96197429b873d085a07b4007802103d63afc098819904c61c4c6554363a562192c007865d03e207ac00e83210e7e44c405e8cdf19c6331c66782f7119d0c7640b81f50e8a08ac06e864b03da003c0f7865d03e207ac00e832d06c60d8447980bd19be33846178ce31fca145c18e85370a66333c6728cd30cee41443e687d51d2e20a47ad844b19ce11b47ec431d81ba003c00e881711e602f461781ef0cba192c196874503ea07c40f6836306c20f2c7f28ce319c207ac66f822b19d60c7466782f702fe230c0aa8627034e0da44008ce6863b145c18e853b1ebe33940c5803b0cee318c24588231f511ea617b8f1702fe1ea2479c1ed03ea07c44798362800b001480e48f3835e192c00781ef002e07c400e915307960fd47a74817803a003c0fa80dd19e602f42088816919f23cc0668930902f00740078017234607ac6de8de3189a07bc0f883cb038635bc17b894c83eb1d1406e800f003a0cb41c4838f018207d20c4c1af0212)) (q (ReplayFast.packedGroup 6 0x4f9c089c799110218e2015c27b1c3e1a4c6b88e1900ba325c0be8495005631440898dbf009e41bc71686670a4222bc42882371b42374c039905e822705f4390405d9c3201746df863f1c0a09ec70f8693022619ac6b8869b0d963794721827b1c3e1a4c02180611fe63682365c23b20551a6e115825b2056379231fce1900ba36fc089827b1c3e35c431f822b0492096c6e9902d1bc918fe70c805d1b7e09ec70f8113093a2c6411883859dc6374a089c04304f6387c6b8846d08fa123c7028e1100d646741da8e27012638a4115825b1bca222478b405d9c3209ec70f805d08fa123c7028f391c21017670c805d1c0a12743c1405da3ae389c3458251206233d46de8043041a0ba4105827504f6387c3328d710d26017470883851bca026471685210c7e044a1c2c6930cca313c629817f0d6a21ec43c887f110a3a5c40286e50c760d4c26f86cb1c5234d42988dd3046a3d6c1c2832f07aa1a6a02ec27b1c3e1a4c3458251206233d40218d71095e4b4c9e880931a6a374c03381e900ba36826dec4d30f0612bc7084dbb81be07649c3432b892e0caa6d6c5330acd36667718e049b2f03ac69a427b84f634d42568c9723aa1c2c7028d8f89ca38a2256c27b1a6a01e40738cf5095a48b224dcd8b1b7d09ee24d8dbf04f6325c6c5d27919ea03b46c4449b89363bdc6e9449b893636263898e10993b3d1467a449b835a387c64e849b1c0a06b470f84dd0e1638a264ec1ad1c3e09ec64b867d01da3edc67a4671a2d638b213dc06504be404a0d6c67119ea01240d68c9700ca09ec236848f0126386412d8f291e424a646c48de484f7019402482310d2a19ac35c887b10f23c0474b8c3b1c0a1274049809104b6379478b904d1b1506b63388cf5014606b471382310cd603246278c53005a124c8d48f1510f621e414f8f011d2e1a440fc827b04f23c7c26e8e0500e23d12338c67101da325a338c2310d2a19ac03280430ce2381423c8d8f0962386464e888b1bca3e4c8158da11ae203f43ec4c9d9c3208c4702847909de023464e8de5032215ec2a88e2f0c6a186c5924d8f8086024c048825b1bca327470c8f291e423f146c4ce2d1b423ddc6b84c9d84621a547c9902b1b1519c6021806504621a54335919b093a38a404980910ce2096c7138de521ea362470c848f205632746c5cd71031636826c4c49d0b4248ca031c69d00c639fc3ed882f1fce4fa479b4d87847e325a2a7c6bf1c5237942a78d6f894e12dc4a9ce050cdb1374708454f847636fc8eb8e2708da1afc7148249086612bc9da903322fe384467a827510f6134c442895288673864115846d1bea153c702869302e6374c35f8e290866379411d8dbf23ae389c8bf887b10f23b5c792881f00c235c44a48da088671afc7148693086600fc6b8881f10423c9403084e51b4234d415c8d9688673ff47f9816d032e3684219851f1ae105ce349822b046208d46df8de50082475c04c8ff31c4e38b46d0851d00c210cc41781731dae35c401a831319ea0a4c817454f88da128c708854f1ba61a5411882351b7e37948eb80991c4e19b4716454f8d7e1ac4714854f09c3138469a4ca9995233ce34993c91fea21e46b88f2519d725240308da0995319a412d8251049237946df8dd3127640f481c8da11ae239fc43d4c9381da24f467a8c91a5b235c263fc17d02ee35c496c8da08b9317ac26485c8989b44c48a485372421312e0178fda988700bc245908e987f0034004816697bf010482b467189a619c40fb925f2785211684a884526e527561e987b282ab18440aa497387a6204c40a8e8d0f7239e40b981bc92df08fc83d493b80be24ea4b5c40125651d1627d87448bd3168463f41bb8bd206ea4b4c47f1ead256e11f93e092a719941a94951890a4b5a0aac1551f1d1ade34786b69297180c76d4949807e46e24a2c415195109361268fd283f719dc0fd42598cfe09621dac4a320090a061eb8280875b0eb41da434788020d1a1d3c3a723b10b8e0d982e2927708d48e24929a4a64602493c3cf2455249630292c8923b0f7c91142a188020a8248ac403256d243630893890ee9242630886cd87d2102c36686fa9203177c58f48e787fe24aa46fc5e11659235e9549140919f0ff42dc85bd09d61fc442383a9246110d621a8620919b102c1e548b580b62582403c3ff257a3a622fec36f05b24bea225cebb1ba5001600283f50bf60074a1b42df8c021f5a05fc3d307fe180c2fe842501d23d1a002c0bf000a003c0f781f1003a0b7c16380bd0896509461782c9100e0fbc7d5480783d6003c00e80bd19be30c4000880707362342403c90d119a2404485890927720f4c2f183fb05b2201c15f444b801e007405e81eb11be05344a589290162337c16481f312290d8627d928285bf112c1b088b505be50941b088b525620c7466348b5801e00747e74361862a02fc16a82df83de07ac1f986f3053902fe002800f03de07c400e83e906c20b2c95888cf05a202fca1282d3185e331c1e582df0856234448a8905116a239a467c3e90bf650bc93848c781660c8245ac4ff0641205e27d92668e8b0344324456b91ae02c448f451587b2478a002c01d0be600141fa90e9240513de05a9144886f145485943c58b4a254a002c42321d20c54007802100020f1427b8437025e00141ce8ce31aca22d405880b512b5) (ReplayFast.packedGroup 6 0x51601581810e4236fc3458241206246fc67a8e2700524f5a01ec1ed006211b40158c510932125c70c8e11007a38a43478f791b7e08f480388810f3203ac69a82b920b6091c6f2818127e6000c6d092d919e900f601e822b1d0d00f601e863f1bc900f601884991c3211b40158c5103023de415d8dbf1dba00b4196909b1c5a1c1c7139187210233d2018c02b009a3fec7168667006205140f3803d192e1e0c6df802d20ce3c0443d81f721ea389c35b8e29041a3d5470280771e25083624a84810926386470293e31c2107de3c18dbf028a00ac7fd8e2d006200f464b802d20ce3c0443d87d311260be428b85350c7a125470c403d83ce00ac0268069007a36fc3458567048a08340938094807b07dc70c81e7028a00c40158ffb1c5a085c0158ffb1c5a419c019803d19e9085e780887b10ee36620fbc1e71dfe00aa0f3c02b20da374c01581450062013470c81e7092a11f42478c971c0a3844035919d076a389c71486b710f23a5c04f89791b41079e0a286b300563fec6e986951c5a00c4333804d1fd224ec4408da10f32079c4be8c9683cf0db40158b191c3201e40c082630006278c2b38cf5024e0a4c7a84145805637940a28dbf02df093c01b41459bca05140b782471ba505be6f2816f028a00c40158ffb1c5a199c6278c530d2a096c64b802d00ae079c70c908b042e21ec43c88811e023a5c3cc869103f2085404382f305fa100413381771f7105be0a2802b04b6325c24a816e828b051464b803103ce27e470c41e7a0da00aa0ecce11035a48b20b7d06d1c3105164ba802a806300ac11580311bca00dc6df823d0462325c1268dd2806f1a2c8354031845600ac026823f047608d464b8dbf1ba62f7c3458567024e0832015c27b1c3e00ac0188de503b200dc115823f047608d464b8dbf1ba6010c7948bdf0d16159c105820d00d20a4416190d5249900de01b8e0503b205146d0816f0062379413d8e1f1ae2079c716896f1eee325c6e980432001079e0ec80371c0a00c46f2802b04f6387c6b88f290a66325c2b3848127ce1f3c6df41d9806e38140188de5005609ec70f8d7108da12c42908c96828b05140b7c02b04f6387c33586671b7e36b471641458062379413d8e1f1ae200dc702802b12de325c0218f20806f00c46f2802b04f6387c6b88c51093200dc6df8f790ace374c2998e2d1eee01769e98da0806f00ac24c80311bca09ec70f8d71006e08ec02e8c9700863ca47168f211b423ddc0b88dd321361ac412492e480bb01740188de504f6387c0a28dd3065608e20a2c02b09323b8a02ec0311bca00ac13d8e1f1ae2314434986950d1e38146e98e2909323de483889d10d7e0aec6df8da10a92325c76e8f1700aa05bc07c832d028900c613d8e1f0062013e349869b1c0900c60158c510062374c12381d9192e01746df804f0d16417c818806f0c7233d202ec02b0062374c12381d9192e07dc7438e2903ce017424c84ab12a5079e13d8e1f0056091c0ec8c97047a35c429684930f5a3844780916b236a38b202ec0311ba6091c01581d9192e07dc7438e2904f6387c11e805d19ea400c71386c90cd635c401b81e7121e401c43d8f0110ea45ac0fc87171c5a0ba434391b283ef09ec70f823d1ae200ac037807700e634d47028da1090203ac9218e110f2e12ac7808f9b0ce1076602184b1033a415a02ec0311ba6091c0158d7100ba38b47948c9703b2158492180e71b4234d4976898483b309ec70f8d710a5a124c3d68e111e0207da02ec0311ba6091c015827b1c3e35c48b587cd0f56017429681d9192d14b623682470902381476a8fbf13a23ec46d0405d9ae245ac780887b04f6401c70f403184f6387c6b880311b7e08c402e8c9700ae14b40058009009233d43728e2d22d61f3474b821501ce0a7c06f8d348dcb14b40248cf500ba325c01580ed236a38422b0c27b206e387a296c0311b7e09ec70f82310a5a19ac6b885611c5a3c0c8b5456180561a1c299845880bb0174015452d806236fc015832b192e11a612d81d8865711b413d8e1f0462084401580570902124c7028e110656002c0048049231233d40fb87cd1d2e085414f80df123507de0158d7122d607dc71691951c4d0cae0158c51231e389c195827504fa33d47db864320fa42f4071852d0ac211a2195c27b1c3e08c46b8803704221a443e68e97042a1c3448d832b0c861152018c03108da1e0a31cc0e71a69076623693e4806300ac13d8e1f006208dc0ec4031809e1a2c127820b18a2083482c903119ea41bc716802b04f6387c6b8803103b3325c02ec4b11f4500c6333805700621aec10b887911020cb474b8799042a021c073829f02da05bc69a8da103b20582015c27b1c3e35c46288e1900ba325c24a802b1c0a18e46f2869b0dca36fc027906f1ef238b46e98667046e220a372c27b1c3e00ac70286391bca1a6c70c805d192e12546b8866b047a1b944418dd28dcb09ec70f805d192e08f40158e050c7237946b88e1902fa125476a8247034226a482d8497057248b234dc6950d1e374c71480770c7f091c74346398056381413d8e1f1c32017464b84951ae208fc31c8dbf047240ac3d48dd30d1e0cb471482bb1db918e613d8e1f1c32017464b823f0056381424a8d7118a23de46e981131f5d00ae6b88e1900ba325c13d8e1f092a00ac6f28521847e))) (q (q (ReplayFast.packedGroup 6 0x111c30d8e2e81a737940168dd3007a325c015901b1c0a1a7484f825907d6017c0148df520fe38b428e93eb1b4247447a4900b245d032e015906080bf00ac01e8c97005237d4236805f1c3211c444d8e04805700f4015405f88da032c6df867f00be4f14702405f805a374c03a8de5007a325c0658dbf209e3684199805f213e09d4020846d005237d4237869d1c221c249698e29123608643ed888524f2475c67a8e2709aa19bc1a940cb80ea379423680291bea0274702846f1b1102760148df5007600b46e9822d007a325c03586a31efa3f547bf8da11ae238b40b880f90a46045203ac03d04c2325a01ec0291bea032c3858075007a37940168dd300ae00a46fa870f1c4e027406982570c9619ec6df8e2d045e14747d38c431f2220840bb827d1d2e368467a92d903b1034e714870f1c4e1b240148df50cde00b46e9869900ea00f46f28057005e07a42188c4f18a6027412b8dbf045e034c716851d1f4e310c7c88821105605dc74b88730f1208547f3871903f20a943c087fb2249034e0168dd3007a379404e82571b7e08bc714870f1c4e1b240148df50cde1a6402b81e90862034c38b88730e2620847f18e1081a70c5c12e8b2b0e86145c29c8c4b02da448c1d1409d805a374c03a80291bea1c3c713866f1ae2015c78d822f093501d601e8de51c32362c6df825d0e2638443858e2900ea129404dc4dd1c0901d60168dd30d3208bc0148df50cee00bc0f484310cf219ec7138e2d1fc6133c3648821104a20ac43988870f121b8439581f8807b00b46e98057005237d40178c4f18a608cc0b78dbf028a00f43ed87dd1dae1e64419918d010e38640b6817b02ea35c46d080fd1efa425c7028e2d1e6e19cc30284491f5213242f2851b119500f60168dd30466015c0148df5005e00f4410882b1e4a1e6c8c680871c3205b40ba80fb1b423df47028f370a92027201ec16f1b7e00a46fa802f007a381404d8da11efa01d470c8efd1f4e384471680d30cde389c129831f1ae2209c93c84d119e9034e0148df508921d6426784d11ae2389c14d8cf4813705bc6df802d1ba608cc0148df5209a1a6471487031c4e00d493c8cf4807b05bc6df802d1ba608cc02b80291bea00bc628886d21323d6c6d0829f065a026c41a879b231a00f40438e191ae205b402580fd212e38b43398fa90a2e04d4185831901a603ee0168dd30466015c38581d881a701b46dd8160813700b46e982331eb60cbc1969099053e21b46d0816f1b7e3cdc2a4809b1c4e1c0c48d92471fad026e3028057005237d401781e9189e314c33792f3089214242f284c9013620343cb878b231a156a04dc4c90c0a36840f580291bea10c46278c530a1211042f2880d0f16156c3ac8d7101f6012c1ae809b01a6004469a416f805a374c1198057005237d40178c4f18a619dc0a2893d1ae205bc3cb87951dae3c0474b8f2520d2474c79181f920ce179417582f5035a38440f384a11c0a42647ad8f3704ce0cc428486050992217a0f3c275005237d483491d31e4a3a5c0168dd30cee07a42188c4f18a634d40ec87051c4e00d413c86db19ea42f477e8e050d3a426479b8873054614247a1871a81f7143407d91e883b3374c714891b20c506b60148df501da3f8c67a8e27008a3f7c6cb416f805a374c02b80291bea051449e8d7104660db40178079231a4fcc0438e191b4205b407e8f7d1c0a1c4c708922d1926003c33a8fe10a9220bc79b4145805237d4065c4871b1100f623a93e6805b1c4c0168ef71a6a01a401e8fc11c0900f627280378d7e38a2014c02904f6387a018cd8f1a6900ae12f8c96805300c401e8e05006e36fc0148833110219ac23686930d6900a60658029192e00c42588e1908da00f4702869319d600aa065c0371b7e00a464b8031095e384401e8e0509be34d40d682491ba500de01581f7006211b401e8e050d2600a464b84b11c3200dc6d080611066220443b80cb045646f471340378052325c015804d00ce062c01b8dd3048a023a01bc029192e00c401580fd03160514716866700ce11b401e8e050fb208ac11a80371bc9051629d8ef8807b00a464b91d5093a00c470f4029805212b470f402d9dee48b2014c02b006211b40148dd3007a38143498e411c5a00b42558e19028a36fc11e872110ee06040bb88791bca3684792807306aa46647874145805600c401684ab1c3200a46e9803d1c0a1a4c236868b028a079c83c80731bca145c9f58da0805b38440148dd301d634d40378144805300a43cc8881046e00c4236802b1c8238b4333908a8053015c11b803108da01e401580291b7e19ac016808702da076425584971c3238140bb8da101fa3904716887710f21f6474b806d26163f32014c02902de00aa014c237006211b46f282391b7e08340148cf505263d4483c90c50185083634a803108da00ac3cc88811fd207de7208e2c805300a423680ed231a07da01ec077007907de70884ab1c31079e121906a828b00ac0268c51028a08fc11e8de520be36fa0a2c03d1c0a00c40f38e29057618fc6f281451c3212ac70880eb1a6a03b464e41e7807a381434981ed006211b4015804d18a2079c70c81451bca091c82f8dbf03ee33d41068da102ee01847958eb2841b07b4015804d01fa3b9c1aa82210e4e18e20fbc1e71c321c8463f84e51a69079e01884ab0cd9) (ReplayFast.packedGroup 6 0x465c70f403b805a127c70c802b1c3e00d40148df5004e325c017857d1c5a19a401d93db0a2e3e740138c97006a00ac70f80291bea014c7c48d7101ce41d467a816d030205dc0228de5101e368201dc0350056387c0148f8b1be900e69fd81e0806f015476f856d1b41009e01a80291bea00ac70f866900c2389c0278e11099e00dc35c884f1d4a21ec43c8027007200ec67a8ed71d2e35c46df8293088a450c128902f1c5a2524189851d1b42379470c809f03323ff46e940378056387c34a868f006e374a030c0610e0e38a2030c0291bea475c6df80350056387c347804f1c223a9467a8f8109c1013e01a802d0056387c0148df5096e128c70c8ca91c0900d601a8e2700c2013c64b406180c6374c115802b1c3e314411f823d1bca01846df404f806a389c016804f1c5200ac70f80291ade10ca031c02b00c6387a027c02b1c3e013c6e98063846e08c464b91d71b7d013e115802b1c3e314403180610d7e36fc11e8c96806b00b4014802b1c3e00d46e98237046208d464b8dbf1bca10cc020819d094e12dc4458e051c22137c69a4035805a00a46fa802b1c3e19a40318035006236fc11e8c97086601a40ce888d096e33d41a78e10806b00b4031822b005237d40158e1f0cd231440278e871c521a3c82f804719ea310401a40638056387c6f2854f1b0d013e115802b1c3e3144009800900de01a403b8d35192e381411f8de520ba013c14486ab1b1d013e82e820704160c1c3218645056e088c1398348805b00a46fa802b1c3e19a4628802d192e013c115823f046e08f46f28dd31b7e00c40308e270d6a21ec76b803519ea011c14990bd20bd01863428295236e08240058009061e0c1c11382b70c9a09cc1a48220809f018c0278e0500ea00a46fa802d192e00bc0158e1f10f6220476b8799012a33d40308e110b3603ac7138d35212238a43478099805237d40158e1f0cd200f49ec8fdf20ea36fc0228f871ae1018604a806119e902560158e1f005237d443d8ed7006a3d6471387111c21013e0148df5005a325c0158e1f068a4f2470c887b1dae4f6c28b804e80eb00b464b802b1c3e00a46fa8c4f18a6379404a80751c0a0d1439893c8812b00ac0898e1e80eb01d47088de5005237d40168c97005e00ac70f866901d6256c69a8da1212238a434786bb069e21ec67a8ed7012a3864843918d1ae2374c0f692d8812b00b464b802b1c3e00a46fa856d273227443298dd325b242340bd8d7080eb00a46fa806310f63b5c0308cf5006a1c447134063805237d40158e1f0cd23d5435d805f1c0901860168c97005237d40158e1f163200bc43d8ed723821c441678e2716ae030c36f91011809017e0158e1f0d2a0e12027c69300b221e44408f250f32464483a854902da16d201ec05700aa374c76a8da0806300ac0278e1e805b00f40188e05005a374c124805f1c3200ac70f802919e637d202fc02b1c3e00b46e980311c0a4f446df82490d2601a47ea8d7100be1b2c6f2405f805a374c12493e4807b00ac70f822b007a36fc11d8de500be4f9470c405f805a374c0158e1f007a36fc11d8de5049a35c40188e050d2600a46fa881f10423c940308da1032211aa01ec02d27a2374a018c385005b00b46df802b1c3e00c411a8de5045600a46fa8e351f4638140b98e18806300b46df803123ae389a018c02d1b7e00c470282511c6900c60148df50056387c34a86690d7221ec76b803519ea21e474b909918764c2a016c02b1c3e08c4018887b005900c60158e1f046200a46fa803b1e021a4433481f91dae474c8e0869503d201e421880311c4e166c74584d50e5a142c16d87a50e3500c60158e1f04621a540148df50cd21c1c3888e291c2246bc4c08cf51f0234d2016c0291bea19a4845402b807a325c01580751ae200b40cb8097007a325c03a8d71007e00b40cb888b1a6a12e42548e1109be3812016c0751ae200c46df805f007a325c0168dd3005237d46f2822d0132386404a84a91c0a3e4c0318da0812b00c46df802d1ba6379411680751ae2017c015803d192e151c04a4099806236fc0168dd31bca08b401e8c9700ea35c401f805f005612ec7c1809595fe368203ac02d1ba600c46df805f005600f464b80291bea01d46f2822d207a386425d809d0e161c4c702866d1c5101d60168dd3006236fc02f802b007a325c0148df500ea386494988211e4a025425c84a91c22381426f8f371a6a15242a884dd00ca06447148ff313723fdc0b182bd00160d440ed9256812b017c0188dbf005237d403a8e192526209444388290a3e042403a8e19005a374c0188dbf005237d433b805f03d210c4389870b0e1e38447148e271c5e18d430d8699099e1b245ff86410dc2150c0a687170eb62caa018c02b007a325c33f80412036381404c8e190976026c0ce80950d8e019434f8030813700f464b80991c32413c6d084bb00be00b46e98de506ce0ccc5e640999b12026434f8e29007a325c80d809a813300f464b901b1c0a010402f802d1ba600a46fa80cb097238440698257013235c4716901910423c9479b84df0aa234d40c8888a81a7032c2c0803d192e00ac80d8e0500be00b46e980291bea379406985490af63cdc418885501f225246b840f98a3e165a069c03d192e12e40698d711bca05fc70880291bea147c01c803d192e017c93c91d7118a)) (q (ReplayFast.packedGroup 6 0x766431802283970b7419241c3880244220d6c58f21ee228c45385c1107a22f202fc05f06e60ddc5d5405f93960dbc4ef405780ae017a0cccbc118321cbc6104131808a4a4409841978c1e03e40f0418d8e82378a007c77b001d06261fe87d6830302d413392cb123905f62f6889882f70094097813501724cb20bac3f10395000600086cc82e70004484416f800224320b3c00125b10566000904482af00049c4414b80024c5a0a2c001261904e600090e0802300040084137800247c208ac001238d044e000925081fb000489440fb8002107207cc00102ad039e000814a81bb000439340d3800243aa065c00102b1030600090ce817b0004825409f80023b8204ec00110dd026e0008d688133000409c409580021982012c0010049024620a84110445023e2648924810f14ac2da40778be216d203ac18f1d45018e7078e8f1ced01861e7880680bf2314672405d86f6481a02dc0b72586485202ccf970389015e32f88c51be1013e6508e4b1c7a08bc656403789f61f5a01ac4ff115500be2f885030e8d00763868d5c801f180c14640058bc225c2000c00505a20b2c32c86530c9607b4007865d003a013c98e8057000200bc05e8035006e15ac7988918806f30bc01b842b11a100d600081ed11d623bc464803511e900be002804f0cba192c32c82cb0ca64c7402b83e7063a07b40f58d211a3e00bc116836880af0b4c48b404f800a0b4c48b800505a210240d8800f003a013c05e9425006d013e20481b1124100d6058821319c1005e2f090d121ed00164b08035000a17840f583d50ef6370400b82cf058e013c4718057120a0ff4454818d27621ca44a68109126d015e00280350ef60d8c02ac4fb1c25013e3bd91a107aa17841f88ebd07f200b200bc005006a1dec1ea85e10002015416a8057002e0fec016c04f0849005e0f58dc103da003c00b890b123e07cc4818943005a023a02bc0010ef607b4007801703d6007447180bd19ee02fca15856b016223ac48183fb01ba104c8af808e80ab00040f58005006a1dec6e081ed1baa003c00e805511c602f467b856b07f606344a6805706da244202ac2c9000207ac00280350ef637040f68dd518aa46841ea85e10eae0154496805706da0164498894307fa099c6e8832f1e4d016600781ef002e07c40f5801d07da459c19183f926ad015e1158de704b6097464c90851c410156164800103d6001401a877b1b82178402a836f05f24d9c4994055800a00d43bd85e100a7109c027c81b007b20f44b84005800a25fa010c3eb0d7900160028983000a2584010909300b500ee30788f324ad008602780530b3a459401e8021000a258402d85f5001e228400e803b0182070c09a82cf07424c12029c03d009e183c00b8021003a15a40b38001081e248a027c03d118600f4002896100b6192c00780170cba0074027808f01220b3c12d85a900021cf431791a31046378a027c03d0b0200144b0805b0bea0f54325800f002e008432e801d009e014c4bd859d11421cf464a88b1242e468c1b6818880a7005c010854902c631f409f88fc809f020c02d85f512ca140c7e8403d807a001489b88b4807b0014325865d0e7e258402d803d1046145c2d5804e807b00144b0805b0bea43641ea803d0c96197439f86590ca6253447e897b100e255400082c7263a24fc0668d32809f17d431889770ba63dc201ec64b0cba001439f9171116200f49f885f5026e0c5402d894d11b225744ac81110166336201ed0cd0ca619742d28946807717d4007801d085215347514037a66e234201ac005130500c60668cc6805f30d475e402d885a4452015c5e10ef643ca014cfbf1629009e2d18f72800700a46fa802b1c3e000c2368473090a12347028e11192e009c7718f390895009e0158e1f005237d4001848d192e121470884731c0a009c79c8dbe804f009c6f2800308da00a46fa802b1c3e11cc702805f091a325c03584891c323b8c6e98fc51ae23c5c3e68e97209a0172013c02b1c3e00a46fa8003091a325c24484691c31000e0158e1f006a044c0158029004e00b400184c5097e384464b80eb1a6a01c401780571ba61ac401b402f805600b40148027000612fc2628c97006237946fa8e1f12b636842b6802f006a38440758d35010e03b40b6817b19ea19d46484031805600b40148027000612fc7088df5192e00d470f8031007621ec4408ed70f324f7c7ac8e2719ea0264916403b805600a40188df5006a3da470f4003805237d401a802b1c3e19a40018e050d263b0c0138c970006381402c8035005237d4017803b010e05b40158e1f068a1a4c01684c10cd2313c62993db2382179435d88790e6213247928de5232215242848605101a1e2c2ad813b08be04fc0a08dd3048e30f43148a8b11a62c1201dc02b1c3e000c7028693005237d401a9196800700a46fa8027192e00d4016802b1c3e127c70c80030d1a1a54347869b1ba638a46f282bb00ee060476e8edf22ca46c469a8053022641d2001c0291bea00d40158e1f0cd23cb4016849f1c3200ac70f8035005237d40138c97005e15f4716803b1a6a01c4027805519ea000c0b6818102ee05f46f28da11ae200f418b8ed501fa374c7e68fe7053e0cb406f80e11e1e002c0ed8571026a45cc7af4055804e325c0158e1f1fd63d147608dd2809f00a46fa80350056) (q (ReplayFast.packedGroup 6 0x2b6405a892a89bb17ec869849889ab4da4197445f8f724b9a227c0c3092e33da224d4211c2509fe3f083cf07fa099c13f8780817702ec01242e587a60f3c5214291819a4d4a134c3ff08710876040837f030d046e0d8838903fa0b7435e82e5043a4bbc135811b0049094e7af8d64822f185420b804504a60782073c0e11a65037630083e128221be406340ad882609a41f8811f00720a4406e80e7015a078a01cc147022e00e2223c3d9037d01d627f88c6808b307c03a82cb00890ed602181a6808b011403a82d116ca111c607404594e60ed403a90ed008901d61da88f317ea11241da8a73008a44dc84985ab088a1d0403a80e1094634ca03ac60d082e3e849548074876f10fc26c43b5876a10641db444589aa2efa1dacc1d076a2fd42278444876b0ed45fa80450c2a3a74163877b09ba0fec5a3889717a111163bd83d508be10921dacc1d17ea01141da844489af105c95d43b58ef60f5430a8e9d09ae0ff41da411f87e2047a222c3d50ef6111426b44e19036137e41e800489bb0f543bd84d7884a206c41e877b00090ede1db82cb17e913563978c16897325c43e08308895b17843118ed121fd0ede5fa84b9183a1d5c02284ad07260e341688b9915b22d945df8bdb035610141db44ad85a22e64256911914e512ee3dc9160895b2b642568b64897312e460e435586aa2e6225ccb9909720b441aa44b984ae29ca256c4a111710ede45c83df04ce0eda254d3d511710ab610982ad068e1be4252c7490ee5128e06780d1154112867979160847f08fc4f0449b981e13fc5cc8a73118e2b6224ccb9916ca2b644a58c0e892f125c05a80b31451125e5ad80b114c911ae13d81d10e921f1c746894f0fda204c157c6f9055d09ee1ff8377027a07443e387c51d1a1fb43fe881304f5011660f804513e511a6059841c84e309c436b445f90263a3456c83ff24922b62022c04511e60d22227c3ff15b10d3e1ff834e829717d40a5440f81a647aa022c349081e01146078b9910222d92225d12f247d01160228449981e2e6410cd2e70f7a1e840599272808b01145cc8c0f15b213d43048341059e2c9a022ca7307e2011410c444587fe0ff4550440f881e2fd41a48a73088a303a223c6a50f7a1f942168b98888b02cc168844181861e1438684f519d110ce36c90fa80af015c32f44318c12033ca08442d84ce2472215c0b309fa16442e3441d9d0a4792207c34902022fd21ded07d08ca3a8a1a4cc1d13e6307c1a484fb077a1dec0028871103a109c1c082c9164d0ef63bd83d50bc22e641fe82de876b0fec5bd438586fa4e321a4c34917e90abe74882ae86d30ff4133921d23f90bee002886710e20bec9ce436585b2436a1a4c34918390d8e3a08e1686930d2494e8c1f0692095c30a86fb0df229cc5cc83e10c020344a088c0e86bb499474a43558e8a2d921a4cc1d183e2b641a483538bc21dec9de434986922fd21a7c3fb156d003e1ea800e817f02fc4b14349983a0b2c1688349133e26fc4db894b13cd0d26168834905a60d3c1a98b991172033420282670f8e1e843f682af0df21bec2e58ecf015e205a1a7cadb15422a4c4088acc86930b441a4834f05a60d4c1aa8a371d062bc21aac60311721f0c3dc9161068a285a1a9c60316620d1457243519e5e42521a7ca7517361d145b3434994122a843a28a92868b13ec1a0c0cd080a241a198c41703620fa4497920b05623ecc8f5424da23e0884039900e8203430c85585f5035e18343c2935b1fa2424c125824d020217620cbc2411eba16d2022c5f5214e10a4022840f032e028c776432f8b66386a188c60f08120fa47d689350481095e8108615082e06c416886fb240a0e7c94e82b10622095a195c5e121fe3b44a09432587fe4df4806430b8d5a0c2a18fc611063d0c8e308850f0bee1d9c3b68737063f0ee41df816f22ea1dda18ec41120c90c5e1f480fc862b42ec26b43138dde451a187c5f701361d9a185cedf00fa01c48ee430787a6050c30391a485fb10443a6877885f3487c88142f58dfa0ef215dd2470a1e18548ee82bb0af108363a9894483cb0ff447d415d810631b2065c6130196079204fc5f902ba032c04f820c83df47740f780710156037406f42a58a1e17e4152873b0ede04b492290030a89018e301806285b744048a486eb01360b0e37f8d7e857715fc2cf90908573184c84184091d7e44c40b381e0854b17ec287873b025a167c2a042a38c02218214dc4170ea60d9214acea921fd096643382588523104c06e81dc851320fc30f427b874e0d0213cc5e10ef61882000c5f70001098604f8fbc84bb0f9c204813884b313ec30f4257882e185495493c684a73afc89881672041093631485f5202242ac0d78785049614aa124c4ef0c65091638687848487118c779864300121152113c4632196089a0a5c3f11d1202e421480bb029509062f98630847303443f842278dfe253a10cc4171f42494c01d42178bea3f440d7860d2292440475f91630d021bac38286cf0226253a10ac3d306fa3fb481d420d889e45b2105c2dd07164472104c7b90d49081e30785f50c65009e281802683ef0f548c141f1882205120f7c61321bd07b61f18f3483d703441fe84fb0c02233c3eb89710752441c43241e98c02204c40d8895107a13ac2de861e83cf396466282331ca1076e2fc809f0a89) (ReplayFast.packedGroup 6 0x1c41cd8b9f06522c1c9b2842882730b1c27d80912876434c2fb907322c61734379910107e61d6c30b82750272038413480d105e234c46978d2926361b24282871302ae11b469686630a9e45fa134cb75154a2e4c51d83cf04d10bc60688518820f1c3408341399d8a47ac447902102ae0274344867b0c6e0b3ca10924f00e20e6c2148b9f06524d9458c40918172184489e8ec50af22eac5c3809101a2131c09c86f9018e1ddc07083f9059e0e6c691934f05e224aa263c3db07b2297209cc60117d6504452d40918172184489e8ec50af213ec0d781390ae2038456280910a1e17e42ec84c723be171c8a68f4d067d171e02f839d1a45024605c8ec50c2244f42bc8139158a15ac3e3878d0c0603842b88b870e820a842e387771afe0b3c0488d431796084c58645c78df24a1c5f5413987e2184420b813901723b14a14839d00be184489e85790e820a846f145798ef62f8460a8bc517420fec1b783cf0af2107c5708813018e225437c86012895166e16c810b25d1165e24a8489196116462f1865a8af30ffc2bc457d899203548ef4579a4aa22e20dfd3090c6d02e605c81bf0ad203842b88d368aeb17dc2f44571819e034454e45698c2244f2173d43b05ea0b0c05e422385ce47aa05cc2c7017206fc2b480e109f61d3c3a98e130a9a34dc167870d044638ac1538dd48ad30154386931a8a9b28ec05f8aa4837f0b1c0df80b90a87184c81084170a9a4ab48508f3f2612495c79e927b0156150c8f5455187f60ff45bf44498c02132427984e8837f154422480b90ad2178c1ec897110ce1ee417881be8ad302e42248a5a8aa32eac224c4fb017211242a885e3017e25c443387b925ce2b422a8c551079e180491a8a0c8aa328049de85df1481153e43e86e2841b1844106453d8b42386a295c3cf2469146e28d8ae08a5317842f18a5c88c3178c2ee8a568853459408342f197d602cc52d414982920b9e2b78fa084db0e7402f8de683eb07d41368473284d09b66fe848d191107d66f48def0902321a0e1c36f03e905261ce805f1bb904ae3019350823b42448ee40b9a11202e2083c05f073a376a05dc6d30156132a05cc61107e2070c2fc812b023a16848a68123067e041c22681cd017205247c690df1e9e118405d417b9d8a153c02fc56900bd04760e185f905e205d405c83f1023a4314095842902f606bc308850f0bb2132c12586550c8a09b490d82e70e7e0f2c20a80e10a52160429e845508c215dc2ba82291baa153c69b8e2b054e15a45c34529873a185c29485691bba167c9a2852a8a5313ec31288651d1a15e2178c3f10c22070c20b813880bf017c5e541c3838650a41638551181a0bc4294897085e3303476282f08aa3070ca1482c7181a082c2a882cf05e24ef49a745518386082ca1482c7181a014c178cac527aa15aa0e1cc0d03864d342a882f103864d342b8857c85e3070c9a68c0d05e215469de935485e30b1c178897110e220742a884268a534ef4294457d83863034029934c8387070c16385910af914a6438881d154a0ff46e8852908491646606897110e220749de8aa51ba22b822becc0d12e221947468ac511722e1a2bccac50ad722e41848b768ad3017c2b545518ac237442a8454f9d8a0e746f341c3838615a42a78571a8520b3c0ec456b93ae0df45d241ad982a2ed44f481ad181515a62a782f1038650a4163855107fa15842f083d50c021eca2b0cbe106ee27ea2a8cb7f06ee270a2a7c1c30a6313ec9c742f1882e18441f8921b0ea60bc408d815f06d714c41b541c3a852070c4ef8bab17f606b45f842a197562fec3978bf0838750a40e1836d0536277c5e583790a9d070e27d862510ca1fe444a87e9058e18445f58b870c02034494386f92436491c5e587490542070c2a7c2cf1619153620b86ed0de205ba2a1c1570dfa1b5a083c543229902ee1f88121020e02ea2a3c5cd2091150e873833e88b3190c350845909810dae16e836a847f08fc0f34541a75e18920d6c10f035903de312915101ed14ee7c285d88a27006c28990b28a73002c09a88ba8a6f0f3c62b414982a6052205dc1cd017202ea296c5dd0bbe302a295c5051bb514a61e78ab08a4317742ef8aca8a3b1cbc565433d84260cf228dcad50e5e2aba0a4c1490049143679e83ca8a1742e47c644fd85a205f2272c3d90871126630187911171045e08b80450bf606bc0be83e91d9e44c4165942f287a448c8a480a50dde13942038f19085e3ed438886350931139602285fb02fa44c48a48ecf287a02940d783e9094703fc4664499893230721a7c0d323c1065e00a8009026905f6022817d21d2065c24b80c311e60d3c24d43558be61c343888eef0ed90d3e022817d0be6031c3868fd0832f05f40228197226e0b9687e8216832f01140be83f50c1a44043759149035e065c38387110ee2502c07d91630a5214dc36788ba832f01148a4873b008a05f43068196855f0df408586e684f70ff409e827b03a21f1c74687490fda204c157877082fb30741a782e509f60d546078b6514e62b64067817c893703842518cc686ab4a74172834f06aa29ca11cc601099208e2172cbf5069e011486985cb227a011424d943b253a031c37c86ff0dfa02f41728c0f14e62e6430084dd81a250421a7c0450bf6440486986ef0dd62fd408b84dd16ca4784069834f181e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc30886fb0df23b143a2864104ae08e455d464189fe294c11cc4010471171e5b680d10c822a5c12b80dd1459149e26d85c70a4d18e627f86010c71171e36c85c68c83180ca204625816a02cc51645878bf605ca00ec587003a2e4a30dc5e118290ae630982b88b93176c0b9851085730ae412e8c0c8b8f1ca48a3401d80b6161c00e823f04ae2d7c3a28a68803b038406884fb0c22007437d44ad8bbe12b22c7c9bb0b1e2d8a2cdcba121fe2cd22c9c0b526e9131e30184c68b0f13fc02d86110df61c34709457f90ca2254966851286770f441ea8b6082e305c419d411b87d6046a183c403060d15ee3ab85c88077105c01d453f8bc625ca289c4f30a7d139e1ec859a86330c6497b43518b064e7a0ecc41903b107b620381ec863b161c47b42e7847e13f2032c0651c750b861ff91a485bf162c7f740c587f60312152c23b0f510a4611d909a844b181c11240fb87ea03ea13dc3fd07fe2a920fbc2f503ed08262c793a883ef0fbc03180bd0b9a1da437780c102ae0b820eac77b182904b61ea83d314d5016e27d805a814f178c1e98434812343fc4d9406387de02f43b5405b80c6016c053877b17423b14053805b0122270c5528b9316fe0ffc2ef813d1c62163c5cb85f706460b6c86986d9147645ec59a40a7970e016e0318091014e016c3bd89fb15c23b14308877b17c2158406a827a81730df41e7841e80b7016c28785f706460bd4377831f012a193c07e405b80b602e476286110a5a09a42c78bd901aa0ddc13d40b98c2227a417a900d0afa1f0c3a7874b02ae1ee40608323220215ac4f7898d2272272a02dc9a315a2177c30080b926aa17dc16d832321a6283436c805b152d02e67628abb06ee187c05c8ad505b63c2c5069449155d02e61fe886710e21ee440e9325141a42248fe8a96814f029c9ae809113be2b145f584051d8a02e45e5813d1c62164c9a68be30bf2180c7628bcb1c1e1f143fe87c3107218442be8749122a2eac096924522da02bc0bdc43d10b902e60538ec501222b143018beb13be2fec5e58a5b1c1e08243e140a797d6184405c84050122277c2ef817b035e17ec8a491010d02075417a809505b6144c38f84cb014e14e20eacec5054a4d34718813d179505ee762860302f64d345e58a5b1e16383c1a88baa82f7177c76284050c0638c430f813d10ca3a342e340b981222b12031c2e705be180c1ff806302f602e4311886510e23a3440e81d50276270c8fc83ff12ce2e840fb836d16fe0c745ba417b80c64d84173829105bd018e2738b9309ce0b7c1738ec502f6186c37c857b00c62f522bdd4331369139e31282e705be180c2ef86230c82219474691f90c222dfc90d87530df20ffc30185df0c46219474681d5027622540d584c909ce116c2bd857f0b02141c40583ab1ec519064e1862585ce0b7c2ef829085bf0244568809105be2a92015c3fd00550b7e2ef82e7012208fc1fe8a9707a20b7a30dc2f5263635fc3a5815701821892173cb8717d602442ef86010c462194746900d158905ee173817a8b8f403455944ad895a43fc36f85c321610a9e1538dc88313177c2ee89e48293163c53741078bbe171a048c149020e06243bd8ba102920ff40c4877b020e031c60a86f90c0213240488b6d04ce4b343f841898c362e4c30d81070292180460a85e107aa062231fd1ff10e100ae36f802a8c7b0ddc5a546398c3e45442f4462f87fa1b72312c56b02f5041e76291eb018e1d3c3a58095018215ac083461b8bbe1804a098865112a408406480c70df214fa0a4cbeb029202445c38bfb10222d522f4c0b524e5171e05b88e48af3296c3a28b548293105c17a8ec523d605bc3a786ef061e4d340a4856b87de1ce43b4442187a2108214ac3d5052904a61f681290389083e59780b51701012e107804b008e22ea09ac135014a22ea160c61124361d4c1604565880e510a286d3190a1914be37e852e8a9f35141198d3e8a8703440678aa48a7f180486b452f881605ba291c58f181514662038f18898f383c5bf44298eda1da42fb916286cf07d458c42c185820d9a1d4c5e311c90e9e308921a847f0b440484235808600fc29f422d80ce01ac86f40cb8036003495680ca83cf14bc0f3823525e1079e6db822d1b9904560f3823f195a08dc72540aba142102430981b103c204540558564868f50c470b85231bd90bc6a0d91da851317842ef89ea84d3180c19b4139a646036c09a40b98bc2177c5ca409181220b9c05c8611227a3b145c384fb04d2184489e81390a86024209cc0b90c2244f45c38ec509f604e4134cac50ad61f1c3e28e8d0f961fb43c687fd10ca06ac06886011d8a18445f58bfb1796177c26484490eae172430f91df08b6141c2c087490aee04ec1678b0d04260d1a09cc0b90c2244f45c3809101a213ec06394290df204e43008beb0bbe0a249434139a18a4d3205cc09101720b9c09c409585ea055c04a86ff263504e63bd8c150c2244f476284ff17422f8430080d1099204e457090c723be1f1c3e28e8d0e921fb43fe8813074e0b3c596837521b504e626480d107fa3b1406394290df2158494387f1108e0ea440e841e81230b1c09c84fb012250ec86985f720e6458c2e686f322020fcc7628269158a15ac3e187b917d62eac28a8a5a84d33b148f5888f2042055c04e86890cf618dc1679421249e) (ReplayFast.packedGroup 6 0x740fe8171041229a4607937310ce21c43dc881d0cbe39ec9928109065a072c1c48677a44e2c7a32fc5c917d5186617a80c723d61bfc2b5c74d01a603042b545c987de48bc497838723d61b543a880d3017a15ac34292968413041c00e8a690bc608222e3c2251482043c5314225821604345d8417183fa041c112891314d2041c00e81710c324dca112c107044a29a21f5c6ff02b105c65f38171159908962f18107003a303c337886510ce3a343dc92850b8d07f60838a69020e30542e482250a2200740838c0f0cde219c3dc91e51d0203e616e80f907d607f2112c511003a041c1128c0f0cde18664328e8d17d64e4c56842258a22041c00e8c0f0cde219c2e48a69065a08922e4c511003a041c104c209181d15fe6058b5f23f629a227ec10717d5127e95f85c8863b0c7460542ab85962e4a0e5cbd50396302a11cd14b16c108961f18c1521ba2f52104c6190cdd06ee1048c0682f305047574107803a0aac24f810709e6045c2c585ff22021b6499590890bbe089430f8a9710ce132441c80b509b5041e24f82ab003a0bd420c8107018e47ac94e86ff02fa17fc2c5817903760fbc05e87690dde030406984fc8377177c0dd84f30c3d06ee43388710f72207411c8677145a15fc52341798b16031c37f82f50de650ec1b5830f0d21041e300865f02f206ec78584f30bbe08945068a97020e2b520ddc6010bbe13cc2c58225141a194455741798b160bd430b90d3287617dc39485b3037602f437a86ff02b205e20ddc58b037515fe1be8698893f127c155801d0d2613cc06386f90ef6177c60f85ff0b1615fa349c01d093e0aac3bd84f30d251a661e894388d27177c60f822515c1146605d9020830b042c0c242ab8a320aac00e80c70df2177c9a1860109e615fe2bf861e8cb71d5427ec0c70dfa4a748f5841703621c74392943b0cb60f2a155c2ab09fa095c06386ff0dfa1be494e91eb082e06c400e869307c60d74168865b84e6492c32d46938b16177c2ff84ff0c3e219c3dc8865112a512c33b42ab89fa162c12b91eb018e1bfc37e86150e9a034c155800101820c4c2b586918e5206ea155c0c723d61d3437f929d0362007415583e30cb23a52155c4fd0b16177c2ff84ff0c3e219c41c87b910ca225412b80c70df24a7416882ab289628b491f8a3c89fb095c30a801d0c2e13f402280c3000213fc24b93690b665084682468b8b16194228cc01d0d1605f42c585ff0bbe13ec30f88651d1a4a1456242e389fe09a209ad1010dde0bd484483e7035e102c0ac86ff05c60c5c060851904e6002c09a468b8596007424d858b0bfe1a2c00e849b0b1617fc2ef84ff0c3e2194346ce8d25091a2e2ef84ff154a187c169886b15161e8493b449b822e13f406184970596126a29cc1590dfe0b8c07e80c11e3238fc29c82728d07017c1ce8d9a8cff050409f8ab2866f13cc19b467987d244f42e586688cef2dd481d8a3a8ceb084c6d546739e5e4dba338c07f089d06ee27f85ff0bbe187c0dd8a6f05be291a0ddc86710921ee4432903b03762eea337c5ff275519b65528abb0cd30bd41a786ef0ed9199e1648b2c8cc337445e2465f883205f232ec3eb245d196e92991dc8cb3185420b92588cab007430b8045022e125c00080c326d216cc6854653a4ae192e135802124a50cbe30a800105ce162c00e832e893f185c143858b09fe007424f4287803a045c1434641874a478a2dbd1490e7244040d783e30d7a1b44292c70702b1135630b84d48143185420b93091f4240840d883e9125e484c15880a0865f185c197433d88020cf21b5d43b05ea47ac06386a70179080e279849883fb227c3dc927e81f307f41f5922f04d6104416e81b12012081410180d301f2491c1b591dc875703e47d041bb8352142445681bb021a0eaa28bc6a706b91336137840c886b162c21a411b835e3ab4552811b15e912ae1678a1c84373c2c19741ff85ba0e240ff80f90435127e70d8e130b6e16cc24f84ab096e12d423685171c0e37dc64c8e210d2602047c593da867b0de419e444f828217221d5c5250756133216fc10f05bd072e39d81ca850f0b9c227417982ca473c6cf417187a6178c30183ff02f2188421a8171050d186643387b90b7117260408379030d171e502903b155516e6534903b1769163e2fb9179064514fe2fb926d22f514be1648b0c85571a9415545278d061a1c8a344c787a24efa225c133199d00762b4801c881b103479a43a9859600720bfc43f21e105e61e9817f0a7e460c3db8179267105fe73d83d30a7e05fc8c1402380460dfc7b042b9951607cc54b42aba076485459f4239a076485459e4149881618440f0908303620fa437d877505621d3c1e581f70205016e20082aa803b00745c9814900b605cc2fd861108161dd43a7874b0df61bf429780c1062608fc061809d0e1a015a0a4c05b1d8a007411f89c304722a9412b81488473131c5d0844b166905265d08a3b282e2cd200ec01d00b605242de85db0b72177c2f086190c221bec0b985c90df20ae49718ad28293016c11f86110df61be40a48b5f04ce443c3a28a6904ae2b420a4c05b04720ea40b985fb0c2200043a2898d029218e21d4c1730bf61844000823f0b1e2d8c4dd8a2d09fe02cc08683a90376170c2e087bd0f7620ec42585268473016c30886fb0df208fc2e3894b04ce)) (q (ReplayFast.packedGroup 6 0x9fa13bc7f50f7206f40dc8301060a16fc13e8277050113f68858f52894b10641e38bc089370df475a80b880970fd42fd91050095113e0cf856f034d0f0617a91e1227a172c04c43a589920d120b7c1f31605025617a809481a707dc1614095874a02540b781570e660f0204dc2f5061e026c37780d301810b0e0d89021082e47ac063924b0a2d07de16181f680c70bd40318f6d0ea215aa186c2dd06190f1e9818b28876f31ac80642f985f2136a012c119024a00921d2c5a10a1e163a069c0d31d9102ae907860b059617cc055438989922494420923e870b0344067899486ab261c0a18988810f23cc04343458c0a44fa16fc5e5099213c41db414587de0512112c2df05a20892141c609050502ae055824085bf089416382df13d10cbe4b5881307fa09e216fc9df13ee0b7c112431381c2501a16fc9c321d20b3c197831305bd0cbe4e189fb07aa0ffc4d6860d099213d430490c725c63a3437c88130eee107c208831786ea275a189c08713450b7e10c898c85071be4971427986ea107a139c0d31ed508964fb88f304490976141837b0fc250d212cc0c10ed908964fb89e91386089440889ba8497132406884f50c0a1fc2043c0c723d6105c0d8860d0bea081ca00850325523e8481081c70ade02ec043422593f60d548994209816e4ae490a41fd9cc639c42458cbe83ab4e049bf8cae839726c410989a682034d6c3068785035e17d4855810127fe092c2b14135803e041c00e8617026a4cac0b88165181e162c0d681cb1282367a0e5c107003e04d40b8932b003a04bc60781ad02ca1a0a0b8d1010dde42242fd82f507ea06bc20880630cd214e209ac1d5025f007c083801d04ae126c0978135035a162c0b885bb0bba2b4417a81cb080609546058749062e1bfc3b941cb85ea2f3c06783170d2e1bfc25241718c022b442c5928509f6511a09ac5b7026904be083801f04ae007424d858b0c0213ec0e58e8d10ca186c30f401f82e2041c00e8a69003e04bc0c2c4170c2a4a749e68fa0825f075400e817d0b16041c30b8165035a367c4a08184803f00740b8810714d205f42c5861703aa0bd400f80c723d64a7481086190dfe1d3495690a1018204bc18785b303f9007e0b8801d020e29a430b81d505ea05f42c585e315a204fc10485b907de3c2c4a0806305ba007c6cf42098b1617fc3dc8258830b178c607858b17aa05040c28bb483fb08946b5401f9eda007c1ac80d31e0a4ca20eac011020e05e60ea8bea82e300740838179253a07f48f5830b02e224bc37f861500020bd41f486170b66148c11c85c901a608241898a4114c61ca427d82de8473196c8f54209925e1bfc30a800123d60bd43ad85c90e9a034c09982250182149c1898d911b2a363433d86891b260b446ba8473018641a466b882504fa221c31d41fd94ca0b9c5c7874516b505e60b88107003a185c24d92130596162c169836d03fa05e44a0838702ca06b46cf41fd8c02281450a8345146905e62c585e303fa04fc0bc8b7103ff13ec13441fd8c022aac0ddc4fb0ca1016e3ff805a82e306ec1f18171018e47ac35387490df206c430b801d0692162c2ff85110816041c534835d253a1bf41e384fb0c3e219443387b903fa2f540a087350192477492982d104e507f61f1838701a60b4499493f9047106ee30b801d0692162c2ff810714d213ec3288bb482e3185c00e83490816041c0b883e3085e29a41c382d102ca06b40618b5f0162336a0c2c37302f105c600e810702e2303a0bcc185207505c65688a690a222ed4a2282aa802305c40088107003a185c607858b043504a600881710252041c00e86171e1605e499585230b66059408b81ad1b5105e60b880111e1604a4083937b037647ac3a481fd03fe17fc2c5866f02822194434884d00fe3abc0bc915b089e2d641668b1a83ff06ec30a82e70ca907f6083801d002206ec0948bd1149617fc2c5915b065e2d0a0ddc17100223c2c9bd8129020e007430b816503fa06ec2c581ad0b6636a20ddc1bb159907f69bd8bd114962f3c55a866f021a4fdc43383a5194900460838c150c2e00741a48107025200445ea85e10cde21c440e928917d500460b8840b003a04a40fe81b10c2a07fc8108fa12612494c61f801122d24f1c7cc892883ff041c60a810714d2041c09481710c2e00741a481ff0a2219bc433889f1d421ca48d386d90f724c4408491e5015e08249128e808413162c288866f10d201fc2278b1e83ff14443378867113e1ee42c585ff17ae292c8ad91e52622469c7508b43015e042436c8729058a48945bc8b01010213ec068941e82e305c400e82090252041c08b932b02ca07fa0b8c10704f200741048117020e07f430a825d02e10c76338886882f3292c0bc8a6283ff368c0d6c141027e2ad20b8cc15063a2ed2094c389070a186427e817107120e148628c0d003a04a40be866f10e220741f6922f020e06b413781ff0ced13f609484fc870b05c41c4932b07090eae2f08762870b04a40838279803a05f45f5858b0bfe30545da838504f106b660a8dd1172504a61c4861502e206bc810932b07ce09740d682dd070e07b405483ab145604a20d6c1070359018e17a806307d7190c1f5438983fa05c4143c2f5220245243408524826b17ec1fa8669026907f608382870c3619bc4328e8d03974a145684171820e) (ReplayFast.packedGroup 6 0xb41ff812d13e1086e00e89e713ea0a8c4db41898aca1a1400e81350c0206249b4862110ce227c4328e8d0c2e086c3568e9913e51a1600e81350c0206249b486170b66266c342899d0a12132462f8c611de91ade16586b593be1dec4fd46b387a22db2358c5bb0d2d1ab64e989b121fe2762355c99b134a43fc4c946a387fe100c4e7428587ba0a149ca4535a06614d4193469f994a219a0ead38103aa4dfc4b493f48d3b11ec735461b98120c9a2b2c2e9253a041a027c1152086013a1c3c3dd0bc606f21aac2e90596041a0e5d15916c5041e0158677003e186c2b2840b07c6152416980e1020e0b44217838702ca43940688d151a420d543a281ca820f041c92289a3015e07fe202892a820f15249b4810700c6268c34e85e103fd1a764f884fb0bba09a2083c54926d2185c2d981651346041c34f45658c360f8c2b2802b0cee007c30d869d0a92059409f80e1019a345234fc0e1019a346234ec4070a92059420582d321ca473c55d88ed1515101e1c38407251d186e0158677003e04d430d83fd0d3a1dec330c549134627ec0318f0b13d214b44eb93690cc11a7600f8677005604d430d89a3001e1a7478589fa8d3b152426a461b826a277a2a7d37d272504b62ff85dd0b061ecc016861a820f050c4eb402b80560b44015912d0cee007c1a4812d026a041c4a589b6876f01e42a74349803a44b4015432f952e1d145064107820e267a096c13513cd00ae0be801d0cee00ac34f812d0ef61a8c34e81f70caa082c1e98be1076e2db430880d509e615f43a4832f06911a76351877b003a0b9c89a894b16d904b60158677025a0cee2ef8202825b00ac34f8677067607dc33b8603025a0a3219dc2e70c061a7419d828c8d3f00ac33b869f0d4608fc4a58b548d4707dc0bc469f803a1a7c2ba935d00562fac10186768d3f19dc0158b8d04062faa015c01f0cee1a7c351823f15a200ac54b46a383ee2b8234fc01f15891a7689a801c8d372b143bd8ae08d2717842f18a0e8d23178c2ee8a068d0b00444cf46818bc2177456b4677883a2dd232fc5cb0df515e61ea85e10b063d8a20ec5790cee197c00f8aa505a22cd43408a3b0162033c27d841c8d030e4c88c46778cbe1d6c2cd801f154a2e1c338c5e12779197e2bc865f24b62e82337c0cf0c91197e32f8ba103ee2e642c18f0b172d197e00f865f154a2e847858b11170e2e645c983ff00c62dfc330c14309e638c232fc1f71741192e2c592850c331f042e4459b970e1dec5d04579826a270a06ec27b084900b62f08956803f00b406e801f16ea15e45c345898f720dae51d91611669007e06e836b1386095c00f431d863a17221b5c0dd005a2e1a06ec58901ba166c06e802d06d5162616885888b37291c3a28b3c8b1303740168baa86d7095c5d5435da1424eda06ec35d05a203720f6c86706a1037601681ed06ba185420b92bb06d6296c5fd80d101ba2faa1aec1ed06ba15e620b912086bb00b40f68615082e4aec2bc41ed83da0d721d4c4fb01a213aa0f6c615082e495c7d081b10cb207b41d4925286bb00b430a841703623e8432c92570b12105c0d88b55018e47ac3a286ff14b60fb400e835c8b1308fc325454184ce180406884fb1ea61fc43f785bd107a172226bc081023510d6821941c87572fd42c48be28473160c537411b89f603449d785c881f319448ab40d38b062eea062c3fd0c3100b60168b75005a03143bd8ba106d6034a062c02d018a0dac59a9159147644d411c40c5805a073c5d0800510ce21c444f881d0a820b9c30a80c5147603e426b89c281f310d4913811b16fd031644f80e50e520eac36c87b90bc203e473d938316fe042405780c5244a2bd22a0c59b172500b601685412656031c52386f90c0203441e98653a8222ed22a0c02d0a8215863bd8bc48a8300b42a08871103a19822a0c02d000a2f12016c54106d600b22a0c02d01a70fbc17a80d2806f42847a0402d805a4b7420c80370caa031c1e986f90c02034414dd41102f100de1fe829b05ce196c2ff83fd14f6178c1e9803685370ff47248425102a206c3dc883d000a2db48b08a7a805b00b414d877b026a27ea14dc29b05ce08fc1fe865b218a4da44fd84fb01a215040408349859e2cb214dc3fd06921dec0638b6d13f61be413384fb0c0203443f88f5306d216f43f7836d0ac220f414d90c5268e187a1a4c3fd0c2e00741a486530cb713ec455465387fa43145b68c1b07a213ec30085dd0fad194627f89e8805b0ff40d8802d0caa194432946558ef629ea329ce490c2e109440d883d003a0d2427d800523de27ea016c1b1005a194611f84170c2a194c7d0402d805a1dec3a28b6c805b0f4c2f183fd005918ee41e83508c370f444de46198bc627522e4c4fb112110d62ff83fb07aa1dec2f0837708690ac60d88417018e47ac81082b11f4116fe2f782148b7308dc69c433982860ce493145398ad614e22dbc00d001205aa2cbc3f707950ac615890768b1f1c1c063456b8ad6165c0fe456b8906123c2488cb48ac732fc9b6847d196d14e66598cbc8a4f013422a4281952a0a04556452585b2126a11cc06307de031c0fb86ff04710eee1dd86f68a47326c0ac433185ea47ac06386a7061d026e17a83eb01350c06198902084ef0fec1e8841f102a06a408582d904ed0a060f98a8884ff1ee49ca81b90b7e))) (q (q (ReplayFast.packedGroup 6 0x2d42092c3d11ec503de5f3858317c900f68ac8a0c804b00f47858091007a44d401240a78e224402012c2cb0049015611c8a72805b07d45b2402580aa0244016803d07de0094053937b043d015602a929d01224de434880f702550156048803d226a0152053ca2d017e2d5202ac05503ee00f202ac091005a00f41f78025253a0154301812522b60b2c0be80a714a6286c1ba8a5a824b0154048802d007a0fbc01282cb02fa04944328e8d1d322d2a092d1f706a2289a012c2dd0716009202ad29d034e0b2c0be85ff036900f60ad90c50122056c09381250b0201540b5812d03420e4c4528729007a456453d403d8bc21d8401e88a68343180c5fd832b17d505ae02a816b16aa06840de420b8bc2178c51741bd8a22082a0b5d29d0d2627f454c816b033f219c4b8415b80aa00b494e8091037a056c137827105962fcc0cf4271812204845628ae1278e2b4405781a484df024401681bd02b64a7454b8b6d1696178425c41bd859606f210fc11922b2100c529421ba2b208e2105c4b9169507d62c18b62834302440d0802c837b04b4538812500aa067c9a4820b012106d68ad8a0c834f4a7454b416b8f72013c8f2412580aa0b2c5fd812d0c06178431088651d1a0244016816b02b60154092415b82420fb416e838b02b506861c983e3034105ae096860300aa0b2c0b541a185ba0096012815a82d72d548ad8a5a825b015494e812b85962b1202ac055218a04ac60693bc8257106494e812a80ab392491b8054822b204c74690c680ab015420c929d01221a4c08a80f7883203dc0b541158b0202449bc812715c204b45068a9706da1fac39488a481ef082c9a7405592da00b427d8079253a03dc027c593193e2a42016c1150122013c1c9838b005a01542ba81a11796100c89a846102310686048802d00aa15d489a937b277a0456048802d00aa15d489a804f07260db494e869102d50156048804f07160e4c1b6929d00aa160408a81211d4e06842ed813b0256069c5e584fb1641069e30182e107aa1aca095cad115c22b1444b8a96822b01542c08091009e0e2c1c9836d022a180c0958127034204ec0d38529036a12e48ac8a48836b12e45a041a79c920b82095c1150122013c1c5839314e2067c53893bc822b0244027839306da4a740964055805a024429e80550122013c1c5839306da045202ac02d0122013c1c9836d253a04ac02a9115015e14c45638a8f157e069627f84ac825714f404840558122013c1c9929d06da180402a402d8122013c1c5839306da4a740be802d226a04ac0968f0b0b0608e49a4830717b104b650685e302d504ae0489135072605f41c5836d1e16029e2ff8055014e118431088651d1a3a645e540a78bfe0ffc0958427014e206c31d8a4c80ab1a443108871103a109c096402d8122013c1c9838b06da4a7402a802d218a14440b593bd033f12e45e5416b941a2b147f88a96825b280c547412b9d323a34374411989f6033c09541158232180c31088651d1a0454092c309179504563018786805b0114016858326f24d241a98c1a805b17fc08a802d023325b45f9402d8bfe0454310886510e23a3440e8e99005a2f2a08ac6810c4221c440e802d158901ce02490e680ab237c54593bd1619013e02a8073009d009616e821f022a0092039c3ef0122069c09281191d3e069494e870100c607dc9d180731c360f0403e84590b19013e165804e80e705ac15980730869013e0cf809100aa069c090812502323a7c0d2929d0ad201140b58073009e04b20cfc09100aa069c0908e9f034a105494e82dd043e082c0128045036a09bc18c8701025a113ca0e412d84362a2c5918579161904560da84cc805b00b421340558b024a74048811500aa063c206812d033e16b40de93d306ce1f7c80a91e0833f024494e840d033e16dc89683cd2086478476c8326833f44549c590bd02d504b694e84150122045402a818f081a1804896813b0e02160416e830d04e204b42d681bd21f207d4530862110ca3a340cf8f6725f20d7c4a285d30b96175c2a2831b056d04b6300813b0b0229c43108533025909c638087df0e1e44f41a785d504e114ce97c844f86be3c721b3c2b306cd1036308844f12890f36538813b0c020acc310812d90ca3a3409642b39ece4be4039816b1e76003482341bd8a6614d20cfca851cf22c1a096cb0d1cf22a2a08ac58101220fbc7858601227a47841e085cb0d5e1a8408a8b130c423a9c09640558b020244896819f037a0acc38980548567024409081270c2e0acc2b485b0856729c408485810c02188443387b905663d9c10d931114350ace2d38701252a49849d141bd812204840938a7102124a7416e821f1e96180401282b30c4206d42068867079a1ee40de8a5b1ec62832016d34f06ea00b45f0421b943a4564575419383263e82096c12d10cd062630a8944825b1ee457491611435024604882e9058e041a048c2e9020e024409a86b705d2041c09a85650eb6018c096818905961a8c3304189803a27ca096c1351345024609a812d1e161a1409a812d1e160a2430085650c42062443384070f72227c355821b005a02444ed421b9e16431410d4685803a18049cb89e9065627ea10dc9eb137a48544c741898c02188443288671d1a227c35586ad1d32086a096c01d026a15949b4868506aa062403189df0436) (ReplayFast.packedGroup 6 0x945238017006e0fa49068025216a030c50d8f1103e633e201ec037002e483401e401780962d8c00b85dd009600dc052c2cb16be080c59a405387b2037200bc017152e012e01b801700960b2c189404b8196005c012804b00a603fc0528ae10ad20c4a07fcbc5155e180c1958bb4814b43dc26f88a680a7012c01b8017004a0114029812b0b061774557914f0249014e2c185dd15c2453c09b404b8bba00dc00b83e9029e06bc8988ebf05a60b2ca1e9149214642f411080a501fe0f2c1fc8119004a012c55782b915162a940298aba829f030c7888cf6807b005c01e413785962e82092c2cb0ced03762ee811101b90396500820314810376301869f0c41014e1098e36806f03745aa80530c0603942ef84ff0c46219c41c8865065602d401b80dd026e17e400b8bfb07ea0492029c0dd00a5023e067808e824b04940be817b229904967468ac50c060cac5fd85df024904de06e8017026e2b145f59349171a080c2b48b86826f03740728137016a13fc2568bfa826f039406e8b8d006e18043108867107202d488086d921c504965628e9904062f2c3348b8681cb03745f540bb87ae07cc05d40dd81ba177c9de80e481bb03745af40e580aa037606e84c7026d037609b8017024a04dc2ef80e507a200dc00b85fb07ea02d427f80dd102a206c41c883d0c46170c26d86d90ed903762b480dc826f039401b8017026e2b441ff814f067e1ca44008c1482ab1cbc60a4137806e04dc0a78123117602bc473414f826e14b49de4137802e2b42072c137098e0392092c89715c1039600b8137024a00dc07281231f7a02bc0d28ae0826f303c092801715a20ffc32d8c14824b00dc87e80e5824a177c9de80e4824b0394607812d0a5a0492096c5831815039600b8ad9004a005c01b93790a4217fc310886710e2227c40e80e515c2005c01285fb07ea2abc29b862f0cd9039687f80e50a3a2aaa095d41506a1040e2f08ae081770dc41814037806e068405d40cb802e2b5205dca5b006f00dc05f915900a900de01280370c0602ec2958a1e8177045445940a98bc6177c5024055802e2a5a029c0171589011e0238b4f22722cda023d215070e2f940888ba6806f283400bc4fb006e005c90694210186011a01bc4170c2a005c94e88d7253a00dc20b8615002e06c401280532042053c0aa850f0aee032c85082bb00e207bc98c80df258a02a42fb859680a702ec01283f7253a408495692a7082e06c402a91ea808f3c446834037802e40840238037228202ec02391eb004a014a023c0bb002e168410d85ff0c2a105c96d85ad2042064c2c081b1004a062406b80d90e92040c8a085f91d3a3e8409b8e7d008e498409d804909963d3c08981db25561abc2838263173e156c28088df0259040e05d802507ee0624810841703623e8408182b48177408430a8017036217dc17a8331018e47ac37786a70176044a029c3f700a63e8202ac3912632328a029c4170362040c8644017836a014ca148017254e01540de8b971816072c12b812a8397449c01641bda656306a02ac1b500a650a499580171f4204ec9538c1b1816072c12b81bd113a1fe40c4874910b601520ded0ff16c501560de8054836b005c029932b004a06d2095c05502560dbc14a8b6282570a8c5a2405585462d3a00bc053254e50a410f81171f4204ec81080c92656095c00f80170b0617fc2ee84fb0256015200bc5830bfe007c2ee84fb0256005c5ca40558bba187400b887116c22fb45eb881d00a9087e0298fa1027650a408b81890e92472c3c5886906a1072e85b8b44837b42dc09341b596722ec485b8bbc80a7014c0e5805314dd06868ac8b5480a7014c2ee81a12272067e3dc819e834300948ac8b3c80a706d49048a5b00a6007c2ee8971079e219c43887b9103a06f2029c5dd036a40840a7821f00a60db416081a0843f009450f84fb07a218044b887d710e20fec40e8a3f084e0db416041b5804a06d410d85ff0b060d448ad88670f7244e459e421b82fa0c0402241b5882e18540da830103c2011409d835110ca213496791ca836b296c012841902fa17fc2c1835110ce1ee40da913922b62cf20dec7b106d506d620c817d06a221c440e88670a121774516841902fa17fc36e83b1076620242648a6883430dbc529412d9da61872095c58309e6132430e8865112a213427592e1239501561b78420804b01540da812b03420ba4012801f025a283457087bf15a104b6174812d034304ac0de8511034106f602a81b5a3e602420d3cb6d001e2d520d0c2e9004a00ac0d3812b083a06840de83df0bfe05ac0da41bd864a2fea0dac28d14b506861748025034210720d3c12b00aa0ba40488025083a483428884a88343080c5af415b8ce63a62095cf0b00ab0ba4012801f005617fc02a812b152e2b841958ad082570ba4048805503420094015841d02b604aa0d0d2d514e1056e2a4802d0b06252c605412b85d200940d0405585d2009400f80550256024489a8a0c80ab04ac1748025083a02440ad913500aa17742308325144d01561748025005615240958091226a01540d0d14f0839056e92d809082570ba4012802b0bfe152400f812b02b505ae250923a82570ba4012841d0056178c09585e3036e086c8a7415ba6f2456c174812d804a007c54b412b8a9200b48a7402585920092093cb4f0b06)) (q (ReplayFast.packedGroup 6 0x26644c983db042630e411040f7934a266c0c08992808f0ba410481e901ee011c995902105ce032427d8b550c92296a023c0c723d61524023809b24c2044a023d29d170e4cac07d854909f6011a07dc549253a47ac20b861505ea0fcca1d86f3050e103c8108689037d011e2308601008e187c2c181270e8a295a023c86710d61ee43d08047144617a452a40f781ee3b140f4820901364d24300810705d203ec38081cb078205641fa84ef08c2187c43387b90546458452d40fb81ee3b140f4820901364d240be84fb171a075c56240f781ee07a410480fb02fa0b9c2b48b2f153a2ddc18487c30f7220e48b08a3322021b6410790e3170103ee0f480f7170e2b148f087491796320c29740f781f607a42a4829f041213ec06e821b01ee2b144ef815b024622ec0578320843715240f4820905ea0ba41f986f321a610a418785db26920aec56240f7971a086c10f8127129603da10dcb8d15822afc14d8a8e83d30f3c104821b253a4cac0f4809b0c020a7451d8b9709f6164495389c2853b086c104932b03d2408406482f5081e026c9bd8ec504de05f406386f907fa0ae494e90a10dde031c37c91eb0d4e4cac17a83f3287613ec79f809d0cf61a2414e8637284209949278329049612fc5fe41e98436031c8f586a704124cac94e81e902fa0b9c3a5902101820324191937b05ba28ec59a84fb11310b76104821b265607a40be80c723d61a9c3a580c106464dec81082e701921be41fe82b989f63c44079879d0f3e1fa43dc8f53088e28b20f4c21b018e1be48f586a70e920824995929d0a921d5438e943b09f60b740f48b7e82271a9c30a81b105ea17dc28c8112850f50ec379871d08521d5210dc21b02fa0b9c2b48ec504f60a1c5bf8b3508862a92143c21b01f705f42b480e105ce082417480d1003a0254181861105ea4524880916301f61c1c98d421b84120bd4174821b020e026c14382e1227a072c1a783c10b961bbc1fa87670d120b240618f1119be239c15c42e1954a09ec5cb92490bba160c30c42878412086c208829f01a2038427d82e1050e0c0e0618f11198d0b8686985cb1a521c343bb421b84120ba410d84fb05c22aec5bf83ff2492033c0e587c716961e8407980b517a90b861b783fb079e082417482e1060647843a485cf15a22a5c2ef80b5240e0afc5068815220220e4219430380c22a92170c1cb21122a9451d84391725086e14f820905c22aec5ea821b129617dc8698b4a85c308241b782b500c2205440c8ad10f721e8497385e9141a422454b41e9924e257c0f442dd8bfe0f3c1fe84fb01a207a416e874504ce092c52542dd9686504451041e98bfe0dbc0f482b48537160c31c42098412037435a42178b161ac20f4c92710260b740f4420984124a748f580c70b361d2437c80d105c250a410b92a70535085e022821707561174a0188430f1a1e2c43585570b76172214dc20905c20c0c94e859b179610040688601018e1be48f586a705d21d543918bfb07b60c2c183829b02f50c2e2a082cf16a90c0e5e5929d111e166c27d82e907362c3410983712842391a170c209253a166c06386f923d61d243bd82e1254e2f82170c3fd079e034430084fb06de249c20f8369102607a45b6889505ce154c276420984120b2434d820905c215a406784fb0c060c0c10b83ab17f61784586861f010a4eba181c69b04120b842b4913d0ba6478406784fb0c060ba418185e1161a0b1c5aa889903e605ec183861f10ce1f844d08178860f16049a48f711e9a44ea181c69b04122fec170c77b07fe431c74688131ac2199a104c69b0b360b841818209047e2d544a581788607180c6ff87c70f421dec16781790bd22db2170c69b0c06166c6ff8e8d10260b84104823f05a908262cd869b03560114104817885c31dec15b8b2c85bb154c3c942c186e20d9215dc4fb043d075e2ff861f10ca3a340d5857104d2075c5c18b8107660e9215bc3cf06f650e206ac1ab201a1f1c3e5878d01a90ad61e788e085673d9485781c683271b64214405d80ba07cc1d781928547288c89c8b4e844307cc133875708020b641b891110eba1e9a06ac5ff01aa088214ac1ab13ae270c16c840313f626ec3ab8780836b291c5298a1b141a28ec06a81b4851b099c0c942899de6429403881dc84e315845d5421587fa08520adc09b0bee2f2c869815a82b3104417a87770a4605642e586ef0ecd09be18591ea841317fc10480d5201a1f1c3e58bfb0f1a08862bd854b0891087e2ff861f10ca3a3474c8bc704122dda10dc5ff17aa2dfc5ec85830411085e5f1877b180908262ef833682ff13241a2883702fd080e20583e9285e1bcca1d85cb085222da0f7c09b09a9076e20183ff1795072e1f986f308520f020dac21305b20dc40da41bd825a303a0dac4030671069630083a883430ffc20f419387ba08220c4c419078d05ee32a8a5a81430c04050414f8c124b8a097c16d025d04de9a392a4826b16042b541298ca2089208cc5490691041e32683ea81ff05b409440dd82da04d2052c2890449015633b8b7280970ba4083402b85d200aa008c16d002100f66268216806f13fc8aa86a4802f00dc00b804b007a483405285e30bbe2892025c055007b456401e8037002e48340258603065629a2065c2cb1475012e02582d3006d012e01b8017241a29ec01b8017241a) (q (ReplayFast.packedGroup 6 0xfd433481db1255012e0da84fb0cde011c523402d822602ec023867711721f0c3f081271e1607dc015804b005a048488088bb0db202bc19084ff17d645145af402d91721f0c3dc802d09fe15fa016d37b11723a344328603012a187c0b5802c824f011c33b81b5129604660238bb48227044c1638113008e19dc27d80bb11720b9c11f804704e204640bd81790bbe09a42c18321015e49149a4877b183504663e187b9017605e435292e717f5044e02380bb04e20244089913d0b9613ec06781191d4e02ec324817a82332d543bd8b6c822713ec05d80470cee22e4746886504e204640488603022605ec09083ed064202bc92281cd0bb6187c0bc894b0059044e05d80470cee09c4015816b034d016e301861f00b6219c52984bb169501d611c8075037902ee0238113024a02ec093812f139504968968354817706ec0cd8047155e049402389cb019e069433b91e10ad21d2405d8044834b13ec09280471396180c1a082d315f5049613a811307ce066c2058047223201fc557839705964cd457d90e50cee038413380cd25d64a0468f8d210f3a1c3c11788bf01dd044e08982d1012206d4089819b0122011c0928a468227066c02381a505a60e4c16582d10cee044c07088b9019a10143e387a109f624ac07a81bf145a01d45af41bf815e22e43e387ed080a0334058826714360aa41088233046e0edc3898d46834b011c52381a503770b440dac04716790696023819b024b2abc8b087b71d1a22e4092419b808e064e94e801e82b74d8c5a641438bbe438c21d85c882830dbc15a411f8f6e1ee4746886711724de430f411b84ce4ae2083c267218100e60d883f12612047c01c850c820717e4998405b8806050c02d40fb9d0a111a065c06702c501fe1c6911880b709542dd8e30808f01fc02382e900b60fa416882b080b7011c168804705a601fc94e804704ae016c51d8b3509f602c430a840b25525084674405b819601fc06386f923d61d24023825700b603ec3a289bb169642543db87f905822ba207dc3d900fe031c37c80472412408406480fa80b728b450d805b14a503ee02285ff0e8a50445af40cb80fe4a740238257254e3b1402285ff019628ec08189c28197011c762804500fe4a9c06386f904ae032c4c68a1b0b1613ec0688081023603d42de879d112a0692065cec5008a17fc03f92a70e8a26ec9cb81ba80b7016c16040a98e221c3432f9122812b4dec13485832736252c513407f808e01fc09782e9012a02a407d8127012a283404a80a901962a942b48ad881f700744cf40cb812a0ba4023807f01f6056c08340a9812a0ba4023807f01f6056c09780a9024e268a054c32f01520b2c4ff40a9809e02a422387b910ce15242e49379152e14fc568409585d2011c03f80fb02b604bc04a91010b0e045c09386d913ae3a644dd89e90f86177c05a841a812b01fc07d8141008e04bc0658095003a0b2c4df40958196050430182e9008e056c04a84fb032615a488b8a31146a1be406788f10611064e24b8a4f080624aa04ac0cb02820ba4023815b07b202543db8e8d032615a488b8b930df210c20c9c30917b5032e0a0804701960504174804702b60fa42f18e81088e1edc7468e9916fe2d2c5ea83c1032645ea0a0c2e9008e056c0978141024e26ec4a589e882830ba4023814102b708fc10140958bc6111c28a91612272125c04a8b58828313ec7888320824f0bd41f485fb2292440490691630e0e02643b940fb808e01fc09786171d8a026c33c80e101f64da41c285b31a5503ee023807f0cf23b14300809b071a4464168937b01f64de4552804f024e111c4fe86391409049e3de87a1102d03ee023809b071a446416886791d8a03ec51d8b9309fe19bc59a40fb81f6125c0ff40fb9bfe3a3443287c30f724dec07d84fb0472187a07dc3d923c605ac89c8b5880ff011c165807e81ab26ec3a289c280ff011c03f80d505a2044c7628045024e13ec06780fb0c922cd2093c2d1022628ec516894b14d1044e5068aa5020f1d1454b410389f61a2a06ac0470596011c169804701c2035403f8127020e011488b811316fe040c18441138df2180c6ff8405019a1f1c74687ed10ca3d4c10585c90b021c342aa410785d206d407d8b7f1d32040e2c487c281f70f64202816b08722d7a06ac04700fe28341658aa50e8a0b4454b407f808e0b2c03f40bb842e192a03fc047017601fc1698ec5008a03ec06a89c30b1604fc089821d0d1a1eba06ac0dd01a903ee4d18a8b0b1602045528103023501fe03f80bb003901fe05d8127008e0b4c0b28045008e102c87280fb00fe3a6445c8b7e80ff1f0c3e2829500fe162c09f821d11be192a07dc0fb020d02ee093804701c20f9c20582e9223248341cb838d266a439405d91170e1a1c2c0a080cf0c4d05061b08a8a81770ba43a080e1008a18040a0815b16fe2bd474c87c3172e2cd45d087f50e5e02ea0adc1ab1bfe101406687c3186e34cc68f82ff05e6343c3c0819b005a34aa0a0c617152e2a2c9bc81f309f636d46d985b1096e12d425e412785a2011a06ac4fb014a27a413480d513f5044e480864a820f265453f8aa71536162c2f0831c81f7038407d858b020e2af454085e109ad041e2c582d9080205040838a8d11be29f43ab83db01a217241338c33233d041e24f833c81f703841c289a51322) (ReplayFast.packedGroup 6 0x195a02dd1371755014e3198aaf176a2cf427780cd0301012e0078047807200f6000814c807300045e0402583be07841dc926e801f003c0168001173a0004012875b001e0ba49538615082e47ac954803922822da40cc82670ec900de38f80c0804b0094007802d9f424084849803b031e028c7514025801e00049958c20801f003c3ad82e90a9200b42fa80251fa2424c28185ab01c2089c3a08ad50a8600dc5644025805a17d4012800f0eb60ba43038fd12126140c2d580e10e82033c69992390e5e1f1c6008c0b0f1a023a01bc72f08ba3562016c00115ba00040078025253610641ed875b0eae0ba40d5802d024603845ce80cf006a48ec1b6911b0f861f1c20887a1006e2da4133878105ae0bbc17582ed0e9a34449978d12806f00041f88103182202bc939402d80021d6c17481990e823064000860703564a6c20c83db0eae0ba42848b9d019a00d491d836d0312446c3e187c7082250643f680e1059e2da41338f530f020b5c27183ad00fa3562012c02502022b14012802d0b56424a016cb87001e1d6c17482a10e8200ae06680e6804b00440008add00024834174800f0eb61d040cc82d100fe033c0008b9d00020f9c174840b01c20b4c99a90e51a7a350c957801d8002007200fc0011739003e0078ba1005600045ce800f805a2b840078025005a0ff400f403587fa495491d402d804a00ae174803c804b0004610800f00022b742fd923b0f86440486987e10db2000460884f716d1007e303923b00c21f1c3f680cd0bea2f8430684110eee18cc37c84ef1ea6195c9908b6c803b05bc5a4401780023062008c00117ed003e00b8011001e005e5fd82e922021b6484490fd1d7e02bc01e800117d22e145f78b5309ea13242f283d705f100460808004801f0f9c0d78ebf2262452488090a3051e128a002cc21000300740158001004a00140158001004a0b1c0234005858e007a000c01d03260074557802d001e001400b801d000200ac30183ff002205f4173820d175a017c067934a8023007401582c70ce20ffc59f854f1399003e0028001002e00ac2b481ef04d9001600e8001005619dc01a8011001e2eb43d8881310363a3441e88b9000a2ac2007c011003a19dc01a800f05cd004600e8677006e00ac008804a806b005c00e8001005600444e24017806a00ac1638016801f00740074035803a19dc015801705ce00dc029800f87fa003c55880351555003e015833b001e2eda029c02b003a00049ae84a9155100de17385ff003a00ac84482f521a61bcc1f9842901fa072c06985db0cee188407288651d1a031400e800111722aa2016c001175600760158011006e014c000802b003a05f42ff802d002e26ec07c898c80a7000401b805b00a6000400e817d0bfe4dec015929d09f6031c31186f910ca408444a80c903d6144c5c9405b8056277c52d8bf1002e44e417387b903d900de01b80538056014c031805b00ea00b601685f721a5016e01680530bee0004015805b13bd01d600b89a3017e263202dd0d3002d014e01682e9000200ac00e852d02fa17fc0318053079e016c0e5827b084a1ecc40a812d08be08e2029c02b14b62b145f8934900a5018e01680632112016a031c0010056277c844801680b700ac00b89bb1346131c4f44037a65600b200ec02b003a08fc00b402d81ba00b401b805b0bc2000401582e70bfe277c4f484ff058e188c31f89c2806f00b4163802d05d2018c30a841700ea00dc02d8001005a08fc0be8091147600ac17d409187fa196a031c0370056016c000802d047e05f409580631dca2e5c0078ad480c700dc02d802b04f6018c0078a0d11f62b42031c02b0a9900de015805b000200b411f817d02562fc401b8ee514b500de02d802d047e0004015817d0bfe178401b8bea80b700b44fd802b000208fc0be805b00c602445d080ad0a2229ec4b888670f72145460a4091879e00ac3d8881b107a0d4460d8ee5005629ec0f28c1480eb3a7401c91ea80c7016c570935f00564ef202dc00117f500b6016802b002e0ba400089df1376016c4e1800510e2207421382c903b1016e015800113be1384317404b8056009400b89af138e252c4cb402d8056005c4fd400185960494000839f005a012c0158011025203841c280a91ab9012e16882cb005a0004092839f005603fc0158385138613ec052849901ed0006015861700b60044016801d0252012c30a80010b664da4a108e7280b7012c016805b005a00ac07f898c80b74a7400f802b0bc6016c17380d5033e425202dc5e3005617fc42289fb006e27a2025c2cb008f00ac07085431a6d00b601582d1002d00ae01680470336012c015913d0ad2172c55790d307de3c2c54b8ad10eda4de405a86d9028500ae02d8047005a066c025867700c607dc785802b15a214849bc85ff09fe187c08f886725ce1f84506908922022a5c36c84f680c7011c016819b155d016e05d819b005a2b12025c19b005a02ec34d402d8176011c08982f5005a08fc84490d328761bcc0be85cb0bb617dc89e8677009602f437f87710d421c54277807504d1012e023811901a60b8a016c4fb005a44f42e5811300960fbc3b686d923c215a403180911e161d2489a80bb02fa4dec04a81f500b5025605d817d012a08e48bd81bc812b4dec02d404b817600b489e85cb022606d408c80b50096))))) (q (q (q (ReplayFast.packedGroup 6 0x82a083c0c5015a0df413b8060815b00f40ed814d0246064c1eb81a90162042c10e81b9015a1edc16480c3020d077e0b6803d03be076c091819306e6042c167839904ba04920efc03d00720b1c10580b9102a1ee43fa943b21a61ca42fb82e5000217f20dfd1490e524cac0df40fd81a203f20dfc16f037a072410783d1226200f40848525037d074631282ef02d50736002803d05a205840e881df039a072412b81e883bf05bc12b8a2c839b05840e881eb03be07320f5c1bf04ae047a0efc2ef016a095c0e541cd83a205840e682570186077c133827083bf095c1eb837305b205b40f586d9228e448c39485f7026600046158305185a1fcc86081de83d70f5c0f5910304e107ae12b81210fce1e3c2f481dfa53a03fa0e6c2cb039907460e881df03c205e428a87bd0f4217a413841d1836e07440d3816b0a2a18942f687bd0f7620ec3fb84e70e5210cc8a341d180720f740db82ef01860fa40b682d906e6042c0dc87bb0fee0c14394876b0bee112a0e6c16f039a06fc0e481cb0412099c05a83d72202452489882d906e61b6439481090fc505860b082cb03a204f403f41d185a6033c0e881df03d6049c27a860906810746201803d03a21f1c3e287ed0f1a1ff41298055055a04ba129c9150e921dcc30486f9250e07f20b0c16100fd08460b681b70216094a0b0c13d02da0b7410881cf007a1a0c1ce816105c3033c69142dd82da073c2b48165007a1a0a13fc1a9079e09fa12ec08104b909fe058827e85b700f428a819285af132427a84d885470b5c16e82db05c232e2096c12d165906b615181ad17a104b6591872f15f5017601b807300ba064c08f920707fe0ff40df929d00a9017603980370022031402e920707fe0ff4094929d02590bbe05a80b102410bb61678f5082b718940ad80b114a90bae4168630833704340cd410783b603f40a68c31020d0b9e89a8072843f147c10f42e585ca07a215aceb705690b9697381de85c70d948bb82b685370464059811284630ff414d422f846231e46a0822f1a7508c61718c71046231ba171c23d0b710b8616e847919810b7616b82db091e11dc65d42db8926124434e42d78ac64db424a847f1cd10b062538fdc8577173481f429d853a2c32010c3a100420e8a15cc3b90ef90a5614a832912a223fa157c38106f22f2a154ce551cae134467f42a3835a04f4566429d87020ddc582429b87fe29fa14ac329052a121c2378cba852b32d423d8e5e851f3dbc7d2894e850f042c9d3427987a60aba0b3c3fb04f103061f690a7018240840b38fa0850301840f9803884e30b2c00f426d80c6095c062421d821649a410e4269a83a46147b3420381fe04b41018081007a0154085837f04bb359464289b91d61095620280cd09fa48ea124c0d1025904de09b817a847f16cc09b823983320d8a10ec2d902164a2a10cc22502f500de112817b007a004401b80c5043a0b2400f821903f908ce1678060844b00441be8046844312cc0218456843f1224765881e80030004536421d8002129210dc001044906660008198842f000458b421180022daa107c00124f9082e000926a841300045514203800227020ffc001182507f60008c1083eb00042ca41ef800216620f6c0010efd07ae0008b7c83d3000452841e180022e8a0efc00117a5076e0008bc883b300044f641d780022fba0e6c0011415072e0008ace8393000455c41bf80022ab20dec001158506ee00089dc836b00045f441a780022cea0d2c0011765067e00089c8833700045dc419380022ea20c4c001178505fe000898a82f700044fb417980022d220b7c001152905ae0008b5c829b00045a94143800226aa09ac001164904be0008af8825b0004579412b80022b9a094c0011511049e0008b02824b0004585412380022962090c00114cd047e0008a448233000450c411380022c72081c001172103fe0008a3881fb00045c240f980022b7a07bc3dd1181039e1bb813d07fe033423540598012005402c817480ef183431a80770c6503961e98fed2649037606e8a11016a285206ec0b101662b8a06ad29d2141034e30285090b0a11742ac40c5800229da060c5f5242d02fe0d485ed02fd01ce04a8037817e01d408b8037067e4504039914c817f01d408b80370bf2143c0e4914d089a0c7a01bc075022e00dca148611227a00040cc8741005502f60008b53263e2fe201bcebf00ea00dc08b40bb8a7204d405d81fd090e399205dc493270900de30882db006d02b60008b5326262ea2054c0010501029600092f481470004601408f811e02562fa80750123436408b408f858e00041f88075022e072484481990e8250a4015c01f0056018a03fc00117b901d600791370079012e2d7940c801f012c479800e809700045e0804b0596003a02dc0011651012e00080110096003c94e805b059230445948add16d21b7c05a83ff04b901860008b6880b70b1c00740378bf606bc8a4910122c61b3c01b404b801e4a74025800100b63084000911b001e004493e806100c7000456e406180020fd41e091e12292440432786430e921d0c36c931502060b245a480af04ba2c0a02dc0011842003c1fa85fb0cd1012e0008c210396003e007804b226e2dd4029c04b0202012c016804b0bea44dc00782e50c1a2f1402d805307fa17d489b8e89015e2abc30380cd0492) (ReplayFast.packedGroup 6 0x9b624880a284bb1204051425388fe028a126c47d0145088623d80a2843b11e4051421788ee028a109c4750145082e23980a283d311c405141e588de028a0f0c4950145076624980a283ab123c0514149a5ce0b6a02cc3f100b102860a480a0839b4864039402382da008a029c29f00a5070633e822083770b0c15841b7879e126a0d4c17d084601120cfc483014504f60de819303b606ec09186090279066e6478e0901d634b20cbc0cf01a229fa0bfc60b05d5020e04180a282e7500c0514167836e09b209ccd45027231cc66540bb81761314051415d89a6394a0aac56d01cd053e22e80a2827b100c09e82868297020402d4145807a0e6a0a0c141055e0c5c4ef4141853a26b209cc0eb01d2319a086c4c30546028a083c2a919f6133c67e40e7897e0a5405140e583aa028a069c55f0b82157205fc2d10502016a056c4030871028e0568b57014602fc5f18423180a23cc5c5881117f902b605180ad017e2f8c90780c9277604ec3c286f926b61d2420b83e5058a10bc5c582cd06da0d6458c8343179902fe056841701462ff405f8c052656051452f8baf25ce1ee440a8141179a43344f180b907fa23cc5c540bf97fa02b405188f31716034427a808708d2297a056c0ad14be2ff456480bf014502b656480a3020202b45f140bf815a2f8c3c284230df230141f08430810f00b4043401588c6193c3268ef30026005421b40b7816e0e041bf8192816f04941be812e800300040bf819f02220762000c0010336047a056c3ff17fa02dc0568a5e816f02fc0518095016e086a05fcbfd01461834479841117161ddc26484f5050502de05b8b8b11e6028a05bcbcd01ce028a056c3d30871023e89b808e815713240a7405f81560c4201ad0bb05ad009e22a93cf08a5003e02f8199017e02b4007872f020229ec1ec88ad0f6e3a3480688f31741003e05f80ad02da073c0cc8c1b001e00d45378027088902b605680b713dd02b602f872f015a27ea05fc05f05420ffc05f80d30e5e27ec0398a7b072a44e2069c199006a29bc04a89ee817f017c15083ff1ac602e2013c5f513de430c85582cb01c2150c013819723b6057460040358332017c60d800f088a02fc4f78035054217bc81d87b70fd223cc7628785172e2f6437c840101a23d4c1688b62806b17bc81d87b9102a3b140a08bd8801f017c60d83db0332302c4798b97001e29bc01a82a10f0a1be430284dc806b302c02f8c1b07b606644798b97001e29bc05992e703ca1ef43ae883b24e9003e0cc800f0202021c10d82a10a360df401a40bf817e50a428d40bf981602dc15083ff00e629bc02f8c1b07b610e205bc05f18360f6c0cc80bf0a3602dc222860b0b4a4ffc6058a6f274a10c205bc00f016e29ba05fc04b18024824168920f182e2d8c0648389181502de05b87c30f72145460540b78c0e37fc1658b96815b066402f872f016e02b453d40b78bea003c86c8c1e815b0664025805f0e5e301489c87bd1076055405982de80bf06645e28bbb0bce041c3ae810d148e017c15080b701a6012c5d78bb5087e132418a86a480bf04345238bc5020e1d7c5dd81990832183447981cd015a017c05f851b08722ed202fc4191396017c072410d833217d45e2810d054202dc86c8075088904365e2819900e6183447989cb039a2dd408680870a3504365dd80e7174a3b147b588dd088902de4e58bbb033202dc2818bb5175e10ac21f8083148e430c855825705960ef40cb813923b6146c0678c74816f272c5dd8173148e04340d48bc5020e1d7c2f38757033218d41688bb5167a132405b81c10f6e1ef41a2883b088a0b7c2d18bae820f07a40cc82a102ce02fc5da810716ea07940438a46820f2f141508167176a225c59e81990c1e07345dd84130296291c08381e082cf059c28d41e983d22f120f5d3a5286507a61688bb5216e2cf20b9c1010331034e27a8bb4817f2ed405f8257148e06a40cc93bb02762f149048445177614245e285e70eae06642648605101a1e2c069804b175d02fe05f8073148d02fe0cc8bc50eae2eec0b9875d009650a45d78bb5088a13c405f417383320a840b3851b0c1e07340b941e18352179c3ab92e70fa213243db805f068a457c22241cd87fa44f45ba417391f62ed20b3cbc505420f5491b4107858e02b65ba82a1178a0f540cc860d1d8a24e422286f90c0a0344329406d9f4201b4810401d815a05ec00281cd003a0b4400281cd007a00740478107024f049c0c983d3023d049e1e783d90245041e0e68005007a007404782c7024e041c0d24127839a001401e801d011e049c0b981e10326047c9738eb702cd05ce00281cd003a00f404782c7020d049e10b812f024e044c08c8125056a478a00ec03d003a04bc095811300ba09c40f480750bf605cc08b41e98256099c08983d7024e0c0408c8401025217148f1401d807a01cc00e8217073606fa018c1a500ba069a00ec03d00e6074406183e9059609c485a8cdf006200746704031849a447c01880a8803b084c00e81e083bf038469181d7819e018a0e6c00505ce0b2401e81070071072616780c2837f030c0e88ce282f306f40c98123267e075a0b0c2670495041e0fe84f5018a007c05985ed01a203ea056c005039a05840569089037d02b600281cd02c200f40ef8039015a041c0e481e902f202c413c81b9a53a)) (q (ReplayFast.packedGroup 6 0xf407c817b0216001404d813303ae174207cc17b018a17bc0238011042a007a05ec10b008d029e0188504814b00c405281fd016613d40e48ce8814b013c053803d014a07f405e80fd024902f602780a7014a07f401b8031018a017602e80b319fa02f4061941b052e0a6414982c70c6e408205ec1bf01530b1c0ef40a7809e00c410d803d016e0e8c6ed80a589ea07f2018c04f01f602f4281803d006201cc10d80b70022029c1638711014a15a494e913d02fa172c47482b3039603e40b780a90dbe36e207dc0bd0a0600f40188073043602dca1081d701c20e8c69140b98172107c1ea81888063140c0fe8503017a05c401880ff09de031402ec03d00ba0db409380b323c61ef43dc87a1102a03cc20f810301f60922081c3ff253a0b1c0b740ff807a13bc09281b501fb048c07f80b3058e03ea018c50303fa140c0f581710a0600f405e80fd01fe00c4089805d025503fe0a6805d036900c6281803d017a05c407e803106f606fa07ec503007a02f42778119058e03ec0918121023e03fc939917d056d03ee01e8103036a064c07e85ed01f5040e01e81030f4203cc064902103ad040e3de88190292069415b8102823300f42778113025e04642f680fb058e09220b8c503007a02f410d80b702e206fc16381d119c6200ca0d82931e8a09a41248d2283a3080c10d829b0102321477480d11a4505c605e8503007a0e8a05ec50304561b14167804f02e2030c0e880bd0eb6007401b832d03e6086c67681bf0e1a1c4412d824719e233bc6318ce10d1e199403d80dd81ba3f9a0f9c503059e013c0b880bd0eb6007401b838f037d02f602782cf0a0600dc16481f3017905c602782cf0a0600dc0088171059207ce030801f0d32205440c87e10f4207cc21681fc83e717a40ff417182861d6c0b8801c83db408c0f6885910fd07ae05980c4801f003c28d41978a060e8c0118dda82ef0a0c643416b94262a0c5878afd16120f84056416982d2353c6aa820b1abd05a60b48d4b0506355a0b4c1e9049a354208bc1170146094c0f08d4b1df6354208bcd4f050e084c6af8efb1aa901d603a8116828f38241438dea81ef03dc0a3416784e61bf449c4147990e323c1058c88828700f4039411b8502053c6fc4111853a01341da40f781ee37bc1098dfc81ef09741438de881df190c23340dd9d2e21e496f40cd8012115a05accc31cea088473740a1990a37740bb8d9a812332040758d1e80bf02140484053812e321404280830285013e02f80cd00a6013c16880a10bd609c4312806104ce1b7c14280c481430334002405f80be0b44050405f85a2013c02980c305960b4c02f80ef016a03dc088811b0c4a065c06e8cc923ae427c38a411b81de03dc08880b500be0b4402780530c4a030c16582d30a06065c04b8cc9225a40ba07bc0ef048a017c168804f00a6189406182d301ee015c8198cde81ef017c168804f00a60b2c1698625018632ac06d911319bd02d607782d1009e014c31280c3016a318c16982d101ee03bc817912d05a20b4c8178407213a191c04b850311aa3e549ad40f781de02d402f82d1009e014c31280c318ca03dc088c2cb05a64bfc025930081ef017c1688053018603bc7e382451b6503be02f82d1009e014c31280c305960b4c13880ef007a337c85490ad205e3384676823718c503be08c828d025503760cb86250e1a13d4666405f80be0336168804f00a6189422040b581020214025821a80bf0b44169803d0152014c13880cd009e189406182cb24b9014e080803d04e20f9c12b804f05a20b2c169933509ea03440b380e1080a182468f8d29221a195c38980b51a5a08f4095404f8596013c12b80e105560344029821b05a20b4c02f808101de03740e540ef82d242aa06ec05304360b4c16882ab009e095c02f808101a240343e387a101de02bc85581fc80bf2b8c02f8a86809f0b4c0278b1e80bf07ac089404f85a60b44155805301a2086c040805f01ba0b2c07080f7009e18241a084ef0502086c63688d5137206a406588da81ef037416580e105a2030ca0482aa81bb0b4415580530436017c16982cb241e3ba404080c31e22318a02fc16b03a204841ee8047021607cc08d80f680a707f415582d105960b4c02980c3052a0374068925d05a6285416880c300960b2c8b8920f2776017c904814708120a2458d90a1008a44849e5814f15ee044466a429580960b2c1698085052a483c02f920908120a24850804525a60a7e0a78c88852b0b4415580530186012c16580e1052a013c0688281048a333214ac2ab00961824048c2812219014e2fa8053012105a60b48c6c83231aa49c84135826a23a4094409d8d4e027205fc2b10322010c05f819d053d06460ce80bf056206448778635052a3f74389829c8563012c05f42ad8a8e4362151cdf3068d0a8628b8776853b0a746fe8e1503d237ba14fc4530be243ba013c043004d0a7614e824d050637a214ecdfb041637b214ac5cd0a8e42e4a024145819e053c69340f18166033c27a80f10f3a1e7c74687b90c82492208ac5f127dd02fe05f838b071a064402d801100723e8403183ff022a358205fc14507260b4481780bf00fe016c1658271249a19d205fc393017d07be23681ee8147122c0514287891a028a141c4890145021604280a2850313e40514279890e028a13bc4850145) (ReplayFast.packedGroup 6 0x90400040ad929e0002055c1f1000100ee01d8000805f00bc00040a9a2e20002050c3c50001027e479800081233dac0004081a356000203fd133000101ee7e8800080e743a40004071a17e0002037cea3000101b67ba800080c73d7400040618c16000202fc6290001016e2ce800080ab16ac00040538b520002023c5a3000101162f88000807b183400040398c6a000201bc633000100b63188000805718b400040258c56000200fc5f5000100766c280fb0b8d004626080e4800b002480b4001809e0074000825b0002009401b802b003e348a000c025000a00dc008817b000217e400e803d0746014c03189b9005a02ac0be402d8a1e167c11a8b3305c100760088025007a05ec01b8005003a0e8c0298c85006202046ed812f024a04a407583cf07fe068409a88130b3e3a349f680a0803b0074012801f8592038200ec01d002200f40bd803700f6020c01886c503360b24167801f005a00e40758ddb1c1a091c15340398456348c6948d31073a091c12780910d1e0cb4690866b01b900b6008803d004a007c01b86f90056348c1ce80611d8a0da40be8255037900ae01281d6803b00940eb8c6c80030094008803d02f6000400e813d041e00aa012c011007a05ec01b8045073a00e47d08c3f004a03141088046804b00b4022801100723e849299021002200f4022839d004a4ff43628031249e01c4037826305da039a01cc02d002200f4022839d02f600dc00290211f4200e4062804701aa084201cc6130a1e45cc04f402d802205ec0418045007a0e7401b8005190a01b402f4011807a00440168073018a0154022801d006e049c01c80450372107a02ac02d00e6049c062803700aa0074107841f007320543dc82cf015d00b602d8011006e00b4022929d00fe47ac00f80390e920b8a016c0ad00e600dc01680a8815b01cc01680ac815f48a403040ad80e600dc0df40ab819604fc6cd40a78b4a168400240998132029c62d81e11849029e13681d5185102660818c2680bf3f0c8ed8d651f7a02f202cc05911e6029a02cc0a700be025410d80310c12029c02f810109de026402c8b868133033c04186090155017e018805f0436020c2778609019e0264055c3ff23e90266018805f009e086c30484ef013201645c040998106182407880591465017e02781cf014e0384018805f044e05140be405f806213bc30480cf01320ffc0558b930cae017c53480b116be0b3c58f40ab814e169404c90c70f8e1e343e188390f721f2c0678609039e038430681ab09de1324973928709d21be422d877707720f0c055923f0af628b4283857702a628ec86387c70f420ffc0678609006213bc32b9241015e045c3c188f88157029c30680cf09de13248ef874f0e96431c3e3878d0c124a1c37c8777077202ac3e187b925ce1e840188a3d0bd2017c2558a2c815717cc12c40999d8a013c0568099170228cc5bb8b89080607dc2728b6e8133033c304804f014e13bc202809917da43a40ad86568133013c053860d09de02ac2be86f90e9e1ddc1dc8bfb0be60262056c0cf1d8a013c01884ef0eb602b45198a55030202dc51640ad9d8a013c1f080b9170202b45bb40b9809e101421c8bea816f18240e782cf00be05aa04cc2f5013101962f885ab21dd0166041910c808b013c02a80250592408400880c9000a0154862932b003e00dc953817b004a0ff405c88130fd2031c37c8f53046500ae06285bf008d005e2d7821a800b005c01580050eb60114027806500ea031402a803d00b200f40bc81da80cb00143ad802b026e16cc01e8238805b01541cd4005814e007400281590e0e44040278054805700ac762801c805700f40278ec5005605ec0398065018900ae00b875b03321d04112816d1bc60e74106802a802f005c8b28017007a013c02a932b016e08fc0bd4017807a02dc0bd802d003a1d6c0cc80170072043c94e807f0aa20b640db40b7807a013c03980c500aa0074032c01100b301fc00b81c3007100b60278010804b00940168143004b009401e80c1004b021c12b8025043602dc02c839900b6020464280652041016610d8257016e009402c80d70296321206bc06522ba38ea02cc2570745009602c8ea31d12009430785f52546032409d81090436095c06b94010b02060c3da87a101ea13bc10340d78106065c1d1802301da338a02cc0d707e207140ba85f925a2016498380a719560b1c06f40d784ae086c05b8ebf05aa104c053810b01ae0364130819907460632085c1e303ba172c0e38949195500962fa860f004902f605e80c4820f506c94f816281f30cd400140138c8603e40098eea820731640ec8c5c81ff321c13b8c8e81fb09e46f740fb8552057408340f98c8a132a079c2a10ee9036e0a38c8a814b323c0bb8c8c813732ac15e80da80bb37646eb820b1bbd015600880c5006e017402a929d013501760798055806e00440628001014e02941408055059e01740fe40f3814e1c040ac4055818a004401e803701e6069c02a80b101a21e8c34c40f3806e031400883d301e6107c1fe801e81e70044409881510323a343d090c700c2004406280b104fe03cc966820881370b1c1e9800500c60ffc030928d083d000601e812700023b1494e817d002208640bd88e900c5000610c803d01f203ec002809b000204cc8f58fa106b6359207dc047018a))) (q (q (ReplayFast.packedGroup 6 0x9bc04380210026013c37e803d005e000416a822b20424ab403f801103760fdc06c82e90012080404e8f1119ce33b4672904119bd0076669818701f61ebc5af884d01a600940fc82e9003a171c13e8cd0804b1f343ea8e9710523d6c6538e448043008406180310049003e0078d48804300c4012803105260b3c009800d008e00f4017809f0002008400b8037008204c4401810704d231ec27a8b1e804300c41458297001a011c38a803d036247ac20b80432676506c7ff4013809e000400980330362021c06182cf05160082019c013006200cc1678025018500ce04f80e1009e00041d082d501220d342a18c34802700c400680470182013c38a86f9007a00bc04f800100260e8c1d082d505d20364048835706b209d4102927b0e92086c1328fa101c2150c01984b1000e349402b8052806703842a1822f163e00cc1188a8b0f92443c577403395da2a0c202824a802700c40098025803e01ea00ac03d00c5004e018825b001a027c009809106b23e8407640138002086c167804701823c440088165239e336a008c0010309003601880388013080430d810280070fec80f4001809600240098001004a017c02a8003001a00fc0268014801b004c004800100aa000c03a800d20fa030ca0d82cf1f7603da006c0130e1a013c004800100be000c03a80111e220b3c00680f7018e016449c819d269e0172006c001002600343c183bf079223e2008c013001200040328c2f0019002638980128003004c38980030002090c7ee8008800300440008035013e00ca000c0011de100d614e801101523bc2008c0132842000c0608013002201645684011800601d402482d3002210f40288a0d158a17b4059803525cd014602c80128093053c3028011087a000c03a8049163e286c54580b30bda013c06782d7161a44bc91c4049810a3222009c0390006030408d80032742000c01f80608007000c0258051035e007c0e6808f01620124071801280a301c4001804b0f06029c778805123da119483e8f0701ca01a4788806b00ce105c9b5800e80d731a468481e11a1901a6783907d0f060ae4033d3270e1a00b2001c069014e012c0048069014e012c033800280d31c4c080406788b60a72032cce519ce082c67640618582036c03280fe809b3124622820b050e311c1608c2280930124026806e80b7053c0418c8880a7329c76681fa8033018401e8411003215b47ec81910ef10066030805b1ff2014c00c815f074e114c024809a80330184208803d00b63fe402985670b6a06540c7815100fe019c343873d00323a1c17e406780fe0c9c7b3812d016a380c12e8c9480c3016c0298061014e114c1118f7a80c3016c029845308a216dc3238643128d016e79993d301cd014e02280530e2601ea029c05500a6025c030805b017a03da032c0db03b203f2030c04f00aa014c04b805b02fa086c0418243053d010e01e80f2801b009402f80a700aa114422986470c8a002c00684368083007ca0d403f814e01540408ef30c860332009c061008a3c22004c0a500120a1c0f08dec8013029470a80a31bdd001600480051df5002601682430a1e018402280990bb2004c22a852700120352016c05108a23bc4229864323920432014c10b01bd000e0148003011a0224053845508a603bc0324029800600a404680a7005a0a72019c54301c205a2016c08d2172096c016818b014e0372016c061014e0254019808d00f20284057846726b200b2019c08d014e018428780c90316142a014c25f000700a40018100805b0a8c0784029814e0184033806b01ae17340164003805202fc053816d0066022c01f81a3000601046be8d7b1b02406c1418d82808315240208dd7043e3772020c0410ae63762020cddf20360312001c0a7017e00cc01f81a301163b1402080290a9205b40218fbf0ae6406c0348093016e000c0f390510fa6215470a851f03e9000e17b821f04763c5c3e988051b9603ac00140b7812637bc6f682a501f23712049cd6d1ad60a0c6b3406980d235cc6bb82831ae901a66d78db7043e36d2021c713017e022c0538110806700c4049402980c2029c014806d045a40d2014d079021e36c4014810f017e3762014c1c1021e37f401981c100c2029c0878043017e15240b6866b047601a496391bb034612bc0f780b710ae00a444081130d2a4b7a034c23b014e043c0c580d7016e40d476280691b3a414c6e340338382029c087804302da39ac0848d910316035c6d380b7095e40d483e8e9b00d2340c73680331c990426053810f038239ac11d8043017e042478b92c71e0221ec81141139c9e35e47198f1710a607ba087c04300d6127404940f195aa302c0788a6e8217043c0ea810a821f043c10b819f1cbd043e73181e91cd1042e06f824d0506396a081c2010d86098a080c0a70071035602280d50132002c29d40ed81c232aa019c03306660a42075c3350705037e06f8e611cba087473240df81be399c1058e7081bf079413b8e6a80cb037c287818b01a900060328000811f023c0004087810e0002072c34b0001005e00b8000804f009c000404b8096000206fd3ad00010376156800081b3059c00040d7a80a000206ac115000103268128000818b05fc00040c18352000205ec28f000102e646a8000816f0aec000407780ee000204ac095000102c61de8000815f) (ReplayFast.packedGroup 4 0x2601e80070d82036436280010012013c0a04009807a001c36080d90002002c0b286c50012013c1d08d9a801700c405c4009806202e40608007007a1b0406c8001239e086a003c03d005e027c01880010e2a003402380c10026008400480e1001604e425886bf01f6086c003813b027e06b454f83bb26e203440558741001d001e00080210062003400580130e2a027c00480e1027212c410d86bf00f2011c06085810dfa00f4017801702ca032c7a4832d01b2024400d81b3137204143318749099608ac16782510bb2001c00f801c802f33746d280e91a2d002e0068017001200c400680470182160402787150df200f4017809f001602443a48023004a04fc30380330ae21a5c0e985090f8e4ccc5f240338c0e4e4c1ff85430f8e1f243c6928718150096012838115160b3c54b4025809e2b12011c023158a09545c3402384f6008c12a87c9172d008e552816115a1002e04f80e10182013c000816502820abc167800b004615c433f8d1d03da346a011c37716fe095455d400980123e82005c63d16a9002600482cf001a011c0278001043600ec005925304d6009432e8022804b00c40068047002600840048087007a00bc0008f050002086c043809f002219646718ddb1aca378432e84d30b8d00268f5809f045200c438a800d008e)) (q (ReplayFast.packedGroup 3 0x160038005007201dc0368ec51ef6114c7908154800b001c8f5808700fa00142b7806d005a00a2002c007050201f401e821b000a030402d8019029e0bc41678f111a010016001802b008a00140168fdd0051000ea10809f009e016456285430002086c02c8031010613bc07a879d0f42225440c800915760ddc15f8003152e0f540398ae0801300f40188ec51272030437c8172800b02ec002810c800f001c2c78009059e001c00587070159002e003801514f200f48c9800d008e1d5438389388013027c070804f000e00f400082d50de203640a083a10a86348a003c007007a1b0406c8009018e47ac37e81570021) (q (ReplayFast.packedGroup 2 0xc004854305023f2463b4009813e0382002c0070002000c002800900160474063400b80060004003821b01060014004809f007203842a18f6f050202b48028c76801300247d080070436020c04f803920da03842a182811aa631dc0a7802702f90026073809f000e0d7414091dd0a86356c6a6820b1aa5) (ReplayFast.packedGroup 0 0x9e00148b780070002086c0418005013e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30655 : (runProg 6 (evenMask 217) (s30655,get4 s30655 0) p30655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h72 h80 h88 h102 h103 h120 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,Z5060,Z924,Z924⟩,⟨(R u29 Z1564 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7457 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3799,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1117 u24 24),Z5196,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,(R (R Z6779 u16 16) u80 80),Z1828,Z1828⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z441 65),Z4254,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,(R Z5354 u102 102),Z1328,Z1328⟩,⟨(R u8 Z2048 8),Z7001,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨Z585,(R (R Z4700 u60 60) u124 124),Z585,Z585⟩,⟨Z1430,(R Z5533 u102 102),Z1430,Z1430⟩,⟨Z2242,Z7241,Z2242,Z2242⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z5090,Z983,Z983⟩,⟨(R Z1628 u24 24),(R (R Z5866 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2458 u16 16),(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u1 Z207 1),Z3875,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1161,Z5229,Z1161,Z1161⟩,⟨Z1850,(R Z6805 u128 128),Z1850,Z1850⟩,(R u113 Z2603 113)⟩,⟨⟨Z497,Z4326,Z497,Z497⟩,⟨Z1354,Z5397,Z1354,Z1354⟩,⟨Z2152,(R (R Z7069 u16 16) u80 80),Z2152,Z2152⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z613 u80 80),Z4932,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5584 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2272,(R (R Z7305 u16 16) u80 80),Z2272,Z2272⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1016 88),(R Z5118 u102 102),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1729,(R (R Z6295 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u49 Z2505 49),Z7553,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4094,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1193,Z5261,Z1193,Z1193⟩,⟨Z1868,Z6863,Z1868,Z1868⟩,(R u120 Z2666 120)⟩,⟨⟨Z522,(R (R Z4412 u60 60) u124 124),Z522,Z522⟩,⟨Z1383,Z5443,Z1383,Z1383⟩,⟨Z2185,Z7101,Z2185,Z2185⟩,(R Z2995 u124 124)⟩,⟨⟨Z696,Z4974,Z696,Z696⟩,⟨(R u93 Z1489 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1035,Z5155,Z1035,Z1035⟩,⟨Z1800,(R Z6651 u128 128),Z1800,Z1800⟩,⟨(R u113 Z2521 113),Z7741,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4172,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1987 39),(R (R Z6933 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2755 u56 56)⟩,⟨⟨Z559,(R (R Z4542 u60 60) u124 124),Z559,Z559⟩,⟨Z1407,(R Z5479 u102 102),Z1407,Z1407⟩,⟨Z2217,Z7180,Z2217,Z2217⟩,Z3181⟩,⟨⟨(R Z773 u80 80),Z5016,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,Z5067,Z931,Z931⟩,⟨(R u93 Z1582 93),(R Z5797 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7462 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z181,Z3818,Z181,Z181⟩,⟨(R u88 Z1122 88),Z5203,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1832,(R (R Z6784 u16 16) u80 80),Z1832,Z1832⟩,(R u113 Z2557 113)⟩,⟨⟨Z459,Z4262,Z459,Z459⟩,⟨Z1336,(R Z5364 u102 102),Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z7019,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u120 Z2872 120)⟩,⟨⟨(R Z591 u16 16),Z4909,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1441,Z5540,Z1441,Z1441⟩,⟨Z2247,Z7248,Z2247,Z2247⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z988,Z5096,Z988,Z988⟩,⟨(R (R Z1632 u16 16) u24 24),Z6006,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2466,(R (R Z7484 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1169 u24 24),Z5236,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1854,Z6831,Z1854,Z1854⟩,(R u113 Z2613 113)⟩,⟨⟨Z502,Z4350,Z502,Z502⟩,⟨Z1358,(R (R Z5409 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2165,(R (R Z7074 u16 16) u80 80),Z2165,Z2165⟩,Z2946⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4942,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),Z5603,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2279,(R Z7382 u128 128),Z2279,Z2279⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1021 88),Z5127,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1735,(R (R Z6326 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z7582,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z5274 u60 60) u124 124),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6887,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 Z2682 49)⟩,⟨⟨Z542,Z4442,Z542,Z542⟩,⟨Z1388,Z5449,Z1388,Z1388⟩,⟨Z2189,Z7125,Z2189,Z2189⟩,Z2999⟩,⟨⟨(R Z720 u80 80),Z4986,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),Z5658,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,Z6728,Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z7770,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z357 8),Z4192,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1307,(R (R Z5324 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u39 Z1999 39),(R (R Z6938 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R Z2760 u56 56)⟩,⟨⟨Z563,Z4582,Z563,Z563⟩,⟨Z1411,(R (R Z5500 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2222,(R (R Z7194 u16 16) u80 80),Z2222,Z2222⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5720 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2336 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z5073,Z936,Z936⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7466 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z189 u72 72),Z3843,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1132 88),(R Z5213 u102 102),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1836,(R (R Z6788 u16 16) u80 80),Z1836,Z1836⟩,(R u49 Z2577 49)⟩,⟨⟨Z478,(R Z4278 u102 102),Z478,Z478⟩,⟨Z1345,(R Z5373 u102 102),Z1345,Z1345⟩,⟨(R u109 Z2115 109),Z7039,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z599,Z4921,Z599,Z599⟩,⟨Z1450,(R Z5554 u102 102),Z1450,Z1450⟩,⟨Z2257,Z7258,Z2257,Z2257⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,Z5103,Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6043 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7490,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z261 8),Z4050,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1173 u24 24),Z5245,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1859,Z6840,Z1859,Z1859⟩,(R u113 Z2617 113)⟩,⟨⟨Z507,Z4370,Z507,Z507⟩,⟨Z1365,Z5425,Z1365,Z1365⟩,⟨Z2175,(R (R Z7078 u16 16) u80 80),Z2175,Z2175⟩,(R Z2970 u60 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4954,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1475 29),(R Z5618 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2289 u124 124),(R (R Z7402 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3433⟩⟩,⟨⟨⟨Z88,Z3725,Z88,Z88⟩,⟨(R u88 Z1027 88),Z5133,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1759 u102 102),(R (R Z6342 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2513 113),(R Z7622 u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4134,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1937,Z6906,Z1937,Z1937⟩,(R u113 Z2714 113)⟩,⟨⟨Z546,Z4470,Z546,Z546⟩,⟨Z1392,Z5458,Z1392,Z1392⟩,⟨Z2197,Z7131,Z2197,Z2197⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z745 u16 16),Z4992,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5674 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z5176,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,Z6735,Z1820,Z1820⟩,⟨(R u49 Z2529 49),Z7797,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4200,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1315,Z5334,Z1315,Z1315⟩,⟨(R u39 Z2031 39),(R (R Z6942 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u120 Z2773 120)⟩,⟨⟨Z568,(R (R (R Z4612 u60 60) u102 102) u124 124),Z568,Z568⟩,⟨Z1415,(R Z5512 u102 102),Z1415,Z1415⟩,⟨Z2230,(R (R Z7200 u16 16) u80 80),Z2230,Z2230⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5040,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z5083,Z962,Z962⟩,⟨Z1606,(R (R Z5844 u60 60) u124 124),Z1606,Z1606⟩,⟨Z2449,(R (R Z7472 u16 16) u80 80),Z2449,Z2449⟩⟩,⟨⟨(R Z193 u72 72),Z3866,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1137 88),Z5220,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1846,(R (R (R Z6792 u16 16) u80 80) u128 128),Z1846,Z1846⟩,(R u49 Z2588 49)⟩,⟨⟨Z488,Z4314,Z488,Z488⟩,⟨Z1350,(R (R Z5379 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2138,Z7061,Z2138,Z2138⟩,(R u49 Z2902 49)⟩,⟨⟨Z606,Z4925,Z606,Z606⟩,⟨Z1460,(R (R Z5574 u60 60) u124 124),Z1460,Z1460⟩,⟨(R Z2267 u60 60),(R (R Z7294 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1003,Z5110,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6117,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z7516,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z4070,Z281,Z281⟩,⟨(R u88 Z1180 88),Z5253,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1863,Z6849,Z1863,Z1863⟩,(R Z2651 u56 56)⟩,⟨⟨Z511,Z4380,Z511,Z511⟩,⟨Z1374,Z5436,Z1374,Z1374⟩,⟨Z2181,Z7082,Z2181,Z2181⟩,Z2990⟩,⟨⟨(R Z692 u16 16),Z4961,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1484 93),Z5633,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,Z5143,Z1031,Z1031⟩,⟨(R Z1763 u102 102),Z6602,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2517 113),(R Z7722 u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z343,Z4146,Z343,Z343⟩,⟨(R u29 Z1255 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1946,Z6914,Z1946,Z1946⟩,Z2734⟩,⟨⟨Z551,(R Z4518 u102 102),Z551,Z551⟩,⟨Z1396,(R Z5474 u102 102),Z1396,Z1396⟩,⟨Z2211,Z7142,Z2211,Z2211⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z767,Z5000,Z767,Z767⟩,⟨(R u29 Z1506 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7435 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3498⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z1102,Z5185,Z1102,Z1102⟩,⟨Z1824,Z6742,Z1824,Z1824⟩,(R u113 Z2549 113)⟩,⟨⟨(R u1 Z408 1),(R Z4218 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z5347,Z1322,Z1322⟩,⟨(R u39 (R u8 Z2037 8) 39),(R Z6958 u128 128),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,Z2787⟩,⟨⟨Z575,(R (R Z4664 u60 60) u124 124),Z575,Z575⟩,⟨Z1421,(R Z5523 u102 102),Z1421,Z1421⟩,⟨Z2238,Z7218,Z2238,Z2238⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z907,Z5049,Z907,Z907⟩,⟨Z1553,Z5745,Z1553,Z1553⟩,⟨(R u109 Z2362 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3582,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,Z5062,Z926,Z926⟩,⟨(R u29 Z1565 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3800,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1118 u24 24),Z5197,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1829,(R (R Z6780 u16 16) u80 80),Z1829,Z1829⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z446 65),Z4256,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,Z5358,Z1329,Z1329⟩,⟨(R u120 Z2073 120),Z7002,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z587 u16 16),(R (R Z4722 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1437 u60 60),Z5535,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2243,Z7242,Z2243,Z2243⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z5091,Z984,Z984⟩,⟨(R Z1629 u16 16),(R (R Z5970 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2459 u16 16),(R (R Z7479 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1165,Z5230,Z1165,Z1165⟩,⟨Z1851,Z6807,Z1851,Z1851⟩,(R u113 Z2604 113)⟩,⟨⟨Z498,Z4328,Z498,Z498⟩,⟨Z1355,(R (R Z5400 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2156,(R (R Z7071 u16 16) u80 80),Z2156,Z2156⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z614 u80 80),(R (R Z4934 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1465 u124 124),Z5593,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2273,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2273,Z2273⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,Z5121,Z1017,Z1017⟩,⟨Z1730,(R (R Z6306 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u113 Z2506 113),Z7562,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4110 u60 60) u124 124),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u88 Z1228 88),Z5263,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1869,Z6871,Z1869,Z1869⟩,(R u120 Z2667 120)⟩,⟨⟨Z531,Z4422,Z531,Z531⟩,⟨Z1384,(R Z5445 u102 102),Z1384,Z1384⟩,⟨Z2186,Z7104,Z2186,Z2186⟩,(R Z2996 u124 124)⟩,⟨⟨Z714,(R (R Z4976 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1490 93),Z5645,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1039,(R Z5158 u102 102),Z1039,Z1039⟩,⟨(R Z1812 u103 103),(R (R Z6716 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,Z7742,Z2522,Z2522⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4178 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R Z5318 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1989 39),(R (R Z6935 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z2756 u56 56)⟩,⟨⟨Z560,(R (R Z4544 u60 60) u124 124),Z560,Z560⟩,⟨Z1408,(R (R Z5491 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2218,(R (R Z7188 u16 16) u80 80),Z2218,Z2218⟩,Z3182⟩,⟨⟨(R Z774 u80 80),(R (R Z5018 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,Z5068,Z932,Z932⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2409 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z182,Z3823,Z182,Z182⟩,⟨(R u88 Z1124 88),(R (R Z5205 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1833,(R (R Z6785 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2558 113)⟩,⟨⟨Z471,Z4266,Z471,Z471⟩,⟨Z1341,Z5368,Z1341,Z1341⟩,⟨(R u45 Z2089 45),(R Z7021 u128 128),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨Z593,Z4916,Z593,Z593⟩,⟨Z1442,(R (R Z5548 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2249,Z7249,Z2249,Z2249⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z5097,Z989,Z989⟩,⟨(R u88 Z1637 88),Z6033,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2472,(R (R (R Z7485 u16 16) u80 80) u128 128),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1170 u24 24),(R Z5238 u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1855,Z6833,Z1855,Z1855⟩,(R u113 Z2614 113)⟩,⟨⟨Z503,Z4352,Z503,Z503⟩,⟨Z1359,Z5410,Z1359,Z1359⟩,⟨Z2166,(R (R Z7075 u16 16) u80 80),Z2166,Z2166⟩,Z2953⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4947,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2281,(R (R Z7398 u16 16) u80 80),Z2281,Z2281⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1022 88),(R Z5129 u102 102),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1736,(R (R Z6330 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2510 113),(R Z7587 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4124,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z5278 u102 102),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6890,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R u49 Z2688 49)⟩,⟨⟨Z543,Z4450,Z543,Z543⟩,⟨Z1389,(R (R Z5451 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2191,Z7128,Z2191,Z2191⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z721 u80 80),(R (R Z4988 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5660 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2313 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R Z5163 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),Z6732,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),Z7776,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z360 8),Z4194,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1309,Z5325,Z1309,Z1309⟩,⟨(R u39 Z2001 39),(R (R Z6939 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u120 Z2762 120)⟩,⟨⟨Z564,(R Z4594 u102 102),Z564,Z564⟩,⟨Z1412,Z5501,Z1412,Z1412⟩,⟨Z2223,(R (R Z7195 u16 16) u80 80),Z2223,Z2223⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5027 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),(R (R Z7445 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z5077,Z941,Z941⟩,⟨(R u93 Z1593 93),(R Z5809 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3847,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1133 88),Z5216,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1837,(R (R Z6789 u16 16) u80 80),Z1837,Z1837⟩,(R u49 Z2578 49)⟩,⟨⟨Z481,(R Z4280 u102 102),Z481,Z481⟩,⟨Z1347,Z5375,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z7050,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨Z600,Z4922,Z600,Z600⟩,⟨Z1451,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1451,Z1451⟩,⟨Z2260,Z7272,Z2260,Z2260⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,Z5104,Z997,Z997⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6105,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7492,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z262 8),Z4056,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u88 Z1175 88),Z5247,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1860,Z6841,Z1860,Z1860⟩,Z2628⟩,⟨⟨Z508,Z4374,Z508,Z508⟩,⟨Z1368,Z5426,Z1368,Z1368⟩,⟨Z2176,(R (R Z7079 u16 16) u80 80),Z2176,Z2176⟩,Z2978⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4955,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),(R Z5620 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2291 u124 124),(R (R Z7403 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1028 88),(R (R Z5135 u60 60) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1760 u102 102),(R (R Z6343 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2514 113),Z7689,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4136,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z5283 u102 102),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1940,Z6907,Z1940,Z1940⟩,(R u113 Z2719 113)⟩,⟨⟨Z547,Z4496,Z547,Z547⟩,⟨Z1393,Z5459,Z1393,Z1393⟩,⟨Z2198,Z7137,Z2198,Z2198⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z746 u16 16),(R Z4993 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5675 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,(R (R Z5180 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1821,Z6737,Z1821,Z1821⟩,⟨(R u49 Z2530 49),(R Z7802 u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4202,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1316,Z5335,Z1316,Z1316⟩,⟨(R u39 Z2032 39),(R (R Z6943 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u120 Z2775 120)⟩,⟨⟨Z569,(R Z4614 u102 102),Z569,Z569⟩,⟨Z1416,Z5516,Z1416,Z1416⟩,⟨Z2235,Z7205,Z2235,Z2235⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z894,(R (R Z5044 u60 60) u124 124),Z894,Z894⟩,⟨(R u93 Z1535 93),Z5736,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R (R Z5085 u60 60) u124 124),Z967,Z967⟩,⟨Z1613,(R (R Z5850 u60 60) u124 124),Z1613,Z1613⟩,⟨Z2452,(R (R (R Z7473 u16 16) u80 80) u128 128),Z2452,Z2452⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1140,Z5223,Z1140,Z1140⟩,⟨Z1847,Z6793,Z1847,Z1847⟩,(R u49 Z2590 49)⟩,⟨⟨Z491,Z4316,Z491,Z491⟩,⟨Z1351,(R Z5383 u102 102),Z1351,Z1351⟩,⟨Z2144,Z7062,Z2144,Z2144⟩,Z2916⟩,⟨⟨Z607,(R Z4928 u102 102),Z607,Z607⟩,⟨(R Z1461 u124 124),Z5575,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2268 u60 60),(R (R Z7296 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,(R (R Z5112 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6234 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),Z7518,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z290,Z4074,Z290,Z290⟩,⟨(R u88 Z1181 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1864,Z6850,Z1864,Z1864⟩,(R Z2652 u60 60)⟩,⟨⟨Z512,(R Z4386 u102 102),Z512,Z512⟩,⟨Z1377,Z5438,Z1377,Z1377⟩,⟨Z2182,Z7089,Z2182,Z2182⟩,Z2991⟩,⟨⟨(R Z693 u16 16),(R (R Z4963 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1032 88),(R (R Z5145 u60 60) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1765,Z6606,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z7733,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4154 u102 102),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1261 29),Z5301,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1948,(R (R Z6917 u16 16) u80 80),Z1948,Z1948⟩,Z2744⟩,⟨⟨Z555,(R Z4520 u102 102),Z555,Z555⟩,⟨Z1402,(R Z5475 u102 102),Z1402,Z1402⟩,⟨Z2212,Z7146,Z2212,Z2212⟩,Z3158⟩,⟨⟨Z768,(R Z5003 u102 102),Z768,Z768⟩,⟨(R u29 Z1507 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R (R Z7436 u16 16) u80 80),Z2329,Z2329⟩,Z3500⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3794,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1113,(R (R Z5190 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1825,Z6756,Z1825,Z1825⟩,(R u113 Z2550 113)⟩,⟨⟨Z429,Z4236,Z429,Z429⟩,⟨Z1323,(R (R Z5349 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6982,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z579,(R (R Z4682 u60 60) u124 124),Z579,Z579⟩,⟨Z1424,Z5526,Z1424,Z1424⟩,⟨Z2239,Z7238,Z2239,Z2239⟩,Z3280⟩,⟨⟨Z908,(R (R Z5054 u60 60) u124 124),Z908,Z908⟩,⟨(R u29 Z1554 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3585,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,(R Z5064 u102 102),Z927,Z927⟩,⟨(R u29 Z1567 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7459 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3811,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1119 u24 24),Z5198,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1830,(R (R Z6782 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z447 65),Z4258,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R (R Z5360 u60 60) u124 124),Z1330,Z1330⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z7009,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,(R u120 Z2869 120)⟩,⟨⟨(R Z588 u16 16),(R (R Z4724 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1439 u60 60),Z5537,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2244,Z7243,Z2244,Z2244⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,(R Z5093 u102 102),Z985,Z985⟩,⟨(R (R Z1630 u16 16) u24 24),Z5998,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R Z2460 u16 16),(R (R Z7480 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3877,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1166,(R (R Z5232 u60 60) u124 124),Z1166,Z1166⟩,⟨Z1852,Z6812,Z1852,Z1852⟩,(R u113 Z2605 113)⟩,⟨⟨Z499,(R Z4334 u102 102),Z499,Z499⟩,⟨Z1356,Z5403,Z1356,Z1356⟩,⟨Z2158,(R (R Z7072 u16 16) u80 80),Z2158,Z2158⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z616 u80 80),Z4935,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2275,Z7345,Z2275,Z2275⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z5122,Z1018,Z1018⟩,⟨Z1733,(R (R Z6310 u16 16) u80 80),Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z7578,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4112 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u88 Z1229 88),(R (R Z5265 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1870,(R Z6873 u128 128),Z1870,Z1870⟩,(R u120 Z2673 120)⟩,⟨⟨Z536,Z4426,Z536,Z536⟩,⟨Z1385,Z5447,Z1385,Z1385⟩,⟨Z2187,Z7120,Z2187,Z2187⟩,Z2997⟩,⟨⟨(R Z718 u80 80),Z4980,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R Z5159 u102 102),Z1042,Z1042⟩,⟨(R Z1813 u103 103),Z6717,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2523 49),Z7748,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4180 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),Z5321,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),(R (R Z6936 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2757 u56 56)⟩,⟨⟨Z561,(R (R Z4578 u60 60) u124 124),Z561,Z561⟩,⟨Z1409,(R (R Z5496 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2219,(R (R Z7191 u16 16) u80 80),Z2219,Z2219⟩,Z3183⟩,⟨⟨Z776,(R Z5022 u102 102),Z776,Z776⟩,⟨(R u93 Z1528 93),(R Z5718 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,(R (R Z5070 u60 60) u124 124),Z933,Z933⟩,⟨(R u93 Z1590 93),(R Z5800 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7464 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z187,Z3830,Z187,Z187⟩,⟨(R u88 Z1125 88),Z5206,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1834,(R (R Z6786 u16 16) u80 80),Z1834,Z1834⟩,Z2575⟩,⟨⟨Z472,Z4270,Z472,Z472⟩,⟨Z1343,(R (R Z5370 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u45 Z2090 45),Z7024,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨Z594,(R (R Z4918 u60 60) u124 124),Z594,Z594⟩,⟨Z1445,(R Z5552 u102 102),Z1445,Z1445⟩,⟨Z2253,Z7250,Z2253,Z2253⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,(R (R Z5099 u60 60) u124 124),Z991,Z991⟩,⟨(R u88 Z1643 88),Z6035,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2482 u128 128),(R (R Z7486 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z244,Z3888,Z244,Z244⟩,⟨(R Z1171 u24 24),Z5242,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1856,(R Z6838 u128 128),Z1856,Z1856⟩,(R u113 Z2615 113)⟩,⟨⟨Z504,(R (R Z4358 u60 60) u124 124),Z504,Z504⟩,⟨Z1360,(R (R Z5415 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2173,(R (R Z7076 u16 16) u80 80),Z2173,Z2173⟩,Z2956⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4949 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1473 29),Z5606,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2283,(R (R Z7400 u16 16) u80 80),Z2283,Z2283⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5131,Z1023,Z1023⟩,⟨Z1752,(R (R Z6338 u16 16) u80 80),Z1752,Z1752⟩,⟨(R u113 Z2511 113),Z7598,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4126,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u88 Z1238 88),(R Z5279 u102 102),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1931,Z6893,Z1931,Z1931⟩,(R u113 Z2708 113)⟩,⟨⟨Z544,(R (R Z4458 u60 60) u124 124),Z544,Z544⟩,⟨Z1390,(R Z5455 u102 102),Z1390,Z1390⟩,⟨Z2193,Z7129,Z2193,Z2193⟩,(R u127 Z3038 127)⟩,⟨⟨Z722,Z4989,Z722,Z722⟩,⟨Z1500,(R (R Z5669 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z5173,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R (R Z6733 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2527 49),Z7779,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4196,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1310,Z5329,Z1310,Z1310⟩,⟨(R u39 Z2002 39),(R (R Z6940 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u120 Z2764 120)⟩,⟨⟨Z565,(R Z4596 u102 102),Z565,Z565⟩,⟨Z1413,(R (R Z5506 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2224,(R (R Z7196 u16 16) u80 80),Z2224,Z2224⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5037,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5723 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z959,(R Z5079 u102 102),Z959,Z959⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7468 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z191,Z3854,Z191,Z191⟩,⟨(R u88 Z1134 88),Z5217,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1838,(R (R Z6790 u16 16) u80 80),Z1838,Z1838⟩,(R u49 Z2579 49)⟩,⟨⟨Z483,Z4294,Z483,Z483⟩,⟨Z1348,Z5376,Z1348,Z1348⟩,⟨Z2133,(R (R Z7053 u16 16) u80 80),Z2133,Z2133⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z601,Z4923,Z601,Z601⟩,⟨Z1453,(R Z5557 u102 102),Z1453,Z1453⟩,⟨(R Z2265 u60 60),Z7273,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,(R Z5106 u102 102),Z998,Z998⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2486 u80 80) u128 128),Z7495,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z263 8),Z4062,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u88 Z1177 88),(R Z5249 u102 102),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1861,Z6842,Z1861,Z1861⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z509,Z4376,Z509,Z509⟩,⟨Z1369,(R (R Z5428 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2177,(R (R Z7080 u16 16) u80 80),Z2177,Z2177⟩,Z2979⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4957 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2292 u124 124),(R (R Z7404 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1029,(R Z5139 u102 102),Z1029,Z1029⟩,⟨(R Z1761 u102 102),(R (R (R Z6345 u16 16) u80 80) u128 128),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2515 113),Z7692,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4138,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5295 u60 60) u124 124),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1943,Z6908,Z1943,Z1943⟩,(R u113 Z2720 113)⟩,⟨⟨Z548,(R (R Z4502 u60 60) u124 124),Z548,Z548⟩,⟨Z1394,(R (R Z5461 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2199,Z7138,Z2199,Z2199⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z747 u16 16),Z4997,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5181,Z1095,Z1095⟩,⟨Z1822,Z6738,Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z7805,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4206,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1318,(R (R Z5337 u60 60) u124 124),Z1318,Z1318⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R Z6944 u16 16) u80 80),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,Z2778⟩,⟨⟨Z573,(R Z4616 u102 102),Z573,Z573⟩,⟨Z1418,(R (R Z5518 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2236,Z7208,Z2236,Z2236⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z901,Z5045,Z901,Z901⟩,⟨(R u93 Z1536 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,Z5086,Z970,Z970⟩,⟨Z1619,(R (R Z5854 u60 60) u124 124),Z1619,Z1619⟩,⟨Z2456,(R (R Z7474 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,Z5224,Z1146,Z1146⟩,⟨Z1848,Z6795,Z1848,Z1848⟩,(R u49 Z2591 49)⟩,⟨⟨Z492,Z4318,Z492,Z492⟩,⟨Z1352,(R Z5385 u102 102),Z1352,Z1352⟩,⟨Z2150,(R Z7067 u128 128),Z2150,Z2150⟩,(R u113 Z2921 113)⟩,⟨⟨Z611,Z4930,Z611,Z611⟩,⟨(R Z1462 u124 124),(R (R Z5578 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2269,(R (R Z7298 u16 16) u80 80),Z2269,Z2269⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5113,Z1005,Z1005⟩,⟨Z1712,(R (R Z6293 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R Z7521 u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4078,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 Z1184 88),Z5256,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1865,Z6856,Z1865,Z1865⟩,(R (R Z2653 u56 56) u60 60)⟩,⟨⟨Z518,Z4400,Z518,Z518⟩,⟨Z1381,(R (R Z5440 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2183,Z7092,Z2183,Z2183⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z694 u16 16),Z4964,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),Z5636,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1033 88),Z5146,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u39 Z1770 39),Z6630,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2519 113),Z7734,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4162,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1983 39),Z6921,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2753⟩,⟨⟨Z556,Z4526,Z556,Z556⟩,⟨Z1403,(R Z5476 u102 102),Z1403,Z1403⟩,⟨Z2213,(R Z7151 u128 128),Z2213,Z2213⟩,Z3169⟩,⟨⟨(R Z771 u80 80),Z5007,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),(R (R Z7437 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3795,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1114,Z5193,Z1114,Z1114⟩,⟨Z1826,(R (R Z6764 u16 16) u80 80),Z1826,Z1826⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4242 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1325,Z5352,Z1325,Z1325⟩,⟨(R u8 Z2043 8),Z6984,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z580,(R (R Z4684 u60 60) u124 124),Z580,Z580⟩,⟨Z1425,Z5527,Z1425,Z1425⟩,⟨Z2240,Z7239,Z2240,Z2240⟩,(R (R (R Z3285 u56 56) u60 60) u63 63)⟩,⟨⟨Z920,Z5058,Z920,Z920⟩,⟨(R u29 Z1555 29),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R (R Z7455 u16 16) u80 80),Z2382,Z2382⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,Z5066,Z930,Z930⟩,⟨(R u93 Z1580 93),(R Z5796 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z165,Z3813,Z165,Z165⟩,⟨(R Z1121 u24 24),(R Z5199 u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1831,(R (R Z6783 u16 16) u80 80),Z1831,Z1831⟩,(R u113 Z2556 113)⟩,⟨⟨Z455,Z4260,Z455,Z455⟩,⟨Z1335,Z5363,Z1335,Z1335⟩,⟨Z2083,(R Z7015 u128 128),Z2083,Z2083⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨(R Z590 u16 16),Z4904,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1440,(R (R Z5539 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2246,Z7245,Z2246,Z2246⟩,Z3320⟩⟩,⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨Z986,Z5095,Z986,Z986⟩,⟨(R (R Z1631 u16 16) u24 24),Z6002,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2461 u16 16),(R (R Z7481 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5233,Z1167,Z1167⟩,⟨Z1853,(R Z6817 u128 128),Z1853,Z1853⟩,(R u113 Z2612 113)⟩,⟨⟨Z501,Z4346,Z501,Z501⟩,⟨Z1357,(R (R Z5405 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2159,(R (R Z7073 u16 16) u80 80),Z2159,Z2159⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z617 u80 80),Z4937,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5599 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2277,Z7363,Z2277,Z2277⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1020 88),(R (R Z5124 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1734,(R (R Z6314 u16 16) u80 80),Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z7580,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4114,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5266,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1871,(R (R Z6886 u16 16) u80 80),Z1871,Z1871⟩,(R Z2678 u124 124)⟩,⟨⟨Z539,(R Z4434 u102 102),Z539,Z539⟩,⟨Z1386,Z5448,Z1386,Z1386⟩,⟨Z2188,Z7122,Z2188,Z2188⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z719 u80 80),(R Z4982 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5654 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R Z5160 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1814 u103 103),Z6720,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2524 49),Z7769,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4190,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1304,Z5322,Z1304,Z1304⟩,⟨(R u39 Z1998 39),(R (R Z6937 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z2758 u56 56)⟩,⟨⟨Z562,(R (R Z4580 u60 60) u124 124),Z562,Z562⟩,⟨Z1410,Z5497,Z1410,Z1410⟩,⟨Z2220,(R (R Z7192 u16 16) u80 80),Z2220,Z2220⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5023 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),(R Z5719 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z5071,Z934,Z934⟩,⟨(R u93 Z1591 93),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3841,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1131,Z5211,Z1131,Z1131⟩,⟨Z1835,(R (R Z6787 u16 16) u80 80),Z1835,Z1835⟩,(R u49 Z2576 49)⟩,⟨⟨Z475,Z4275,Z475,Z475⟩,⟨Z1344,Z5371,Z1344,Z1344⟩,⟨(R u109 Z2110 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z595,Z4919,Z595,Z595⟩,⟨Z1447,(R Z5553 u102 102),Z1447,Z1447⟩,⟨Z2255,Z7257,Z2255,Z2255⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,Z5100,Z992,Z992⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6042 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2483 u80 80),(R (R (R Z7488 u16 16) u80 80) u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z247,Z3890,Z247,Z247⟩,⟨(R Z1172 u24 24),(R (R Z5244 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1857,Z6839,Z1857,Z1857⟩,(R u113 Z2616 113)⟩,⟨⟨Z506,(R (R Z4360 u60 60) u124 124),Z506,Z506⟩,⟨Z1362,Z5420,Z1362,Z1362⟩,⟨Z2174,(R (R Z7077 u16 16) u80 80),Z2174,Z2174⟩,Z2965⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4953,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2286,(R (R Z7401 u16 16) u80 80),Z2286,Z2286⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1026 88),Z5132,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1753,(R (R Z6341 u16 16) u80 80),Z1753,Z1753⟩,⟨(R u113 Z2512 113),Z7599,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4130,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z5280 u102 102),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1936,(R (R Z6902 u16 16) u80 80),Z1936,Z1936⟩,(R u113 Z2713 113)⟩,⟨⟨Z545,(R (R Z4460 u60 60) u124 124),Z545,Z545⟩,⟨Z1391,Z5457,Z1391,Z1391⟩,⟨Z2196,Z7130,Z2196,Z2196⟩,(R u127 Z3042 127)⟩,⟨⟨Z724,Z4991,Z724,Z724⟩,⟨(R u29 Z1501 29),(R Z5673 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z6734,Z1819,Z1819⟩,⟨(R u49 Z2528 49),Z7784,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4198,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1311,Z5333,Z1311,Z1311⟩,⟨Z2030,(R (R Z6941 u16 16) u80 80),Z2030,Z2030⟩,(R u120 Z2771 120)⟩,⟨⟨Z567,(R (R (R Z4610 u60 60) u102 102) u124 124),Z567,Z567⟩,⟨Z1414,Z5510,Z1414,Z1414⟩,⟨Z2225,(R (R Z7199 u16 16) u80 80),Z2225,Z2225⟩,(R Z3209 u125 125)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5039 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5733,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2339 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z5082,Z960,Z960⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5840 u60 60) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2435,(R (R Z7471 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z192 u72 72),Z3861,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1135 88),(R (R Z5219 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1845,(R (R Z6791 u16 16) u80 80),Z1845,Z1845⟩,(R u49 Z2586 49)⟩,⟨⟨Z486,(R (R Z4302 u60 60) u124 124),Z486,Z486⟩,⟨Z1349,Z5377,Z1349,Z1349⟩,⟨Z2136,Z7057,Z2136,Z2136⟩,Z2893⟩,⟨⟨Z605,Z4924,Z605,Z605⟩,⟨Z1456,(R (R Z5569 u60 60) u124 124),Z1456,Z1456⟩,⟨(R Z2266 u60 60),(R (R Z7293 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z5109,Z999,Z999⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6111 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z7500 u128 128),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z267,Z4068,Z267,Z267⟩,⟨(R u88 Z1179 88),Z5252,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1862,Z6848,Z1862,Z1862⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨Z510,Z4378,Z510,Z510⟩,⟨Z1370,Z5432,Z1370,Z1370⟩,⟨Z2178,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2178,Z2178⟩,Z2989⟩,⟨⟨Z671,Z4960,Z671,Z671⟩,⟨(R u29 Z1483 29),(R Z5623 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2293 u124 124),(R (R Z7405 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3730,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,Z5141,Z1030,Z1030⟩,⟨Z1762,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z7707,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z340,Z4142,Z340,Z340⟩,⟨Z1254,Z5296,Z1254,Z1254⟩,⟨Z1945,Z6910,Z1945,Z1945⟩,(R Z2731 u125 125)⟩,⟨⟨Z550,(R (R Z4504 u60 60) u124 124),Z550,Z550⟩,⟨Z1395,(R (R Z5470 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2210,Z7139,Z2210,Z2210⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z748 u16 16),(R (R Z4999 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5678 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1101,(R (R Z5184 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1823,Z6740,Z1823,Z1823⟩,(R u49 Z2532 49)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4212,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1321,(R Z5343 u102 102),Z1321,Z1321⟩,⟨(R u39 Z2035 39),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R Z2785 u102 102)⟩,⟨⟨Z574,(R (R Z4662 u60 60) u124 124),Z574,Z574⟩,⟨Z1419,Z5521,Z1419,Z1419⟩,⟨Z2237,Z7209,Z2237,Z2237⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z906,(R (R Z5048 u60 60) u124 124),Z906,Z906⟩,⟨Z1552,(R (R Z5744 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u109 Z2361 109),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z5089,Z979,Z979⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5860 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2457 u16 16),(R (R Z7477 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,(R Z5226 u102 102),Z1148,Z1148⟩,⟨Z1849,Z6800,Z1849,Z1849⟩,(R u113 Z2602 113)⟩,⟨⟨Z496,Z4322,Z496,Z496⟩,⟨Z1353,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1353,Z1353⟩,⟨Z2151,(R (R Z7068 u16 16) u80 80),Z2151,Z2151⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z612 u80 80),Z4931,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1463 u124 124),Z5579,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2270,(R (R Z7300 u16 16) u80 80),Z2270,Z2270⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z5115,Z1009,Z1009⟩,⟨Z1723,(R (R Z6294 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u49 Z2499 49),Z7527,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4086 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1190,(R Z5259 u102 102),Z1190,Z1190⟩,⟨Z1867,Z6857,Z1867,Z1867⟩,(R (R Z2654 u56 56) u60 60)⟩,⟨⟨Z519,(R (R Z4410 u60 60) u124 124),Z519,Z519⟩,⟨Z1382,Z5441,Z1382,Z1382⟩,⟨Z2184,Z7099,Z2184,Z2184⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z695 u16 16),Z4973,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2300 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1034 88),(R (R Z5154 u60 60) u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1789,(R Z6649 u128 128),Z1789,Z1789⟩,⟨(R u113 Z2520 113),Z7735,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4170,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z5305,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1984 39),(R (R Z6932 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2754⟩,⟨⟨Z557,Z4534,Z557,Z557⟩,⟨Z1406,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1406,Z1406⟩,⟨Z2214,Z7152,Z2214,Z2214⟩,Z3171⟩,⟨⟨(R Z772 u80 80),(R (R Z5009 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1509 29),Z5700,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3797,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1116 u24 24),Z5194,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1827,Z6771,Z1827,Z1827⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z4244 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5353,Z1327,Z1327⟩,⟨(R u8 Z2045 8),Z6987,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z581,(R (R Z4698 u60 60) u124 124),Z581,Z581⟩,⟨Z1427,(R (R Z5529 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2241,Z7240,Z2241,Z2241⟩,(R (R (R Z3289 u56 56) u60 60) u63 63)⟩,⟨⟨Z923,Z5059,Z923,Z923⟩,⟨(R u29 Z1556 29),Z5769,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),(R (R Z7456 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30655 ok30655)
