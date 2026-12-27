import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s21303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080973869248479299) (lf 57349) (lf 57349)) (node (lf 93091568025198314593222676) (lf 1130522266074546232) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16711885001) (lf 66528305946681)) (node (node (lf 11342520455) (lf 116559910174766) (lf 11342520455) (lf 11342520455)) (node (lf 1466539) (lf 82472901722126) (lf 1466539) (lf 1466539)) (lf 1925283) (lf 3359007)) (node (node (lf 30238650327059) (lf 136350717116446) (lf 30238650327059) (lf 30238650327059)) (lf 57729259987013) (lf 9150666052579048063176) (lf 3473761)) (node (node (lf 1044936279962468516) (lf 1130512367248523272) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 7449747471) (lf 16443662547) (lf 13422362691))) (node (node (node (lf 1597587) (lf 138549404860512) (lf 1597587) (lf 1597587)) (node (lf 31339772796951) (lf 13154345028) (lf 31339772796951) (lf 31339772796951)) (lf 2056403) (lf 1121531563521802424)) (node (node (lf 13758472331) (lf 12214337590) (lf 13758472331) (lf 13758472331)) (node (lf 1564735) (lf 107763145932836) (lf 1564735) (lf 1564735)) (lf 1876133) (lf 3326247)) (node (node (lf 1351843) (lf 1080963977402253366) (lf 1351843) (lf 1351843)) (lf 57729796874249) (lf 16175112365) (lf 3506547)) (node (node (lf 3020251149) (lf 1130531059214909452) (lf 3020251149) (lf 3020251149)) (lf 131955422757064) (lf 139104933028069) (lf 16912449571))) (node (node (node (lf 11074117765) (lf 16643981342) (lf 11074117765) (lf 11074117765)) (node (lf 9076626847213796245654) (lf 1130534362850115672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 794719) (lf 1711436586065559612)) (node (node (lf 25840603750407) (lf 17046683712) (lf 25840603750407) (lf 25840603750407)) (node (lf 1597507) (lf 8560226100085774745656) (lf 1597507) (lf 1597507)) (lf 16577798375) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 8855256906177794457646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 119310502109321) (lf 8523735147) (lf 3506557)) (node (node (lf 1071961176664260774) (lf 1130494775867523092) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 102762974726248130400632852) (lf 69827109511283) (lf 100066833752118))) (node (node (node (lf 9597689991) (lf 95669054717996) (lf 9597689991) (lf 9597689991)) (node (lf 136351858475176) (lf 81372987424776) (lf 136351858475176) (lf 136351858475176)) (lf 942183) (lf 3416479)) (node (node (lf 114358739894408) (lf 136353669906516) (lf 114358739894408) (lf 114358739894408)) (node (lf 97926681115943859833552900) (lf 114362497499206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13282196226605860044900) (lf 3375437)) (node (node (lf 127005875298439) (lf 1117002666804314176) (lf 127005875298439) (lf 127005875298439)) (lf 1679437) (lf 1974385) (lf 11543085091)) (node (node (lf 12282405043) (lf 1130538756467507222) (lf 12282405043) (lf 12282405043)) (lf 16577716423) (lf 17114783987) (lf 819754099167117364)))) (node (node (node (node (lf 155659) (lf 112156629106755) (lf 155659) (lf 155659)) (node (lf 101716973625493) (lf 1130538758749208632) (lf 101716973625493) (lf 101716973625493)) (lf 761931) (lf 136905775554793)) (node (node (lf 900812293645844612) (lf 138550143057966) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362575925) (lf 118756785979406) (lf 4362575925) (lf 4362575925)) (lf 7852597349) (lf 3490079)) (node (node (lf 12282159239) (lf 819750800967778350) (lf 12282159239) (lf 12282159239)) (lf 44535120453641) (lf 9150666052578913616040) (lf 3309923)) (node (node (lf 1044936279962452104) (lf 1130534357481406472) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 12322920488879407054862) (lf 2007157) (lf 13691805772))) (node (node (node (lf 1409359877) (lf 1144046255204073539) (lf 1409359877) (lf 1409359877)) (node (lf 65424633159703) (lf 1130531063107223622) (lf 65424633159703) (lf 65424633159703)) (lf 6510321749) (lf 1024123)) (node (node (lf 11610988677) (lf 12214599734) (lf 11610988677) (lf 11610988677)) (node (lf 8523358271) (lf 101166210285606) (lf 8523358271) (lf 8523358271)) (lf 1892455) (lf 3195187)) (node (node (lf 1351717) (lf 954873083440300104) (lf 1351717) (lf 1351717)) (lf 128106595147973) (lf 16980418765) (lf 3162487)) (node (node (lf 1433647) (lf 16845471756) (lf 1433647) (lf 1433647)) (lf 1745107) (lf 136905641205941) (lf 17046986878))) (node (node (node (lf 13221798021) (lf 11678318638) (lf 13221798021) (lf 13221798021)) (node (lf 35737953558581) (lf 1130534363923857512) (lf 35737953558581) (lf 35737953558581)) (lf 778271) (lf 14093884496544902398014)) (node (node (lf 11745222795) (lf 131954818023496) (lf 11745222795) (lf 11745222795)) (node (lf 680003) (lf 127555697705016) (lf 680003) (lf 680003)) (lf 16040911047) (lf 3506497)) (node (node (lf 10846928735012479320070) (lf 9298077843139431333934) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 128107132035209) (lf 132507192090799) (lf 3408255)) (node (node (lf 8781505959233624260750) (lf 1130531059751780372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134704738771093) (lf 66528440279095) (lf 810742501865848876))) (node (node (node (lf 10134610055) (lf 112161729380396) (lf 10134610055) (lf 10134610055)) (node (lf 516147) (lf 101164197019656) (lf 516147) (lf 516147)) (lf 106994141370981130044981282) (lf 3178761)) (node (node (lf 10134659219) (lf 16643981408) (lf 10134659219) (lf 10134659219)) (node (lf 8412634141899923931268) (lf 8560262142076933308496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282196226605860028488) (lf 3359055)) (node (node (lf 8486322021408760414342) (lf 1144050653250650176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 114912724082885) (lf 7584161873) (lf 11678277678)) (node (node (lf 16308953267) (lf 1130511269750145062) (lf 16308953267) (lf 16308953267)) (lf 999917878626533526) (lf 17114783927) (lf 1116991674574110772)))) (node (node (node (node (lf 1335429) (lf 1117004865827602499) (lf 1335429) (lf 1335429)) (node (lf 134702322458773) (lf 1130517868833275972) (lf 134702322458773) (lf 134702322458773)) (lf 104576584825608356753915930) (lf 136905775456441)) (node (node (lf 909820592747806859) (lf 109963242962996) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8389107765) (lf 118757188632596) (lf 8389107765) (lf 8389107765)) (lf 7852564517) (lf 3260709)) (node (node (lf 120958896734348) (lf 1080959579355742254) (lf 120958896734348) (lf 120958896734348)) (lf 48933703852101) (lf 16980517099) (lf 3260777)) (node (node (lf 90068884478223274941366282) (lf 9127813128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7583965261) (lf 66528305913909) (lf 1335392))) (node (node (node (lf 2483134469) (lf 12080021534) (lf 2483134469) (lf 2483134469)) (node (lf 101717107859607) (lf 16845946950) (lf 101717107859607) (lf 101717107859607)) (lf 8389369941) (lf 2072827)) (node (node (lf 13758734477) (lf 139650191573046) (lf 13758734477) (lf 13758734477)) (node (lf 4228243487) (lf 114360350015526) (lf 4228243487) (lf 4228243487)) (lf 7047274535) (lf 3408183)) (node (node (lf 10773348923200854310916) (lf 1144024267790205000) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 114912455614601) (lf 1135039063198040268) (lf 3424633)) (node (node (lf 3154436111) (lf 1130511268139532302) (lf 3154436111) (lf 3154436111)) (lf 1728659) (lf 139104664330421) (lf 100066497314846))) (node (node (node (lf 2617319431) (lf 13423149128) (lf 2617319431) (lf 2617319431)) (node (lf 1405189058262908980) (lf 1130537662861443182) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 12986944728738600517712) (lf 1148555360443547838)) (node (node (lf 14026924173) (lf 116561923440716) (lf 14026924173) (lf 14026924173)) (node (lf 1728707) (lf 7969885260326791331908) (lf 1728707) (lf 1728707)) (lf 15503777959) (lf 3195205)) (node (node (lf 100617059377319) (lf 8855337974269622157364) (lf 100617059377319) (lf 100617059377319)) (lf 8560262142083443769480) (lf 140203773485231) (lf 1597475)) (node (node (lf 7583834157) (lf 1130494776001740822) (lf 7583834157) (lf 7583834157)) (lf 8117540287063797563540) (lf 16712130803) (lf 1080958479508570156))) (node (node (node (lf 13355901063) (lf 136350985551916) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558540946620442) (lf 118756383326216) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1876163) (lf 3326217)) (node (node (lf 10182981059645083369476) (lf 138554572243056) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12027736542807803314182) (lf 130855843250256) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 128108608430249) (lf 3277145)) (node (node (lf 101716168335497) (lf 9298239987019668127816) (lf 101716168335497) (lf 101716168335497)) (lf 121510062301381) (lf 132507192074449) (lf 12215148598)) (node (node (lf 64325255864371) (lf 1130531060959739942) (lf 64325255864371) (lf 64325255864371)) (lf 1108007568218308758) (lf 66528440393833) (lf 131952334995520)))) (node (node (node (node (lf 1597575) (lf 116554675683395) (lf 1597575) (lf 1597575)) (node (lf 9002839869819446395028) (lf 1130534361507938372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827027) (lf 136905641107641)) (node (node (lf 1207006482449645572) (lf 131953475846196) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16980091061) (lf 108861718052886) (lf 16980091061) (lf 16980091061)) (lf 15638241477) (lf 3211559)) (node (node (lf 303139) (lf 954862088324022324) (lf 303139) (lf 303139)) (lf 48933166948361) (lf 16980467885) (lf 3285391)) (node (node (lf 11745452171) (lf 1130504670935449612) (lf 11745452171) (lf 11745452171)) (lf 132505178579145) (lf 136905641320661) (lf 16107724912))) (node (node (node (lf 4630814725) (lf 13690830878) (lf 4630814725) (lf 4630814725)) (node (lf 135801968320663) (lf 1130537660848177232) (lf 135801968320663) (lf 135801968320663)) (lf 1810645) (lf 2072701)) (node (node (lf 13758734477) (lf 786496) (lf 13758734477) (lf 13758734477)) (node (lf 17114325175) (lf 107764488110136) (lf 17114325175) (lf 17114325175)) (lf 7986798663) (lf 3277113)) (node (node (lf 125906229469349) (lf 7527082324569524437036) (lf 125906229469349) (lf 125906229469349)) (lf 119311039013061) (lf 1957999) (lf 3375485)) (node (node (lf 131403384971431) (lf 1130531059349127182) (lf 131403384971431) (lf 131403384971431)) (lf 64327403610133) (lf 9150688575524852891828) (lf 10939531294))) (node (node (node (lf 4764852231) (lf 16107503728) (lf 4764852231) (lf 4764852231)) (node (lf 136901614297257) (lf 16846323828) (lf 136901614297257) (lf 136901614297257)) (lf 1585320401323098192) (lf 3187075)) (node (node (lf 1155209) (lf 138552156323916) (lf 1155209) (lf 1155209)) (node (lf 46734412128261) (lf 118760409858116) (lf 46734412128261) (lf 46734412128261)) (lf 62129454227529) (lf 3162439)) (node (node (lf 127005875314855) (lf 9150485880549023481910) (lf 127005875314855) (lf 127005875314855)) (lf 876619) (lf 1080995317913796782) (lf 1597470)) (node (node (lf 3557187603) (lf 1130522263792844822) (lf 3557187603) (lf 3557187603)) (lf 14967054535) (lf 140204444672183) (lf 95668451147822))) (node (node (node (lf 1188989884648439812) (lf 100067235512366) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 2056381) (lf 101164465455116) (lf 2056381) (lf 2056381)) (lf 1892547) (lf 3277077)) (node (node (lf 14295408773) (lf 139654889193596) (lf 14295408773) (lf 14295408773)) (node (lf 1035937878814244998) (lf 134154915053656) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 136904835899561) (lf 3318163)) (node (node (lf 128105521160357) (lf 1130485978969063432) (lf 128105521160357) (lf 128105521160357)) (lf 13758931085) (lf 7986913395) (lf 1335360)) (node (node (lf 64324987297813) (lf 16845684774) (lf 64324987297813) (lf 64324987297813)) (lf 66526963769417) (lf 66528440295481) (lf 139646432993344))))) (node (node (node (node (node (lf 155653) (lf 954875276826345539) (lf 155653) (lf 155653)) (node (lf 99517816152213) (lf 1130531062167699512) (lf 99517816152213) (lf 99517816152213)) (lf 136903762026697) (lf 66527500640313)) (node (node (lf 13490004103) (lf 11677728814) (lf 13490004103) (lf 13490004103)) (node (lf 2056371) (lf 101164599672846) (lf 2056371) (lf 2056371)) (lf 1990819) (lf 3408159)) (node (node (lf 30238650327047) (lf 98962489376798) (lf 30238650327047) (lf 30238650327047)) (lf 40136939708425) (lf 8855486620552901755048) (lf 3490145)) (node (node (lf 1044928033423917192) (lf 1130517864806744072) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7449665551) (lf 16443662515) (lf 13423370312))) (node (node (node (lf 7158066364012550996100) (lf 138546787385411) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772698647) (lf 16845930564) (lf 31339772698647) (lf 31339772698647)) (lf 2056395) (lf 9187586568371679461560)) (node (node (lf 13758472331) (lf 109963377180726) (lf 13758472331) (lf 13758472331)) (node (lf 4362592311) (lf 108862657576996) (lf 4362592311) (lf 4362592311)) (lf 16443547845) (lf 3162411)) (node (node (lf 1368227) (lf 1116992774421282870) (lf 1368227) (lf 1368227)) (lf 57730333745161) (lf 16980517069) (lf 3178869)) (node (node (lf 3020201997) (lf 1130534357749841932) (lf 3020201997) (lf 3020201997)) (lf 1728595) (lf 139104933028053) (lf 16912769148))) (node (node (node (lf 13221601413) (lf 16912449566) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651826838) (lf 1130537661385048152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8523620447) (lf 1139548161054572732)) (node (node (lf 2080497671) (lf 112163608428616) (lf 2080497671) (lf 2080497671)) (node (lf 565315) (lf 9076734934150581715000) (lf 565315) (lf 565315)) (lf 15638257863) (lf 3375425)) (node (node (lf 8412526040113556504708) (lf 9150404811357684154414) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 128106595131529) (lf 69826438324271) (lf 3539325)) (node (node (lf 1071952929991475342) (lf 1130511268542185492) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 117112149942421) (lf 66528440377399) (lf 109962438402120))) (node (node (node (lf 10134560903) (lf 98967589650476) (lf 10134560903) (lf 10134560903)) (node (lf 136351858458792) (lf 82472499068936) (lf 136351858458792) (lf 136351858458792)) (lf 843843) (lf 3449251)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (node (lf 117111747322053) (lf 118760544075846) (lf 117111747322053) (lf 117111747322053)) (lf 13282160193960349040712) (lf 3391821)) (node (node (lf 6715398561535624495238) (lf 1135023662652096576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 44535388872717) (lf 62129856913489) (lf 11544059948)) (node (node (lf 12148170899) (lf 16845553686) (lf 12148170899) (lf 12148170899)) (lf 16577716375) (lf 140204310421687) (lf 900818892459933748)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163273048140) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134702591025317) (lf 16845832248) (lf 134702591025317) (lf 134702591025317)) (lf 1007709) (lf 136905775554777)) (node (node (lf 1006739467) (lf 139649654702126) (lf 1006739467) (lf 1006739467)) (node (lf 4362575917) (lf 101165002326036) (lf 4362575917) (lf 4362575917)) (lf 7047258181) (lf 3178789)) (node (node (lf 100065692762246) (lf 95668786429998) (lf 100065692762246) (lf 100065692762246)) (lf 57730333745223) (lf 13355992209000575352874) (lf 3178857)) (node (node (lf 1400875) (lf 1130537656016338952) (lf 1400875) (lf 1400875)) (lf 12322920488879004368910) (lf 66528306159701) (lf 14228414548))) (node (node (node (lf 2483101701) (lf 1376286) (lf 2483101701) (lf 2483101701)) (node (lf 93694038668630720082395158) (lf 1130534361642156102) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510321741) (lf 1040507)) (node (node (lf 13758472325) (lf 131953610063926) (lf 13758472325) (lf 13758472325)) (node (lf 4228309039) (lf 7305793449980110340134) (lf 4228309039) (lf 4228309039)) (lf 7449944167) (lf 3391797)) (node (node (lf 29140078338053) (lf 1080973873006903368) (lf 29140078338053) (lf 29140078338053)) (lf 110514274869385) (lf 16980418733) (lf 3252619)) (node (node (lf 3154468903) (lf 1130485979371716622) (lf 3154468903) (lf 3154468903)) (lf 16309199059) (lf 136905641074869) (lf 17046683715))) (node (node (node (lf 1105927) (lf 12080971828) (lf 1105927) (lf 1105927)) (node (lf 66524279136309) (lf 1130537662458789992) (lf 66524279136309) (lf 66524279136309)) (lf 8523603999) (lf 14093884496544365527102)) (node (node (lf 11745222791) (lf 136352864600136) (lf 11745222791) (lf 11745222791)) (node (lf 1614019) (lf 130854232637496) (lf 1614019) (lf 1614019)) (lf 16040911015) (lf 3522881)) (node (node (lf 10847144912193109418018) (lf 8855392014166615818286) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 8560262142083443769540) (lf 140203907735783) (lf 3473791)) (node (node (lf 4362461229) (lf 1130534358286712852) (lf 4362461229) (lf 4362461229)) (lf 121510330671253) (lf 13798732086666477846630) (lf 94568939257900))) (node (node (node (lf 11208351879) (lf 116559775957036) (lf 11208351879) (lf 11208351879)) (node (lf 516123) (lf 107761266884616) (lf 516123) (lf 516123)) (lf 1892581) (lf 3211529)) (node (node (lf 12013707411) (lf 16912449632) (lf 12013707411) (lf 12013707411)) (node (lf 8412670170696942895236) (lf 9076770976141740277840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136905372803303) (lf 3457359)) (node (node (lf 8486322024707295297670) (lf 1144052852273938496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14027432139) (lf 1657386792662138960) (lf 13087653934)) (node (node (lf 16308920467) (lf 1130512369261789222) (lf 16308920467) (lf 16308920467)) (lf 1108007568621060246) (lf 16577781943) (lf 900819991971561526)))) (node (node (node (node (lf 1597573) (lf 1117004870861127756) (lf 1597573) (lf 1597573)) (node (lf 6936804533563976614036) (lf 972885277557686299) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827037) (lf 136905775325369)) (node (node (lf 1155085) (lf 112162266251316) (lf 1155085) (lf 1155085)) (node (lf 8389107757) (lf 134150351650836) (lf 8389107757) (lf 8389107757)) (lf 6778560549) (lf 3309861)) (node (node (lf 10551960982613777399830) (lf 819754099502661684) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 57729796874309) (lf 16175161549) (lf 3309929)) (node (node (lf 11745468587) (lf 16845438984) (lf 11745468587) (lf 11745468587)) (lf 6510223433) (lf 68727329169461) (lf 786499))) (node (node (node (lf 4630618117) (lf 12214255646) (lf 4630618117) (lf 4630618117)) (node (lf 135802102669479) (lf 1130522267685158992) (lf 135802102669479) (lf 135802102669479)) (lf 8389369933) (lf 2089211)) (node (node (lf 11610988677) (lf 13422362688) (lf 11610988677) (lf 11610988677)) (node (lf 8523341871) (lf 118758396592166) (lf 8523341871) (lf 8523341871)) (lf 7986864231) (lf 3424567)) (node (node (lf 10773348927598900822020) (lf 139649252048992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 128107668906183) (lf 1135039063198040236) (lf 3449251)) (node (node (lf 7449468967) (lf 1130512367651176462) (lf 7449468967) (lf 7449468967)) (lf 1744981) (lf 9298276040563618513108) (lf 10939269150))) (node (node (node (lf 4764803079) (lf 13691584588) (lf 4764803079) (lf 4764803079)) (node (lf 1405189058732695604) (lf 1130538762373087342) (lf 1405189058732695604) (lf 1405189058732695604)) (lf 1585320401457348696) (lf 1148555359906676926)) (node (node (lf 1171593) (lf 13690994764) (lf 1171593) (lf 1171593)) (node (lf 1613893) (lf 9076689904751377694788) (lf 1613893) (lf 1613893)) (lf 9076870068535266164902) (lf 3227973)) (node (node (lf 96218610196615) (lf 9150485879449511854132) (lf 96218610196615) (lf 96218610196615)) (lf 8560262142083443753096) (lf 140203773452463) (lf 1335363)) (node (node (lf 167133283991596) (lf 1130504671606538262) (lf 167133283991596) (lf 167133283991596)) (lf 9003002018649834406036) (lf 136905775538359) (lf 1135001675037114412))) (node (node (node (lf 13356032135) (lf 138550008840236) (lf 13356032135) (lf 13356032135)) (node (lf 1564861) (lf 127552476479496) (lf 1564861) (lf 1564861)) (lf 1876131) (lf 3178765)) (node (node (lf 12147925139) (lf 139654083887216) (lf 12147925139) (lf 12147925139)) (node (lf 15503794375) (lf 134154378182736) (lf 15503794375) (lf 15503794375)) (lf 136905372803301) (lf 3342681)) (node (node (lf 128105521160359) (lf 1130480481410842632) (lf 128105521160359) (lf 128105521160359)) (lf 14027432133) (lf 16175145169) (lf 12214362166)) (node (node (lf 31339638464533) (lf 1130534359494672422) (lf 31339638464533) (lf 31339638464533)) (lf 1777753) (lf 66528440393817) (lf 131954482479168)))) (node (node (node (node (lf 1204363) (lf 1080980471888609364) (lf 1204363) (lf 1204363)) (node (lf 9002857884217955877012) (lf 1130537660042870852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827019) (lf 136904835801273)) (node (node (lf 9887797121270128132100) (lf 136351522422836) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1548461) (lf 114359276273686) (lf 1548461) (lf 1548461)) (lf 15638241445) (lf 3227943)) (node (node (lf 319523) (lf 1116991674909655092) (lf 319523) (lf 319523)) (lf 57729259970569) (lf 15772262573) (lf 3375473)) (node (node (lf 15772016811) (lf 1130512367516958732) (lf 15772016811) (lf 15772016811)) (lf 14027432137) (lf 136905641320629) (lf 16644333688))) (node (node (node (lf 10000343173) (lf 14227767326) (lf 10000343173) (lf 10000343173)) (node (lf 7010591510958326464662) (lf 1130538760359821392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16980353229) (lf 1711436586065756252)) (node (node (lf 1171471) (lf 16107044928) (lf 1171471) (lf 1171471)) (node (lf 17114325167) (lf 7674737348549831868472) (lf 17114325167) (lf 17114325167)) (lf 7986798631) (lf 3359035)) (node (node (lf 99517413499013) (lf 9297969755648862617644) (lf 99517413499013) (lf 99517413499013)) (lf 128107132035269) (lf 8523751535) (lf 3391869)) (node (node (lf 105015105872015) (lf 1130534357884059662) (lf 105015105872015) (lf 105015105872015)) (lf 64327135043605) (lf 9298262528114529304756) (lf 136352529055774))) (node (node (node (lf 2617434119) (lf 16644374648) (lf 2617434119) (lf 2617434119)) (node (lf 136901614280873) (lf 16846340214) (lf 136901614280873) (lf 136901614280873)) (lf 843877) (lf 3293443)) (node (node (lf 14026907785) (lf 139651667968076) (lf 14026907785) (lf 14026907785)) (node (lf 97926681115943860034904130) (lf 127556503011396) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 66527500738633) (lf 3211591)) (node (node (lf 100617059360903) (lf 9298059833138968330294) (lf 100617059360903) (lf 100617059360903)) (lf 15772262603) (lf 1144046262788374702) (lf 1376419)) (node (node (lf 3691405331) (lf 1130531059885998102) (lf 3691405331) (lf 3691405331)) (lf 16577667271) (lf 16712130791) (lf 1080959579020197934))) (node (node (node (lf 1188989884648439812) (lf 11677466670) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1564851) (lf 108861046964236) (lf 1564851) (lf 1564851)) (lf 1892515) (lf 3162391)) (node (node (lf 14295670933) (lf 100066832859166) (lf 14295670933) (lf 14295670933)) (node (lf 1646665) (lf 135254426697816) (lf 1646665) (lf 1646665)) (lf 136905372803273) (lf 3375457)) (node (node (lf 128104447385737) (lf 1130494775062216712) (lf 128104447385737) (lf 128104447385737)) (lf 8117504253868195217548) (lf 7852679219) (lf 548928)) (node (node (lf 93089501971846011145191444) (lf 1130511270958104632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1549304248486494280) (lf 66528440164409) (lf 139651063988288))))) (node (node (node (node (node (lf 155655) (lf 954875284275494988) (lf 155655) (lf 155655)) (node (lf 134702322573461) (lf 1130534360702631992) (lf 134702322573461) (lf 134702322573461)) (lf 136354006204616) (lf 13872496543863466033208)) (node (node (lf 13490004101) (lf 131953073193006) (lf 13490004101) (lf 13490004101)) (node (lf 2056363) (lf 107761669537806) (lf 2056363) (lf 2056363)) (lf 8929278100447367282850) (lf 3440927)) (node (node (lf 1252030384766599174) (lf 136347495694366) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 48933703852103) (lf 9150634525732254580904) (lf 3514795)) (node (node (lf 8560118005452542083208) (lf 1130522262853320712) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12322920488879407054918) (lf 16577880275) (lf 13691543628))) (node (node (node (lf 1089541) (lf 139646433230915) (lf 1089541) (lf 1089541)) (node (lf 65424767508519) (lf 1130517868967493702) (lf 65424767508519) (lf 65424767508519)) (lf 1126021967398977738) (lf 1121531562716496056)) (node (node (lf 112711552835723) (lf 112162400469046) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362592303) (lf 114360215797796) (lf 4362592303) (lf 4362592303)) (lf 16443547813) (lf 3178801)) (node (node (lf 1400995) (lf 109962437656640) (lf 1400995) (lf 1400995)) (lf 114912455614661) (lf 16980517037) (lf 3195253)) (node (node (lf 11611185293) (lf 1130537656284774412) (lf 11611185293) (lf 11611185293)) (lf 7718215763) (lf 139104933028021) (lf 16912449603))) (node (node (node (lf 11074183301) (lf 17046683678) (lf 11074183301) (lf 11074183301)) (node (lf 9076653868811560468630) (lf 1130538760896692312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510338079) (lf 2089087)) (node (node (lf 3154370575) (lf 116561655005256) (lf 3154370575) (lf 3154370575)) (node (lf 581699) (lf 114361557975096) (lf 581699) (lf 581699)) (lf 15638257831) (lf 3408193)) (node (node (lf 1368103) (lf 1144009971319963694) (lf 1368103) (lf 1368103)) (lf 128107668971721) (lf 8523735087) (lf 3359103)) (node (node (lf 1071961176664260750) (lf 1130512368053829652) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 134704738771141) (lf 69827109511271) (lf 109964250382408))) (node (node (node (lf 11208302727) (lf 100067101294636) (lf 11208302727) (lf 11208302727)) (node (lf 499739) (lf 90169080578056) (lf 499739) (lf 499739)) (lf 942187) (lf 3482023)) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (node (lf 125908377247941) (lf 127556637229126) (lf 125908377247941) (lf 125908377247941)) (lf 13282196222757368004680) (lf 3440973)) (node (node (lf 8486322024707362447522) (lf 1144030862041055296) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 12249052440094493458500) (lf 7584211049) (lf 13087637548)) (node (node (lf 16308936883) (lf 16845668388) (lf 16308936883) (lf 16308936883)) (lf 16577519767) (lf 17114783975) (lf 918833285130903604)))) (node (node (node (node (lf 1106053) (lf 1080976068271767619) (lf 1106053) (lf 1106053)) (node (lf 134702591025301) (lf 891820483057057819) (lf 134702591025301) (lf 134702591025301)) (lf 761883) (lf 136905775554745)) (node (node (lf 9597722763) (lf 100067638165556) (lf 9597722763) (lf 9597722763)) (node (lf 8389140541) (lf 108861583835156) (lf 8389140541) (lf 8389140541)) (lf 7047258149) (lf 3195173)) (node (node (lf 253979) (lf 900815594260594734) (lf 253979) (lf 253979)) (lf 48933166964745) (lf 1958123) (lf 3211625)) (node (node (lf 3154485291) (lf 1130538755527983112) (lf 3154485291) (lf 3154485291)) (lf 1712209) (lf 68727597867093) (lf 14227767363))) (node (node (node (lf 4630585349) (lf 11543085086) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407855654) (lf 1130537660177088582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8389402717) (lf 1007731)) (node (node (lf 1417357) (lf 136351656640566) (lf 1417357) (lf 1417357)) (node (lf 4228309023) (lf 107763280150566) (lf 4228309023) (lf 4228309023)) (lf 7986815079) (lf 3424565)) (node (node (lf 55528894341157) (lf 1117002670025932872) (lf 55528894341157) (lf 55528894341157)) (lf 119311039013063) (lf 15369609389) (lf 3277175)) (node (node (lf 3154468879) (lf 1130494775464869902) (lf 3154468879) (lf 3154468879)) (lf 14295916691) (lf 139104664461525) (lf 17047249022))) (node (node (node (lf 1006706695) (lf 12215189558) (lf 1006706695) (lf 1006706695)) (node (lf 66524816023607) (lf 1130538761970434152) (lf 66524816023607) (lf 66524816023607)) (lf 2089183) (lf 1148555360443678942)) (node (node (lf 9597722761) (lf 138551887888456) (lf 9597722761) (lf 9597722761)) (node (lf 1630403) (lf 134152767569976) (lf 1630403) (lf 1630403)) (lf 16577781959) (lf 3547567)) (node (node (lf 10847144907794593103878) (lf 7379517383576880857140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7969930299079227113608) (lf 132507192058031) (lf 3506559)) (node (node (lf 7583686701) (lf 1130537656821645332) (lf 7583686701) (lf 7583686701)) (lf 134704470204565) (lf 13798705064518622167094) (lf 954870334929666092))) (node (node (node (lf 13355835527) (lf 11543511084) (lf 13355835527) (lf 13355835527)) (node (lf 1007679) (lf 108860778528776) (lf 1007679) (lf 1007679)) (lf 1925349) (lf 3260681)) (node (node (lf 945853788350218387) (lf 17046683744) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8412670172895966150788) (lf 118761215164496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136904835915977) (lf 3391829)) (node (node (lf 92919941079177) (lf 9298113886230101524552) (lf 92919941079177) (lf 92919941079177)) (lf 13758980293) (lf 16175194345) (lf 12080930868)) (node (node (lf 8929043885775664726162) (lf 1130517866820010022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1108004269683425430) (lf 9372063017957968363702) (lf 112155286855744)))) (node (node (node (node (lf 1204359) (lf 1135019269370642508) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759972) (lf 1130522266879852612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810643) (lf 136905641238745)) (node (node (lf 42334217674757) (lf 116560312827956) (lf 42334217674757) (lf 42334217674757)) (node (lf 12685058221) (lf 101165136543766) (lf 12685058221) (lf 12685058221)) (lf 1908965) (lf 3326245)) (node (node (lf 10551960982613777399822) (lf 98967321313332) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535120437257) (lf 16175161517) (lf 3342697)) (node (node (lf 11611234443) (lf 1130484879725854732) (lf 11611234443) (lf 11611234443)) (lf 7584096337) (lf 112434528969722038816768052) (lf 1597536))) (node (node (node (lf 2483200005) (lf 524318) (lf 2483200005) (lf 2483200005)) (node (lf 135802102669463) (lf 1130531063778312272) (lf 135802102669463) (lf 135802102669463)) (lf 14832804045) (lf 2056435)) (node (node (lf 13758472325) (lf 13690830912) (lf 13758472325) (lf 13758472325)) (node (lf 8523341855) (lf 7305793459875714990136) (lf 8523341855) (lf 8523341855)) (lf 7449927751) (lf 3178809)) (node (node (lf 99517413531813) (lf 1117024660258488432) (lf 99517413531813) (lf 99517413531813)) (lf 119310502125705) (lf 1080992568731861164) (lf 3187075)) (node (node (lf 7449468943) (lf 1130517865209397262) (lf 7449468943) (lf 7449468943)) (lf 64327403610181) (lf 9298276040563618513076) (lf 4496818206))) (node (node (node (lf 1543626759) (lf 14228455508) (lf 1543626759) (lf 1543626759)) (node (lf 101717107974313) (lf 16846274670) (lf 101717107974313) (lf 101717107974313)) (lf 1585320401457348688) (lf 9408965512754617893054)) (node (node (lf 14026924169) (lf 131955086458956) (lf 14026924169) (lf 14026924169)) (node (lf 46734412161093) (lf 108864805060676) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 3293509)) (node (node (lf 127005338443943) (lf 954863182198341686) (lf 127005338443943) (lf 127005338443943)) (lf 630859) (lf 1144046262788374758) (lf 1335326)) (node (node (lf 1466419) (lf 1130512368188047382) (lf 1466419) (lf 1466419)) (lf 9003002017000365523092) (lf 140204444672231) (lf 1144008871808360492))) (node (node (node (lf 145136138895364) (lf 139649520484396) (lf 145136138895364) (lf 145136138895364)) (node (lf 1548467) (lf 130851011411976) (lf 1548467) (lf 1548467)) (lf 1925351) (lf 3244301)) (node (node (lf 14295408787) (lf 138555109113976) (lf 14295408787) (lf 14295408787)) (node (lf 13490512007) (lf 127557845188696) (lf 13490512007) (lf 13490512007)) (lf 132506789388457) (lf 3359067)) (node (node (lf 128104447402121) (lf 1130481580922486792) (lf 128104447402121) (lf 128104447402121)) (lf 114912724033677) (lf 132507124957392) (lf 13087719478)) (node (node (lf 64325255864357) (lf 1130537658029604902) (lf 64325255864357) (lf 64325255864357)) (lf 53332287332425) (lf 66528440393785) (lf 138546787147840)))) (node (node (node (node (lf 1335435) (lf 1135023667417153620) (lf 1335435) (lf 1335435)) (node (lf 9002857885867424645268) (lf 1130538759554515012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056415) (lf 1121531563521933528)) (node (node (lf 1155211) (lf 138550545711156) (lf 1155211) (lf 1155211)) (node (lf 16980091053) (lf 118757322850326) (lf 16980091053) (lf 16980091053)) (lf 2007269) (lf 3260711)) (node (node (lf 352291) (lf 1135006073419169844) (lf 352291) (lf 352291)) (lf 57730333810761) (lf 16980517093) (lf 3457393)) (node (node (lf 1417261) (lf 1130517865075179532) (lf 1417261) (lf 1417261)) (lf 16174948557) (lf 139104664576213) (lf 16643981379))) (node (node (node (lf 11074084997) (lf 786462) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925158) (lf 16846028880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810637) (lf 1711436586065756220)) (node (node (lf 25840603750411) (lf 16643981376) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362575929) (lf 108863999754296) (lf 4362575929) (lf 4362575929)) (lf 6912794663) (lf 3391803)) (node (node (lf 125906229436549) (lf 9150485875051465343020) (lf 125906229436549) (lf 125906229436549)) (lf 114912455598217) (lf 69826572574767) (lf 3416479)) (node (node (lf 131403384938639) (lf 1130538755930636302) (lf 131403384938639) (lf 131403384938639)) (lf 102762974726248130400632900) (lf 9298276040562678857908) (lf 138546787147806))) (node (node (node (lf 4764917767) (lf 16912810108) (lf 4764917767) (lf 4764917767)) (node (lf 101717040857256) (lf 76974940848136) (lf 101717040857256) (lf 101717040857256)) (lf 942181) (lf 3326211)) (node (node (lf 1712269) (lf 14227865684) (lf 1712269) (lf 1712269)) (node (lf 97926681079912863791333380) (lf 130855037943876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528037642313) (lf 3293511)) (node (node (lf 127005875364007) (lf 9371846809433940754486) (lf 127005875364007) (lf 127005875364007)) (lf 13758980235) (lf 1144046262788341934) (lf 1376323)) (node (node (lf 7717969971) (lf 1130534358420930582) (lf 7717969971) (lf 7717969971)) (lf 14564253847) (lf 136905775440055) (lf 1116999921649516590))) (node (node (node (lf 145140366778374) (lf 109962840309806) (lf 145140366778374) (lf 145140366778374)) (node (lf 1564843) (lf 114358605185036) (lf 1564843) (lf 1564843)) (lf 1990891) (lf 3211543)) (node (node (lf 954862087049461892) (lf 11274813470) (lf 954862087049461892) (lf 954862087049461892)) (lf 44535120453701) (lf 136905372803241) (lf 3408225)) (node (node (lf 128105521160329) (lf 1130504670667014152) (lf 128105521160329) (lf 128105521160329)) (lf 7449747527) (lf 111830139851395719213236274) (lf 1597504)) (node (node (lf 93091568025198314593337380) (lf 1130512370469748792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14564368585) (lf 66528306077785) (lf 918844288233209928))))) (node (node (node (node (node (lf 548871) (lf 112161125564492) (lf 548871) (lf 548871)) (node (lf 134702859493557) (lf 1130537659237564472) (lf 134702859493557) (lf 134702859493557)) (lf 778333) (lf 13872496542763149099064)) (node (node (lf 13490266249) (lf 136351119769646) (lf 13490266249) (lf 13490266249)) (node (lf 1126004373065187498) (lf 108861181181966) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1876069) (lf 3473695)) (node (node (lf 12282159251) (lf 1144008874627416108) (lf 12282159251) (lf 12282159251)) (lf 57729796874311) (lf 9150666052579047833768) (lf 3539297)) (node (node (lf 1044936279962468488) (lf 1130531058946473992) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 12322848423588385046542) (lf 9224480056519836713138) (lf 13690830915))) (node (node (node (lf 872488965) (lf 1135039055815114819) (lf 872488965) (lf 872488965)) (node (lf 65424767508503) (lf 1130522267014070342) (lf 65424767508503) (lf 65424767508503)) (lf 1810525) (lf 1121530463204868280)) (node (node (lf 1155205) (lf 116560447045686) (lf 1155205) (lf 1155205)) (node (lf 4362592287) (lf 118758262374436) (lf 4362592287) (lf 4362592287)) (lf 15369543845) (lf 3244337)) (node (node (lf 1466531) (lf 139649252048960) (lf 1466531) (lf 1466531)) (lf 119310502125765) (lf 16174915757) (lf 3277173)) (node (node (lf 846771849111306380) (lf 1130538755796418572) (lf 846771849111306380) (lf 846771849111306380)) (lf 5704933395) (lf 136905641205973) (lf 16913031292))) (node (node (node (lf 13221666949) (lf 11544100908) (lf 13221666949) (lf 13221666949)) (node (lf 1515577) (lf 16846094424) (lf 1515577) (lf 1515577)) (lf 1040479) (lf 14093884496544902529086)) (node (node (lf 9961448981879698046982) (lf 13422559304) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 614467) (lf 118759604551736) (lf 614467) (lf 614467)) (lf 16577847527) (lf 3440961)) (node (node (lf 30239724199943) (lf 9150485876150976970798) (lf 30239724199943) (lf 30239724199943)) (lf 119311039013001) (lf 140203907735787) (lf 3383707)) (node (node (lf 1071961176664227982) (lf 1130522263658627092) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 119311307415701) (lf 69827109511223) (lf 783720904101576748))) (node (node (node (lf 13355786375) (lf 11543248940) (lf 13355786375) (lf 13355786375)) (node (lf 1007677) (lf 91268592222216) (lf 1007677) (lf 1007677)) (lf 942147) (lf 3547567)) (node (node (lf 3422740499) (lf 16107044960) (lf 3422740499) (lf 3422740499)) (node (lf 8412670172896167502018) (lf 134153707094086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13282196226605860044872) (lf 3457357)) (node (node (lf 8486285992611741450374) (lf 1144046255204073536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12249052440094493458444) (lf 7584211025) (lf 11677319203)) (node (node (lf 12282388627) (lf 1130504672680280102) (lf 12282388627) (lf 12282388627)) (lf 1108007568621060294) (lf 140204310323383) (lf 918841538447507508)))) (node (node (node (node (lf 1204357) (lf 1080976073842098252) (lf 1204357) (lf 1204357)) (node (lf 103915996881045) (lf 1130512371275055172) (lf 103915996881045) (lf 103915996881045)) (lf 680011) (lf 136905775456473)) (node (node (lf 13624254603) (lf 12080119860) (lf 13624254603) (lf 13624254603)) (node (lf 4094074925) (lf 114359142055956) (lf 4094074925) (lf 4094074925)) (lf 7852564549) (lf 3227941)) (node (node (lf 1220749) (lf 918829992770109486) (lf 1220749) (lf 1220749)) (lf 57729259986953) (lf 1925323) (lf 3228009)) (node (node (lf 7181017131) (lf 9127026696) (lf 7181017131) (lf 7181017131)) (lf 6510223437) (lf 68727597867061) (lf 14228676692))) (node (node (node (lf 1409392645) (lf 11677319198) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730988573316399126) (lf 1130538759688732742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6241820749) (lf 1007723)) (node (node (lf 1679501) (lf 138550679928886) (lf 1679501) (lf 1679501)) (node (lf 8523341879) (lf 108862791794726) (lf 8523341879) (lf 8523341879)) (lf 7047274567) (lf 3359031)) (node (node (lf 10773132750418740527108) (lf 1135017068535447624) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 128107132035271) (lf 16980222125) (lf 3342711)) (node (node (lf 7449468971) (lf 1130504671069667342) (lf 7449468971) (lf 7449468971)) (lf 1990867) (lf 139104664461493) (lf 95662008287262))) (node (node (node (lf 1543577607) (lf 1376320) (lf 1543577607) (lf 1543577607)) (node (lf 66524816023605) (lf 16846225512) (lf 66524816023605) (lf 66524816023605)) (lf 12986944728738600517712) (lf 1148555360443678910)) (node (node (lf 1171597) (lf 139651399532616) (lf 1171597) (lf 1171597)) (node (lf 1663171) (lf 7674737355146901635140) (lf 1663171) (lf 1663171)) (lf 16577781927) (lf 3178821)) (node (node (lf 10847144912192639614982) (lf 9150404814656219037748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 8560262138234951729288) (lf 140203907735727) (lf 3539327)) (node (node (lf 7583834159) (lf 16845537300) (lf 7583834159) (lf 7583834159)) (lf 9003002018649834406084) (lf 140204444672243) (lf 94568939520044))) (node (node (node (lf 11208417415) (lf 131952938975276) (lf 11208417415) (lf 11208417415)) (node (lf 417835) (lf 114358336749576) (lf 417835) (lf 417835)) (lf 1990885) (lf 3293449)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 9076843033735778336848) (lf 1630279) (lf 1630279)) (lf 136904835915945) (lf 3473749)) (node (node (lf 128104447402149) (lf 9150666034429723279432) (lf 128104447402149) (lf 128104447402149)) (lf 13758980237) (lf 16175194321) (lf 12080144436)) (node (node (lf 1482805) (lf 1130522264866586662) (lf 1482805) (lf 1482805)) (lf 1108007568620961942) (lf 2039929) (lf 6442999872)))) (node (node (node (node (lf 1335431) (lf 1144026463994478659) (lf 1335431) (lf 1335431)) (node (lf 9002857885867424759956) (lf 1130531062973005892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2056413) (lf 136905641238713)) (node (node (lf 1206988890263601156) (lf 12080382004) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1548469) (lf 107762206408726) (lf 1548469) (lf 1548469)) (lf 16443580645) (lf 3162407)) (node (node (lf 1335331) (lf 900818892795478068) (lf 1335331) (lf 1335331)) (lf 57730333745221) (lf 16980467917) (lf 3391851)) (node (node (lf 15772000427) (lf 1130494775330652172) (lf 15772000427) (lf 15772000427)) (lf 62128917192781) (lf 139104933028083) (lf 16107044931))) (node (node (node (lf 4630683653) (lf 13422362654) (lf 4630683653) (lf 4630683653)) (node (lf 135801968418967) (lf 1130534362313244752) (lf 135801968418967) (lf 135801968418967)) (lf 16980353237) (lf 2056427)) (node (node (lf 112711552835717) (lf 14227767360) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292335) (lf 7674728341350577111096) (lf 12819292335) (lf 12819292335)) (lf 7449927719) (lf 3211577)) (node (node (lf 95119098552453) (lf 1144046258022760560) (lf 95119098552453) (lf 95119098552453)) (lf 128106595147913) (lf 1135035764260307116) (lf 3219847)) (node (node (lf 61026049777679) (lf 1130522263255973902) (lf 61026049777679) (lf 61026049777679)) (lf 48933972254741) (lf 9298276040563618382004) (lf 13086752798))) (node (node (node (lf 2617368583) (lf 1376352) (lf 2617368583) (lf 2617368583)) (node (lf 136901614297269) (lf 1130538762775740532) (lf 136901614297269) (lf 136901614297269)) (lf 1585320401457315920) (lf 3162371)) (node (node (lf 1712271) (lf 136353133035596) (lf 1712271) (lf 1712271)) (node (lf 55531042086981) (lf 114362363281476) (lf 55531042086981) (lf 55531042086981)) (lf 66528037642343) (lf 3342661)) (node (node (lf 100616656707719) (lf 8855337975369133785142) (lf 100616656707719) (lf 100616656707719)) (lf 7181279307) (lf 9372026984762366017710) (lf 548894)) (node (node (lf 3691421747) (lf 1130517865746268182) (lf 3691421747) (lf 3691421747)) (lf 14564352199) (lf 17114800375) (lf 95668450885678))) (node (node (node (lf 1188989884648439812) (lf 98967723868206) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1548459) (lf 134149546344456) (lf 1548459) (lf 1548459)) (lf 1990887) (lf 3162383)) (node (node (lf 12147925125) (lf 139654620758136) (lf 12147925125) (lf 12147925125)) (node (lf 15503777927) (lf 130856380121176) (lf 15503777927) (lf 15503777927)) (lf 136904835899593) (lf 3391835)) (node (node (lf 101716168319113) (lf 1130484879457419272) (lf 101716168319113) (lf 101716168319113)) (lf 14832738501) (lf 1990771) (lf 524323)) (node (node (lf 64325255864341) (lf 1130538757541249062) (lf 64325255864341) (lf 64325255864341)) (lf 66526963769429) (lf 66528440295513) (lf 139648916504640)))) (node (node (node (node (lf 1335443) (lf 1144030862041055299) (lf 1335443) (lf 1335443)) (node (lf 1499191) (lf 13153894427) (lf 1499191) (lf 1499191)) (lf 1728715) (lf 1121531563521933496)) (node (node (lf 11610988683) (lf 139650057355316) (lf 11610988683) (lf 11610988683)) (node (lf 2072765) (lf 101166076067876) (lf 2072765) (lf 2072765)) (lf 1876165) (lf 3309863)) (node (node (lf 417827) (lf 900819992307105846) (lf 417827) (lf 417827)) (lf 48933703852041) (lf 16175112397) (lf 3482023)) (node (node (lf 3020251173) (lf 1130522263121756172) (lf 3020251173) (lf 3020251173)) (lf 16174948553) (lf 139104664576181) (lf 16644595832))) (node (node (node (lf 13221568645) (lf 16107044894) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925142) (lf 1130531064315183192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2072797) (lf 14020088513050675216444)) (node (node (lf 2080497675) (lf 16912449600) (lf 2080497675) (lf 2080497675)) (node (lf 1441187619047702584) (lf 7969930289725995352120) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040927463) (lf 3522875)) (node (node (lf 8412490009117514285188) (lf 7379517380278345973806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 128107668906181) (lf 7584210991) (lf 3441021)) (node (node (lf 855780147877691534) (lf 16845488142) (lf 855780147877691534) (lf 855780147877691534)) (lf 102762089264516544363790356) (lf 2023543) (lf 139651063988254))) (node (node (node (lf 4765048839) (lf 17047027838) (lf 4765048839) (lf 4765048839)) (node (lf 136351858475188) (lf 78074452492296) (lf 136351858475188) (lf 136351858475188)) (lf 827427) (lf 3350935)) (node (node (lf 1712265) (lf 131955623329876) (lf 1712265) (lf 1712265)) (node (lf 97926681115941660810297348) (lf 134153572876356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 108807751488355205487820872) (lf 3342663)) (node (node (lf 127005338427527) (lf 9150666024534118629430) (lf 127005338427527) (lf 127005338427527)) (lf 1053954476615417994) (lf 1144045712696983726) (lf 1597608)) (node (node (lf 92487031301390908245950482) (lf 1130537656955863062) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 16577667223) (lf 16712130743) (lf 1135002771931029550))) (node (node (node (lf 145140366778372) (lf 112161863598126) (lf 145140366778372) (lf 145140366778372)) (node (lf 2056383) (lf 118756651761676) (lf 2056383) (lf 2056383)) (lf 1925315) (lf 3277079)) (node (node (lf 1237015) (lf 109962437656606) (lf 1237015) (lf 1237015)) (lf 48933166964805) (lf 136904835670185) (lf 3440993)) (node (node (lf 828755251310133384) (lf 1130511267736879112) (lf 828755251310133384) (lf 828755251310133384)) (lf 5436399631) (lf 16577896691) (lf 13423108168)) (node (node (lf 93091568025198314593337364) (lf 1130517868027969592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16711885013) (lf 66528306077753) (lf 954873085252239432))))))
set_option maxRecDepth 524288 in
private def p21303 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f2a603c49f180d2c4615b8b1097fb01940b88bfc8d431b043504b9f82362dac0d98b9e9743046c0d98565174130b601f8341048530ae2268b70985300dc5c68b29076d309e2fc807f173b2e742724b4b824608e45a54c25824608cc267816497fb048c5fe4c238dfa1bb639e86ec876f0b0c24583b6978f00b403d42f1858a0bc21e5c3cb178d0b7e16182de9843046c0a74c0d823612c4606416b80de048c11c816a983f12242fe8bca9277048c49d4c1d805201ea5f2c11b17c924ee118893a983712c45f64c19891612ac2b284e297fb133c5fe4bbb977619c260bcba700e92d9e02d8b669803014425d85f518012dd62218b74982b0fd44704b8b844a2e2c03f4c13807e022233bc7350ced1a5e34b81d2807700ec0444bef89320f1c5f746bb8e8e1aec1384bed82362fb2608c3bb12310cde1118bf085f30b3419b82f8981f048c49d4c0180fe15e42e68c010d41302e2ef82408d4b017c60542eb85960baa34bc6a50d2d19ee39a867a88bf117c22d8c0d8446053a603c2cb0086301a605cbd917d201fe08d807e97d32fa436e4c09859a12540218329180f0de41744c058b9e1212601c05317b13006360872e82d3048c0b447298e6a1ca25ffc00302092ece08d805100ff12ec5d9407d80fa000403f4bfd846605a25fdc2c3005a0b7a5fcc50d0ab12fde2b684bf0ab12fbe1658bee97c72f8c2984bf583360a1a5f9c02d0e752fbe0238bee97e3046c25e814e96db13145b64bef867e0baa5f6c1b102992f661628bd88e2b1c543504bcd844617fc0fb8b8b17992fae006801909460f141754be98df21a7a5f3cb930e152f960d9814c97c711f42d9473b8586123c1da82de883317b42a8848487df0b34195873a87db0fb420c83ee969b01cc5a64be187520faa5efc57f094612121dbc3b705bd2f7625183c517291b2e16586ca97b708a45e647158d821c542704bd989720bc25ebcbcb00a62f56389807b0cdf1be4337424380c60222120c24104f6090a5e9c4970c2a14125c7c119171d2f3608d8bcc97a306a42ad4bcf823608940a78b9d09cd003e007800d02152f36258805b029d2d9e08d80e50446053c59ac1050d3a19fe38c867e843b01b417c4219843a09d410c493b80e62cd22dec28d05120a2c49d45b78bb22d9a237c5bd08de16da5e5c4af09c92f262538142978f0f0c2124bc58afe16d25e1c57f1783128c2da4bbf906a20c41248832977b0adc11d4bbb8d821c525dcc0e901f91b36091816b899e05aa35fc2710d9a1afa359c7330d652ede2f6823907d10eae1d585868e4b1cdc3924bb5824a06540114bb3844a053a5d8c1a90ab12ebe00b8484975b0b1402f82f097571a44393c7190e4d2ea609184cb09092e9e2ae8668974b0c245cd4ba380f21a3634687370cd51cae38786a78e561a9a5d0c4e3173f05345cec55d0e151a9639a86a497371cc45cd80788db301e436c8b9b8e6a19a25ccc321060e26025cbc58d12312e5616583410e7700fc1754585890a18d42c284248e630b1436c82f08cc31cec33086fd08a5198e33187308c7b0a3431e42dd85860b725c9c7350db1247e112891e82630464098463d8c5218f25c8c2c309160c4c16e4b8f83e6123401a8132971b122c18b84e49717094434b87350d692e262d88642970f10d4171837a970b18cc22685e90ca12e0e08682b1018a04522d6c5ad0b3a12125c0c2930c812dfe38187050d912df61ca853b15e12dee31886430afe12742424b79824200f4252820b02ee05025bbc6330b9e194420c858696eb11543258b7396021bea5b8c2bb0ca92dbe24d816f0a052db6091823102e605a25b5c5650956139a5b4c48d02612d9e15c864e95df07a41434aeb8b56188a574c1e104792b0e02380fc957f2ba455f8ac10bee2b0a574caeb15d217ec5774aeb8c0617e45754b6596aa1ada5b1c7350e15195631986548d731c6435c4b6185960484024802296bf0ea42124b5d86522cba5adc193034d2d665aa870c96af129c02482e88dab1be436a4b558e6e1a325a9c32f165f130c5a8469581d60a1a32fc65f0d291bc638c86f08d032cbc3404b51859a0be25a6c2cd16992d165a28680969f14e40e24387870e2c2e33286868c7718a431d46eb96161baa5a6c4d105f12d2e26781689693048c0b54b4781d2042a5a2c7470df52d0e07c80f500452d060c981c4967f10d41e84b3d9662115259dc12309a205aa59ccb17112d19d639586748dd31d1c37446798e3219e259bc57f0b651b4639b86d0966b13440b446658cca1baa599c6fb08a92cc658386fc965f1d1c39c4b2d8daa1be43494b2b89fe0d4a327c6330c9d2ca636887370e192c9e2c782910c7d2c9635687330e7d2c8e0c981c096431304280450988d617b2283c50708d6142258fc47708fa155258ec46b08da15523a2c4c70bd91c6e3a287470e351c76332871c96372c0439c4b198b1e2242351c125024e0a1a32ccb0d057d064632c86a303212c5e09a8295034d1aae39e86aa962b0b3c168842496270b34264807105f12c460f08b0f83260a541434b0d960e1b12365c4a305d5157639a86968ab7156c23a855c8ccf199c3654b0b8e3e1d2a584c3a907a52c1e39e873a960b1b0c581c7470d011a263a687050d112c063a3874495ff1d143a386c295fb0e54220845488b3043422282a70225115e22c840708ad) (ReplayFast.packedGroup 6 0x17dc272413b8276069a688c49f0672343e1b982e89a1b014c03d4d0b8b46190a684c2250fc10d1624a8573068a140203ac04f00e9026e045809a80fb19c403e4d07888a33c2682c1b503a5340e15382be9a032d44195832903051bd621b82990de9147e289851f090933fe21686590c8133f621f8ce90b2e33ca67dc6b30d8d33e60928123037d33de1d483fd07a133d60cc81c486cf10ac1b34cf38a3a144424245af8b3e16bc2424c9d88860abc5b984528b7311dc23585b8855f0abc64e40b5816a044220dc41f08360faa678c11519df2d142294ced8872168c6744ceb82a2070a674c29f0c85339e15d81c78bae113432841c3838e09f40e14ce58a9e338a4a6cce512a609344a64ce5849e09244ac4ce38576194a0b2c4cf02c9338621686e699bf0ec40764cdd80d6058a66dc2b50896192a66cc4a1027d2d3e21986408c8f02ec5a745d98bb2194229ec53d0c8d335e21483f7089d32762218c9c99ab10cc31f4cd388661bda137c26f033e07f22dbc54f0b6d0d9e1aa836699a316943214ccf85b20b5c666c65b08d1332e2908515090933261548648996b111c65a40a98522164c31f409f8152027a663c19305760712662c449056a32d204fc09f0045330e09a817e9983078410b4cbf86f632f624f82ea848316fc07f824099770d541b2471b8e3615aa65cc14504592c961488b250c7d32de580864a996b14ec3254cb389420502658c135042932be1d483e8995b0d541c44cab8e821b042274ca996160e22375c6eb0709329e2a2864a964b2c940ff4ca58c961bac1c44ca38862163431f4ca1963618fa64fc2af193b171c3244c9b899a30c264cc35f0849325e1e4846e992b03fc2df823e992705440df4c9180a20c345cdc4bd1735323e2498130991b126c01e813e96cb318c0fa8b649917013403a4b6181d22d82644c4bd02992e8e5d18130990f31c422d4c858ad2138a036c06d16c5320e2b88502979f0eec5e7473780d61cda640c07107d531fe020813e87b3129c1ec4c67892207e4633458382de05020f6c58303d9319e0998c670d2531f602284a50422050263dc38f11cd2ede1938bb698f312340984c77894e0124176447d8d4e074a236c47d08da16e2627c48d09561594627813098eb03a410480fc87b3012417543d787b20f5c2124c73864a0dd2638c7130cde01f2637cbd509c531b624c833b06e91b2e02386ca86eb010c1ba4c5d893231725f2c4b717c931ae334807498d308240a04b5d80e62d72631c1f518c5319e337807498cb01c4597421d89860872631c491026531860f0823e96cb2d941284c5f80f22e9c0a6432f8c360d14283421d865e0872199c4c30c360ccc2824c5d86520ba20b3c4d102cd316e2b4830709c51ae61b083a0826300c40d1813084a71ae41294c5980b6088c6104b5980720c040998b591795315e0f082b7047d1cae0e9872b08b5315620983ea98a700f40444c5180ca0222624c17b007a01946244c4f96aa1c342714c4d80be12f45f24c4b892604c459682de9893131424d816902ce0504588813e988f129c0a04c45894e04fa621c067165d31060288c1c8e6f06f439b4b8b97161d1a61fc05d05e130f62cb84849877114c32b86fc987307a41d54c27893a189a60fc3cd05d9306e1e780fc98270ae41434c0d893e14c2600c05b18192f7e2458603029d2f5e24485ff09c91d1e0198746979f123c16f4bb7878e0baa274c03f09320ba2273c43507a2107c1bd445b89d2116c27346cb879a1b2a396c5f90e592e961ae80909743196c34f4b9f8c2a0f525c5cb2916d12e2602b8c1a970312c40a64b698916138a593cbe917e11d1e1b18b908e7b127c17444f989f2183c30a85870909027604e80228e6f132c0b3473589762e9220cc4c708311cce2678bb68e5b12c45e74721861e2f5a38fc4b117411c662588b9e8e2f12c4613433f867e304a384c05117150dd616583748e0b0c2c60f4703844a300222fc05b08bd1be61658bde866f017c19b411982322da237bc62917011bd63188b88822b043408a412f823204ba099c11902650b6e16182da85c30b0c1704113821a044a0a4c11b0291053608d814c8297046c0a546478c56191a324c62b0c911b9e3148b268c7f18a431f46418c521902325c62b0c950ede18b83b68d831c14381465d8d821972338c6c10ce1196e37c865a8dbb1be436e46e38e3e1b9a356c7330d59142e39e850a8caf1cf432b42718e7a09c235ec73d0dc510463a384108d5f1d1c35746a98e321cb20efc73703bd002e39a800a8afb1c842be450b8e2e142a234c70908d1104637a84108caf1bdc20842718d7a09c20efc6a903bd002e32b800a8cb7196c005465d8cba002a5f8c05f17e130de1868c02843b0b3410e4bc982422f221d5c63507552e0e2248b8296df13145b745878c6a161a326c6330c99194631986508ca718cc32941678246059a0b2c12302c90d7e167835e828704840a141418242050209fc121027d058e091816285db0b2c17646438c62190a0f6c12703d90ba616582e885cf0b2c1734b4b80de2d2a5b6c06f16d92e1615c8b84967701cc59d4b5785962d5a1bac37505d130d6140827d047930a62b08554973b0c5c614493b82e224ea0a7c4b102362e740a74c33899a2d42618c06716a10ede01b83b6985f019c5b1c4c916a11cc6257873116c6)) (q (ReplayFast.packedGroup 6 0x16662cc85a69bc7127429a4de1886e16b43214b1b963619026efc4a50b6930d612c8151186a324a6eec4a102850f4621c83d08ca711343294ddb889a338a6ecc437079d353e24e85ba8bcf0a6c2f340b388720a6c0598d4e9baf044463e81a69bab0adc6db41ff851207fa6e9c045034d3746146864099f7174467d4d778ba20ebc1f34cfb8bb6147a115c1ab045507ee35581fa8b0b13342c2418d831a0a3c1384bbd856e054415a844b177a35dc11e422d83ae0a8c6da8cfb045902de09b80b686730a7419c4dcf853a0a1a6e6c4a10a6137162eb8dc4816f02dc0d341fb81de07ea6aec151056e35720fec1d703f92c8e0a882b7164535f61548d7c83d718d40f582869b972c0c58086469b870a246e14dc98242048c0c04d0b886e342a6b3cd670d75371e2588c209b8b0ffc5f04dc38552370612782be9b0b0ae46c24c3d8876190c28b8529187936fe26184849b7b13fc0c34dbb99260a045de4cb98b7e32e26dcc1e7050d36de5818b01192a0a043234db585460afa323c2b50c8d311e0248c469b67125c2da45a78b4e12126d8c2a9196934d62a88d349b5f112c15a81129a930ad46a44d0f856a343a6b4cd69117136b61bf8a829b570664051c0a3174936a629c81c29b4f0afc57f8c9e9b4b14e405d81c29b470ff41d48b3f85c62cfa09ec49d0a6503de07b813d043135f66be864a9b4312842994d9f82aa070a2cdc1e10b52166c2e94bf58c6e2fd26cec3a907fa10d417183ce99a310d45844b5f853233422bfc43516bd02d621e8297016914262bf85090b65366e1d483d507a60ff46034d9987621092405c121024e0852403c8071016008a6cac5ab0872365264ac44b056a2c0c5808c948bb30ae42ec4d978426129410b4d9581f62c226c9c293194536460c0818900ca2d22584c3ff1611363e26685ec994b108420b83d08a7b111c6524211852a08440d2811085570aac29e4d778b7e03fc6bb4d8d875e17442cd85869aeb0ad42258d7519b5357615a8d5c8bbb10e42ee4d8b898217b2101c203050d35760c981bf164602ec29c8d5d1a1d362603281688d9b06240c080650d9935763448cda9aa70aec6ae4b3b876a2ae20b2c4391aa5058e0b28b3b02c601bc1f64d87851a18fa6c2c5e90ca9360e2d28ce89b0316fc324453d8b8e14f26aec5530aa23572653c447194d35fe0a8823c9afb348c3a74d7b981e0fb26bcc2f507d935de3248d758d12044a64ac649192a044a6b9c15d164535c61548d708c8f336c3238d0e9ae31ce43a18d6f9a92348a2f3c0b90bcd18be2c4862e961f2c1c32041e383c62c3a6b6cab11536088c56240b581ee02d26b5c0f301ee008a6b4c8e9049a22a26b3c18b050d359614082770429161e0f285869ac707942cd8b769ac3175c6154d5f8b52187a6aec295161e1a8c0f284848bcf10f408845e38bce178a6adc1d5050208b40a281c89ab304d40c14d5789f615d26aac2cb059a0d2a021c04305d9354e07d81109a6b154c24245e38bc61212699c2a30cb1348e33382be9a1b0a9c08a45dd852a03ec05c81108ba712142e9815d0479174e2e985dd090915262a4854d0909319e01a8c6696eb18ac5ba4cff8602348a078c03501e12fa625e8be88cef014433b4cb1851a33fa62dc30d1a191b6618686d884df0a3c1374b5989262d62625c4af18b52e2e1898b8a97bf0c5c5ef4c41891234d25f6c4911a650d9e1c7836680eb00a403a462f852a32c2316c323188115f601c8c4a8a17015c5f641df8c5a15f20c8c62f0a15047e08f81de823b04740c8464988961922644c05f191102a621880a897e70c645f94bcf806e2f3a66ac29319a92ede0238bb68b07126c2c1437780ba2f62102c4a106ed07b610281ec983f128c60f4c4580923112674c43f19d132360bd8c8c89d30d0c2744bc980922f225b9ccc516e62bf26a8c42b072e11526a7c0f902213536225873916062c0408a81b519b5192615a8648977b05445de4d4b8ba6177428f4d4988962c0c5808113044e19226a3c44308a5267e4cf84249a8b114c6a1cb730c91324e15b8c929a832dfc22a4d3f851a328a327c2bb0a9e193a602c5d518090dde02081a502850db61b68377084934f624e8d169a4700b469147218056123439040f1877207e407841ed81d607b25c0c0511701307e0238c1e98870d0c6214d3b80ca05d419f4d39873a140a282c4c10c1e14125f4cc3f17d2316269bc4c90aa92f8e24e8be29a6b12b42f884e49a6707e40994d31801a2d4248cc3bb03f22462697c5fd09c934b6111814e9a570dcc2984d2989160c5c38f4bb1897a017c2ae8bb102992ebe00c8bae9a2b0cec68a433382e60cca693c0510e3d349624582dc9a4701e43348b93095e0bc2192c3251a2931ae1928ba6818f022c0634b3d967a19025d3c37316ad04fe02084a1034a04fa197c573065d031e0d880c718d519de0d8822319162e9c0a442e789460b9a063c11b0cee15740a68149018e118c080800a9a1f112c08a4b05960a0afa0b3c07302cd1a5e0d9869717c92cb611189088d1f00e4249868f191d0cf624f803f067a343a347cb2d05b911f663c847d0d1d2fde2868bf69a43009c03b4d1f8b2e161a68ec051182e2f9219cc5970c850b9e19c82e68db3014c36c8c3685cf0f141734d1b80be1c7a68cc05305e1345e2868ba89a2b127c6874d13895a) (ReplayFast.packedGroup 6 0x165400480e503b61194531822f02d61ac40d4811d04e10016349866f0d2219e462d8a8d01e20014633414195f229dc1868ae68063183c02680310282011c01f86090c22012424a84c105f6140c2b982190aee0bbc2ef884b109a387c714831f14ee07d453245778aee19b4571830915d919b6186831f15c115de5388a6f060a29b216dca65154e0c3455141418062003426082fb0c1e05045a880c7818e2b8456a831115c5050624a84c105f638ca035c1f303ea2a4a018c49509820bec281860f006201ac0fc8571009a050416d8349043a0cec70e83e503860de456e8aad152e06d411185df12110de618c802d156619dc54e434995aa0c64571433b95120c6454242db892a13042818571009a29b410e8a7514be06d41f28a63169a177c53381c3165907e60fc8a6b14e20c4453741f983f20c7c18c8ad683f32b6418a8aec80d7183c26084950062050417d850305d207e45388ae316ba2acc1bc856d14fe01ac57b41f985f61254174860f098200c40a0850303f20c7c1b983790ada2b8453e8af116ba009c68e8ab083f329b45ae8a6707ca298c02d849505d213042818561181215b42938a5d14ea336434b81a314c9050617d850300ee0ba40a08305061a3454537414194e20c241ce8aec80ef01dc538830315b101de17f830d14d500c6307803100ee037c063c0c715b20bf457640c785de0c14717407d9c362a9a03bc031092a130417d85030c1e01dc56a8ae3062215cc717407789820bec6184031892a130417d850305d201dc06c85271c4e182457384950982140c17482eb05960134646807d03ea124453d8031076617bc63186910e4e16542bb8089002e147a03ecc43154501de06c860f0982125417d850305d201dc53f82cb0ac201f4559805f0ada149c57b8c8d0d2e068c553407d8246352c6c4407785f60c141218611098201dc03e821f1b1235b203ec6090c22125403e8a9b15e601342f7805d147a094435b86b516aa157433d8337020a2ac40018c4918c62a9203ec1ef0282387a03bc49505d2130469c406b804e3472026c06b05b618443078ac7092a01dc534831f061a2b1455e8c73043a0f945ae8a7915062a545548027009a031a03bcc43157a0c1419e8ac480d7184416d806b14d2310c55e84950c122b341a184e9007e130403b850301120184541839d06fe2b1203bc17b02ea2a7c5548491097a2eb436d86df16aa1a84098850b14f20334541406b8c220d2454a804f00d629e401380770c1e18445638349152a07e455e82db0c122b3424a85ef0cd219b45c986f1175a30fc1fd8aa9096a2e8c565833b09fe38d4562406b8c2207e455e82db18da2b146d6861105b6183c5638609159a12542f7806b17460fec03e86f280d718440fc8abd098213fc5458aa900d6177c0b44a8b975a0ca603e86de83f30b6c24a83290c1218440fc82eb18ba2a2c1e18a0b07c20db2545c1f919a20baa0fccacd008e012410c8a8b153e07e44484ba387660ee4175804715150d26308834907ca2af21a4c61100a62e8c1a48aa897470b6c3088609159a2d2c27f816f153e12440158ba3180e29e21a4c2db0c220d2459dc6690cbf2e4c5d6434980a6197c5628c6d0691197e029837f1506033c1a4cd2114f10b6e3088ab90c1e2b1c3048acd05b629a45f986d70ce200b4712807700a6013c55e83e515290be6028807885b738943088609159a2ae4247860f158e2cec2608349158a036453c836305b61b3c36b8b930cbe38c471b8abd00ce0be271bc37d15962eb45548e358e6e36b25d6c4bd175938c60bd8131153d0d2624a84c1069238c4719c5730a0538c671286090c22183c5638b3b157205ec54f857d0346036c53c4e258c222ae43078ac709820bec7124e2f95ae0bfc5704e2d95722b7c5508a97155a088c0fa82509c5716542308c5897572eac0994b5380ce2d4a714cae307ca303c54e822315652cee59d8acc9c4f019c044474d88861d346644e2585fe0c645348c311579388e46f88e707ea23226a1c4431a85388621a83ce9c3f2a9457981f5158938762ef8c0e9c372a8c17f8aa09c33110c14682a908aa1bec37e870716022c1c3338cc90c7e0afc2df8589048e188a6a2c28d1a8e351437e8707160e199c6c385f5057d37061448dc0995303146544cff80a633fa62dc02b18b5329e1598ca697db00d45f6473180be1cc227cc4ef09f11cd602f87349c2f10b459e4e1591660fd445b4d4d854a353265bc443196e114a709c85507ea214260ac3f918293846149863e9c1f35c46694b0f851a2c3a706cb01055d382e25182ec9bef37dc22a4e0989a21212703c8f707f2233a021c37900851d366f8874c9a87350c22a4cb7996e1bea702c4431991380e028872c9c030aa45ba4165852e059240ec42d085220726ffc4a10a6d37f624b849b0429258e216842912c520162158429100935162218d4499df03fc67748fd824223f26fdc2e9002212126fcc0ab00452406139865491fb048c0bf4043893e010a47dc8fd1202093447d4df7968a044a677c44519de044a6fac22316c9304e31981e1182537ce25584e28fa70a2c14687d29be31b0422a4def88ee11ac2d946599a7e0a3432c4ded888a0a9c6f5c455168a04526f4cb050229379e45b83f7117937960e5884899e311141538cf08c8f1b0422b45a796022c0c0c982b70c8d))) (q (q (ReplayFast.packedGroup 6 0xcee043817b02da05dc0d9828304fe08f41ee80bb05de18c4319895b12ba25643118589088e329c3a4874b160e19941c584090c750c9606981be85c305ec0b681770e1607e452742db898e157a15ec6370c6a048416584a7090909460d4855e83f300f431b84230c6a107420b812103f20b3410c84a70b0a121425484c904a22f5c12986030bf229145ee8a5684a7116c5b58569064a28da128ca0904a631045008bdd140d086631b86330432279c4fd84b118322da450285611a6d08661668637084618d420e8417024212842c284850952132410c8a19143a17e45b542198916306427285f914a507e631b863303f2086417582db0352282c12889e9057a2da42638c2884a328c41288c8885b70bac31982e113f60b6c5b442eb895e12c44f542e18c6e18cc17084c70aae15845b48a2285c3296c31985f908b60b6e2b0855a857b27ac4f489f70bf203c210cc03d0c6e18d409082cb094e121425484c70432279c4fb85f908b60cf42b489ec84330864129860308b615a415e86a5067a289215ec33d1475094e50485f708b615a410e421984a6017c10c8a0114122f746208a0684332f5c15e8219148a15a439642bd86822f741748a5706e61cb42b48a3884a727f45138bd717ba28b20fcc1f913fa27ac51584b716d630645eb8603141e28b45ee8a2683f329542578b6b0aca30642718489144607e402f8be504a31a7c117c6dd1759087619e89fe84330cf451941f993ce27d43018bdd13dd076e5148a170606261a0b5c48b0912286a08ec3971c2d03c624583011795039625f84cb030503561da848f0b2901f625884e480ef0aa42168d4480630fdc2148d46805f0a4c70b40258c66354a002c24d1b69000e02686110c12183c2f78031000a0094001802f02ea037c558402f8c1e0014017806b80ee0d24536402f8062182402682fb09fa0014001860f00ee07e4017821d00d62d34533406b85f600b418c833b15f22acc6458b6f0cd62a9c5aa8c62805f2b7c5568a6b15aa2dbc10e8aa1150a00ac645868d18c5000e2f7860f0c1218440268031000a00bc0128ad700d62a1402b81b101be01dc5358ad507ca2a5c11186770292000c59a406b843a2b5406f8076805f17bc3078609009a00c40028611004a00bc18c82ff00d60f940638a6d15ce05ec24783b500fa00e40fa8c630d161a442ae87270b2a118428580d5150d01ae2f7860f0c12013401884fd000a1844012802f05fe0c6417d80e5091e0ed4035817b03f2298c536821d0446016c52f81b102921a6434e86d10cfe041400186b905c103962f7860f0c12013401880050c22009401782ff06322b9c5798b5314ed01ae2f7860f0c12013401880050c22009401782ff076a01ac03e8a9903ea03c2035c5ef0c1e18240268031000a1844012802f076a123c18c806b007207d463180f10d161a4454d855d0e4e08742ca8a8108c2142a035c2fb098230c4532402f828a2b6457c8aed005e01dc5388ae307ca08741bc833a805f05ec553803918c61a2c2ae802f07ca2b8c25e850b01aa2a22017cdf51539009617d838d03f2031c0bd817507ca00940178ad915f22a9c54e80390446016c631868b0aba2f940a48af7036201b4544402f86222b7c5508e2d152e1ad4111805b0cf62ffc5b24025955a0c4455940058062183c002802500d600bc559406b80d60c14072857702ea2aba072cc43063e2d74533406b956200be0ba8b5d0aed0096017800500620bec02684950c22182430785ef004a15dc01f817b09d20bac1d9843500d62bcc70f8b09078603c454d83e306d901ae3078005004a15dc274849505f600fc1758435006200bc304806b15c62c24307860915f205ec5538491009a03941f18a9d066e1a645aa8131021e29fa072c3c306da13a2035c60f000a00942bb84e9092a0bec01f82eb086a0ecc018817b005e013430485ef060a2b9c55181f50922039434586910aba1c9c2ca846118b22a641f1806b161103960988c0714f501ae17d8577007e0bac1e1836c804b183c3048005005e047401282fb07ca03940268495098217bc0b58aa702420f645ab83b301e207dc0358a9082d7183c3048005005e047401282fb07ca03940268495098217bc0b5831f154a04841ec8b57076603c40fb8a8f00d70b2c035416b805e310c3078609000a047401282fb07ca0394165804d092a13042f78a6502420f645ab83b301e207dc530806b8ba20f8403584848283159c34b40f18446094435a80f10aba117a08ecaf915e60c7c6218a76804b0134307800505f60f940728223092a17bc0fa8491004a0bac1d9825101e31adc35a87250aba38aa072ca9b153a0c7c6218a6280d70d6c1e54025804a2d92017c0050596013424a86110c12130430782790c6a18dc5238a59147a121418281210246202c51889e513f20f940fa85df13c6088c3f0400585960bec24a84c1000a18d431b83731bf5001617d8005005e001417d84c11a6100be1f084950c120bac174837106d20f2c584400581be183c30485ef009a00c427e80050c220bec5d3817e801319d434d400598da0bec0ba8b6f05b6050400280471a29001603580e5000a298452e802f17da2d94348800904a50016015800518c503965388ae31522014c633400985461a4439386790d1612440a285bf000a263c4c88a6114ba0af41dc80f10346) (ReplayFast.packedGroup 6 0x108c31a841d082e18c40908557098e16145158d1106e6290429b87051ab229443068dde8aaf0af42af84c90aad157e15e8c6b09a5155e15e8b81035218cc26985038ade156a278c637050a09fc31984c900da06fc2af44ef88be05e452744e9857a1324524819d00a21a5c63585671469117e048845f030d12de31a86330bda087c274445f896e282c048827f0506140c27784c109e208f422f88cb11460934459445f8242126c247841d084205241ec855713d628bc1f3870308bd155e18480491a2a28f2281c1210936123c25b8a0b0c6e18d415e84851462288c181850314b61a944fc450394460c0c20b84210a06182430784ff079e1ffc52383b514b1140e51183030c6a18cc2f6821f13f213a65938bac896f02444c9448f8c6e18d41668dbe88cb18dc211841d082e287450782cd0b09118601380291329117e1e28a2c886b18c42f785f10692281c1e28dee87f701441b8c7130cde07da174c9ed13d231ac4f5421d8c6e18cc69b41f9944e285452084c9057907de18d8bc682ef28fc1878984829328c4074ca230606264a071c0e3130a289c1818a1481c7038c4bf830d141d038e17f8319130102460b6817701d20bec0a482e90122326c07180ed883a10841f440e385f60f6c1fd82bd07b22f741e380ed13fa27ac07189d481db0f6c1fd83c717ba0bac18381f901da08742ff89f5139a2d9c4ef40ed898e176c17581f70aba1c2c07641f784f20a0c10b8371086a27044fa81f711350dc64f38a0506e22f9221ac05f066e2f944ee43fb94620c045114369879216ca076c1b509c10246174841d084202441f840e3945a2f344e2409185d2107421083eb05d20524074817702da037c03382cd007a18dc142842304fe18cc14184210242036406981bf0122008c07180ed07c210d41b483fa886b0b0c18989d713da27fc4ce89b500b6300408d803301162e821fdca1113620e0450c43e1894e2eda1e5ca0b0bf2296a174c3cb07ba03a417d83cb07ca018c0a4817702da0ba421a845f0ac20fec4f78a01148a12c42fc8b6307c1117e17d8461062e2d8c22f4461850609fc11e82fb13de280452282250bf2257c2b28c2f148110d617480e907960f94166814902ee05b40bd86370c6a04842f78623094a121425484c9086a117c18b8a410aca0f8222fc28504fe0704141823d143a27a44fd8a19044a15940d98940886b17bc2b083e107f70c5c18e80df14210f864f78a01148a290450a82250366122c38a814a85d30a0c13f816d02ee0f2c1f2823d029205ec14282bd0992070417489ef1402291452082250bf206cc312894285d305b41e582bd099203a417d803d094e0ba41f7817707ca05240bd831d01be0f821f1c5f70c0628221f0c28504fe0704141823d147627b44ff8a37157e08942b281b31282250c2938aeb02850f2e0a4833b01d10f0e1e183070626283a1e1ca250602284219dca3105c30c1c128c0df147907e6244816b067a28e20dac56514a905260bd8a4e828f18dc319836881d305ec0748149028e28a20a4c0e902f60b840b6865f13e1051e074817b05c215740bb8a0302da27c40a389db029226e402b807f07ca29320a4c17b02da05dc07482cd05c2157450189f10c6e108c20e841702420cec52484b70366052c25082250b0a29320a3c6370c66016c62c822317ca12a40a48251149103a61708b930aba05dc31b863301d2051c25881f9036a107421083cb13c20f0c1f443cb883a10842df83ea83f32e2425881f913a626ac1e589e1044a2fc40a589d503660cd403689dc87970f6c5d689d483f312c431b8633036b016c62c8bdb029a2f945028a0903520b6a0a3c16d01d20b845c989d1028e0bac61f89ea828f03a40b689d102ee279c141827f04760b840fc87110de21ca4142841d0842051c26684c913ee07044f9822707d60cd449f81b50795051e1f082cd0c6e18d409082bd090a27a425289f50bfe051c4fb82270af217320a3c3db028d0f8616686370c6a18cc09084a9095a0af424289f713d212942f683db13ea17bc0a3c9ef076a0fea074c16d02ee07e438686d1028e12a425880e905d5051e170855d028e0f845c483e307ca2e4c2ae8b8905e2034c4d943e382ee0f8c06989ae87c70b842ae807f01a626f21f0c14702da0b845c983e105e227aa192c637050a09fc31984c7064a157a1f0c16d02ee279c0fc87110de21c34368827f05060f0c11e89f70bf203a423583e113820f8c4f483ef07660f741fd89ee87c72e741ee89ee87c3018c5a340e982da0b3401e86370c6a105c2108121057a12144f484a5027227d45e789c101d20f7460d43c3859a18dc211841d082e04842508584828f051c1f282e10aba0f8406983c287c305b44f580590797034c4d6414782da0b842ae814701a60f0c4f5805913590f0e5c4805f13650dc64fe805f13cd051e06981468677021c0364147867605b4142827f037e051c043887c828f051c1e1433b850609fc0b68177047a0b842ae8637050a18cc19d81bf06e20f0c5c481b306d226ea1e1c6370c6626b40da836913e50cee166828304fe05b40bb823d0c6e0a1431a812106760dc40e08379899212842424371810e24fa19dc16d0c6e18cc0d4833b13ee06cc52983698992157a19dc28304fe05b40bb823d07ba18cc1a4833b010e01b44ae854513e50d262fc85f71401)) (q (ReplayFast.packedGroup 6 0x1b406f843507860814031801905f6023431b8635083a1084090831109361214235850507e110d606f82f700da0bec0468c4516ae09fc142806100ca06fc31985270ab610d451289b309b30e04515443584fe0a140df86330ab610d44da848786fa26ea21ac6330ab60e0c1bf8a368623285c17e8a3485ef0bec33c4205840a0bdc51382fd14650bde18882ff144908165078a11060a2852036c2fb00da13640dac08d0ced01b617b85bb00da285c0bcc5bb0242129c19489f1011a13a4622406d85ee0bec1908323040a01b42f78487057a136c2fc85f1086a05e40da44db883a0b3409084170c6e108c2538585148a087451d4487942a0ba41ed8a1c85d317bc2fc85f113f605e450d42ab859a18dc211841d082e048450c84a707b216141e28a530be22942036c2cd05de023431b8423083a105c0908a23094e311c15e83d9065216140f784c907660ba40368a4114a60f1452885790b2a1c8c2ae8bdb07ba2772036c2bd09520aac028870b0aba0bbc635806c840b0bdc16682ef05f618dc211841d082e048424384db065216141748a23011a09fc1418c4707b2081410585ab078a08f45008a4509e3089449144d985ee16ec17d808d130e25fc6228c4716ae0f64278848909b2136c4c585270b5624d2278c12105ee25fc25382bd0992262420e82cd082e18dc2118585131a16ec4c384f118d6260a278c2fb07b20ecc15e84a9011a311c0f7831d0ac626141e2898b0be215e42ca87250e1a138217bc2cd0c6e18d409084a1090a0bdc278831b0242128419482fb062e19e44bd86350c6e0b3424284c9083a105c2118585131a2614046827f05060f744bc8245045219b64c4897b050a09fc3364679811a314a02bc56500ae1a5a278c08d0b7613c44c382fb0cef019c62945bb8242126c24744f186320bec046828504fe28fc1ed8a4d07ba276c2dd8c0f13e208a42788a490cdb07040d989088b770f6c13f8283169a0912048ca27043a283a046c091011a28c22abc04f03ed0236090808d09420ca2277ca2b13fa28a451785650bf2321a194c6370c6a0b3470441a5885a38620b7c6370c62368429881a506c225cc0198d24812302444c98329011a05bc5274329861e12bc1948d18811b02344fc43e1808a31d21e3c41d0596048425384170c6e108c2c289f706420f1c4f781ab07c227d44e08c410e2619bc03a83dd13a10f1e19082bd099227cc20e82cb0242129c20b8637084616144fb85f718e22daa104c209043a27b2104c1ab13ea12241878053057a01241be8c4b13e61c2c38984c7172619bc4fb837700f2274401489c104120f1c5dc445f8c6a18cc6c7422f86022f3a0bcc6350c6205e20fcc6370c6215842b48d2b13050236048808d1325046e2fe8b8c811b13bc046869f02360c3c11741b59486087451c411b811a1574385869f0cde1a6436884ef0962117c31a8631023606d42ab82d3094e157c10585bb1bbe0f342f7866d146607e41908b6a8cdb18b44e7455f857a129c16586370846107420b812106ae12241028a2d14860c842b4858508b617dc52b41b5836a155e2ab816b00a2157c0fb8577943617f450a455f896201f42708323063615940fc45578c6a18c410584a50b760ecc51183fb89160c6c5fd41b5871a18d431883fb040a082c6ef85ef036a116c17d8ba687f712c431a863107f6082c6ef85ef036a13821fdc4b118d62e9c5168a2705f634ba08dc08d0aba1c2c34f866f09de12c422f81210356046c16584a7057a0fec10e835687f701442448205145a0c846908327180e26921abc357064232121abc6370846107420b8a25147216142648a3b146e17c4155c56509c1046e22f81ab011a1574385869f0cde13bc0b5811b05560c8418d8a10855712c427182ab0ad22842155c051178d046e22f81ab011a1574385869f0cde1a64368805109de12c431b863102360bec1968a0f1a4200b4692899b06c212840d28536823705ac511831b17f613941d985ef0809023602884ef011a0bec190832306360c3c155811a80db2e245f2806c85572e245f2806d043a283c2788a1880db28dc512806d136908760248d10836b15840da821d146108162448a3918d628b20d5c6350c62082c30c8dde82372f940fc408d89de117c046811b144600b4068411b89de023408d83fb00a213bc046870b17262f945c081a91432051c5d68a0e823705ac0288be50962308410f8b810352138c27285610bde0aac6208357005a0b0c5c081cf035601445f284b11842046c17c866b0cde1b44692820517f50d5e31a8633143a1d1450c42ab8c66156c52842058c6218cc2c6858b08d20d5c0c88749055625aa068c48b0c6a18c410584a50b76377c1d985ef05be2ca403e408d80a213bc258845f17ca03440468a370ad20814105820914a2272c24480290a07138c5dd82f8840b01445f284a7059618dc211841d082e04841028a530b0a2a2c515420580a22f9431a8631040a268c690866f0e26310422d8a510bde377a046c4ef08be034454582bd098e13245c486350c6226cc5178a2517b615a44ea808d0cde1c4c620845b145a17bc0bcc20b1bbd023603480511a4201e44cd8029011a2d844e240d189de2e240288be502f21c4c3378d2101a22e040d486330a0503464dd80d1134505e60288be5057a129c02482cb09de117c0bc80910c6e) (q (ReplayFast.packedGroup 6 0xdc616686370846107420b8121148612842f8858514890cde033803d011a0cda1a7c2cd01a20e34071808d0c6e0a1431a827f0242285c09f84a113420ca4242836313e2132452481c1036621fa19bc3350111051e0d48146866317c42fe898d07b62612068c0d1147908660d481b302ce25ea102c0371461034601b8a3100da023431b863502420b342dd80d1142e04fc25089a10652121401989f10952132452481b302de037c4c3416f80a2317a068c2cd0c6e18d4090837901a1046e39d8b29023503460b780d10c6e18c46d0839d063d05be01b806d011a0a1413f812114321284194846513d2070417481b30e322434028833112fd0346166806d011a18dc211841d082e04840b78c19027e12844d183290b0a00cc4f9821914a603446208a5082df1c2c2ae870d0da20b34036808d0c6e108c20e8417024205bc09f84a113460ca42c2803313e6294c5ed89dd07ba29041db873b040905be38686d1091601b40468565066e24ac19884a103ee05bc1b0802d05b90d1e2668cca866f1c2c2ae8337059a18d409084d119950cde142827f038201b404689f903662e04486833113250c7e31b86311bfd0c4631b86310ada14c210ec637050a09fc31985550ab6132c0df421786fa29520fbc6370c62373201bc0371445076e09f899e82d7023409f89a4806f05ac01b8a3c82d702340b58363027e26a20b5c08d006e038c429409189f6355201bc08d006e0fcc1e184af02d631f402c85ef01222e744e7409182d6129401b808d18fa048403680911386037c1f982ef069e25fc0298c1d0cd22e4c10e8c37143905ae1e184af006e0fcc036816b03b615dc272870b1726037c68c897e83b70f0c01b8cff03b60ed406f898a83b700dc1f98421082e0f3c04882ef00da023449481ab81be0d3a02cc4a5042d00de1e180370356282c2ff8489095e01b4272870b172601640ed4037878600dc2458a22806f06ac036808d03ee1c3438587130da215745c9866f148e00dc503805913160c7c4ef8337086a27d202cc4af1a3100de02c806d011a04842528c7d006e28744e1821d068e25fc0298c1c843b157431b86350c661f144988485099e131c4f48a190a8a322201bc08d18fa129403686350c6208742d983b305be00dc0198233827e265210ec60b14b507de52384af035601b404686350c6229642528c7d09ca17bc2d983b31446282c4e7803705be1b3c36b855d0ce207dc4c9831f13c60cdc21a89f883ef014c0fb41ab948e06ac52c805914b6291c048806d011a184c10e823307762722119ca17045e27c45e7865f0d9d0876309822f043a27e2117c6350c66133c11985ec843b06ac036821d175a1b6c36884da843b02341dd405981220bbc188856100b208741178a3f09360d3a117c21d00b20c442b084b9012201b404681ab068e288c1b889871316122c2f884df0e1a1b4411789770777128426c43718622288c0488a4f00a612e424583710ced087602c8311043a288c0d584b900da0234274831f0786122c2ca83b307c20eec4c586770e162e4c60146778ac201b427143bb8916158425c85f10776137c3858b931a3225da2cac08d035601b420b8421094213641ea88c489d310742df842106ef0bbc1f8405986220244036808d00b20e7c51f83490b7e189449640598786288c1888a0b00da12e42b08b690e162e4c1bb848b09d21c4c33780590706035c4df405980da023452a89e313f20c7c39b899300b22f1a274c05f0e2d126e01e8a15091612e4036841708422de41e78a430be2137c386870b0da22e4c1178377138e31d44ec4059811a014c02e8059136e25d44d5831f807a0d1c1214311862202445278a551446122c036808d0c6e18c4319813f094214c46d089a906c2067401982dd0d9e1b4c2ae8675013626fc39b855b13f206a46444311878615941e18a47011a0c4424d81ab063e24d224dc091011a0bdc49a431181220c4423583c3097216fc036808d0bde126c0b5861f09be1c3436884d909b72964511822f139d13660228c68893717bc188846b078612e4036808d0c6e18c463e8a23139e122c01b84df0e1a1b4416e83610a6110d601e834718a10f0e0488a4e86231284188431f8b7e0f2a188c1210c6a18dc242808d00da18dc318853107361f1217bca4f0be2296210ec5bf05de052620e842107cd024624d80910736052210bc08d0c6a18c463e8ca50b6508165288c7d1395024610b808d093602440368637050a18d413f81210f8a121426281c1040a27e210bc08d0936024452a4205836624320edc0df132501b617d820500da2d5c10b41498c6e18c42b98530812312fc641406d840a01b417d809107b20522071c08d0846105c09f837a81230814036814901c60244102806d05f62fbc5d3821d1302289418f8a2681c7024417d808d01c6141c09f81da843b08744c1830513090876184830d1465085e036814883b7023421184170a4e31142b9837a81c70244102806d011a105c2108177188e2e7c071417784f2105c14184210b560f4c30d821681230244102806d03b6261c514830d061205dc10e8a34812301b410282f7012226041858301130a08744bf409180da081417b831b061e0c8c04842f79732260c1878a24840b0bdc030806d01be006431b8635024210d41e18205144a26cc514849b090a12fc26c420585ee) (ReplayFast.packedGroup 6 0x113421241778b460b2c1688dd880d70b2c166806a82df11141568df682d71b8c1b2414185520afa09fc78f07ee1e7a071c38f0f1103561c78395101d034630b85b4811b11ac23a8534811308940d9814a80eb124401c8bab01a90166027805880db12342714059805601ea02bc043183e0442024c3630d1d00b62ff8b64805300e416f4001805228f4016800106e60e7c0fb40379416180c527402d974e0002014c001011a31140248029005a0d045ab808900c2019c293821d006d00b600082bd00b2133c26384cd005a00a40468c45033a034c06889b313d6015c515405980b201d401684d500020af40468c4700da10742108aeb01c624b417983e681c70d241f18a4480b301d40148001094e023420b842116f2016204dc25715d501d60148001057a129c20e842107de2e5403a84cf07cd01d60008c77094e00a45ca83ef005a135415e808d188a0a1413f80750ad2070426985270c6218cc49b89110a8a176c5208b37126a17f452840758002129c0148b9507de0af420e8421098e0f9a016c029000202342538c450596105c210802d00ea0d0c1a08a3f01362de426c8a4b07a6272463b83b90a4e038c09f80d3043904fe4f8828504fe070452485670366252a071ca290c6e18d4071409b8052000403a8343005a28a415e84a7059601b431b86351406026c4f880e39752076a03ac029005a000415e808d188a0124036827f05062d5c03a80e3145227f429384bf098213145158a2f047a27ac2b3822512ad038e04480610a4e0874068409b8d4a0df452684c7149101d600083d916ae00a4016808d188e129c622804909b202240308527043a01d451489b90706292203ac1770a0d00b6000832b036900a600084a7011a038c04d84d9027e00b40bc8001057a12a40368a29138a12fc2628029145605ac4f5402d827e023400084a701361364623820b01c60e3415e84a9188a0674165806d0c6e18d40908141145a271424480290ad200b41ab89eb0e1e1c4c5d486a70cde28ac0e98d0500ea06a44d989d5046233720a0c1210002129c194813f01360f1c00082bd099215a40468c47027e04842538329083a0b2c20b86370846161404d820b01c60e342548c45033a0b4c0368051040a01e433787130abe116c1938697055504fe0468001188e026c10580e3188a067415e806d1302262c2dd84c9130e15a44c4833104321caa04dc0e300020af425382cb011a18dc211841d04fe105c1418121013626044be83290b0a13244bd823d131a0894336409b81c6000415e84a7059601b431b8635013613142688ba9099e13ba04dc0e3011a0004622819d057a026c0bc8a2913d612fc02881411455026e0718001057a12a4036808d027e026c4cd89fd13d6009c2b4816f00a21cb40d98a2f098e28aa04dc4d500020af4254808d188a06742538049059601b431b8423083a105c0908585099215a404d81f9140a05ac4f341f983f227dc2fc8c7104a507e6028872d0d2e294a0edc37d1491038e31b8001059618d425380e31752085a071c001057a129c07181db03f2159c4c384bf1311076e071856100020af404685690ace076c524820913e5076e00082bd095201b40468633097e27c409f89a1004e2f440b740e380da000415e80e30466014c04681db097e131c4f8813f01362e6a0edc1db00020af4046837d1492082609f84c10412294c01387348467261c25f82e881c7038c11982e986fa2622119c08d00da014c0ed8b3b00f2009c09f820986fa268a0edc37d13e5038e26a8001057a023403684c701c6014c0ed89f7027e026c03c86d90cde27bc389820908b617e44f341db80020af4263820500da076c17c420589aa023409f809a83b701b459d409b8002129c036808d004e118426c809a81c7000415e84c7011a311c036897b131a017c396897d0416262c620865f0e1503461bf8486813726844cb89a71c06266202cc4d907a500de52a837d146100b625885690a05000601682050b760b3400080d1071a038c036808d0c6a048409f84a103ee0c7c6658329099200dc1b189a11346265c2458d26806f048410284a1065216ec000803700da285c02c846513d20ba40288718805b0814068838d01c60234142827f024200b402c84a10a720ca40e089e90366243a016c2050b760b3400080d1071a038c0368635024200b404d84a103ee0c7c6658329095213244f88a4902d706cc0b7409b800200b410280d1071a038c036848b17221b4438681f702d615846f94001806e00042dd8a308003000401b8a29006e283c068838d01c601b4046813f03ee0c7c4cd8561033a00cc1b187470da61b4433a870d013626cc0ed8737183228aa0edc2eb17150006068838d01c602341a7800112fe04fc0fb816b12e615842558b8a8003000402c816b859a03441c680e3011a18dc31a8121027e12840fb84850ac212a42648b8b1345016616686370c6a04841bc8a18800303441c680e3006e01b409085630002128418f832908ca06744f482e903661caa000c4ab01a2158c036808d09160cdc02c84df0e1a1b443a381db076e00040b58c7d0465076e0468423083a105c21081da800301b425580d10ac6122c19b805909be1c343688747011a048439d8001027e12841948d29132d016616680d1071a038c31a81210bde01641b885fd0bee295c0fb8347063d))))) (q (q (q (ReplayFast.packedGroup 6 0x44f286350c6207bc0fa8a590c2a36ca076c08900b6000413c86350c620a0c07680f103f3125c1b18db281e304fc52d8a0b000209e41418a59042a03c40ba89f90bea08944a7413f8c6a18cc6c540f192262454126891a81db022402d8001141609e420b82830842185452c821501da00ec19f89cf14460f5460840ed8026183c52d8637050610840ba84f91a1227e2044c01300b600044f28a0b04f20a0c527808907b628c40e080f10bde182c0768b59042a28f45118569060e00fc4a887e319f61cf2078ca0b00b602240e080f1000218d413c86310c660a0c2f6813f08d637bc0edcbc50792084a0e0c00113ca18c40f781f503e629644e7860b192d03c6527805b01120f6c51884af00022794246863101e204fc5ee8a2300720c04099869316aa1b54386802905ba138c1d983610ac22f8a09fca4f00b602241ed8a311416000413c828314b208542ff80ed12a60c1c51e40f18026293c02d808907b628c400089e504f20a0c2f7860b01da2d6410a8a3d144615a4183803f12a21f8c6a5873c8113293c02d8a0b0796022430f80f117ba288c31a86310382273c1e4813f03de353a09fc001027e27920e0c00113ca07cc09fcb59169a28c2078ca5b00022794505827904fe0a0c4fc8181047a089401d89cf042607cc4894089949e0f2c52d8001141609fc141808913f2060411e84f08113004c52783cb0c6a2d3451880ed147a02242b48307128e25bc4b081cb0aea24f42908d1681db03b45aa870d01e20702076c00113ca31e406d89a88113004c5278001141609e431a8283147a15a4183896f125a25842ba8151129a34f410a405b80b627e45a68013024618dc31a841d0c66108407683e7099e2d2c399848502ea309a02dca47141602244f1805b1462076c5f4405b8026278c02d8a0b044609fc1418145047618dc31a813108be133409f8003092a1fac242413f828a291c0008a0b0c6e293c0c0862717be1f0437c8a228263107421083ea8113291c50580890d321a745aa86a9027e0f9452d85fb0976089400089e50b9a1174098814b81b226a209fca310292052c52a8383027d076e18282ff147a070619e8a2282ef000431a8633121224fc36680031b15052e0a28324828f18d4319874505e20c2c0018a4e8113022451884bd0a1604fe06989be81130f9452d84bb044a02240a5814714a9038e1ef89e281ab09fc14185bf047a247a063c28104ee084a053c1a308f9028600980a11bf1027600980a70139030e00984a11a2d02466538689170501ae1238dd480430e4c3234013804218cc009843905bd008600981db00420fcc1ff83fd0f2a1eb403584570df62c0c58083790eb21e7c68782af01761dd4675875e80d70e34129837c80431eb43ac8013041603ec3ca844100d60b343be878300321b0c37d83bb01c610ac0bb87e71b86204a00ccb03160211640e08cc880270064048839f0f060af406180910042004c14f8d8301fa07e2061c7a70f2a00642208091073a20141c6839f018e114437e8b0f0ef9024600c87950122030c3be8441103a114c37e8b070f4e1e5440e8dd081871df400c85230f121e5400c80c30123024409f40c38f1e1e5400c8523100a11041c7845501aa38042a086fb16023324259862b06aa0b3416082cb0ea21d640868cf10822030c05f8383074e0e946678ace81ab0064174879480331e5406a8019027e1e3c21481db0efa1e643ac8cf1017603143b581d1198e1d9206ac77d059e1e5416880d50f590b462148805103614bc1a340d5859e10fc3ca82d105a6351c22a83f3018e0e3406a42cf8f2a0b3c40e87fb0fe62dcc3db42cf8f2a0b3c3cc42fb8cce0adc68182471b6d0b3e16887a7051a047417d878881ab0b2c166834d07860b3c22a80d501b20dea169c6fb16020ee20bbc3c302ee0eec16943c387762012071c0e308a905de201817687770e6c12943b98efa1e646d887ac876f02b40d343b5873e355a063c3f3018d0dfe2c68e1086f31eb4653876a869f110c21682930557198432041db83b61e52048c3f300d602443c141db8efa0de40ed82ab0a720d3c3c4437d871e0e4c3fe43798556038a1b8c43f0b460da607e811086c70da410941db83b60ba617487ac86af0e3422a434f88563802155c2ab03b50d0e535834314d90d2658d8cda84a70b3c1658252868f07443e64343860229ca1a0c0ad02210cde15a8cb683b711fc23c81db0aa90b4622184450f7d076e319847f08e2113416881db0a61094e21e825286630a345a743278572071a17dc2cf059602bc21e837b071a385a174c01905d211340ed42e985561e24169863305be104c2208ce5071e0c9c22a8b4505d10af617d82bc8657115458786fc864f10e41c784410efa115437e8b070f4e34fc3c7431f854e0bf65bf82be85d70e3c22a42e98f762e0c3ee42df889a2c52169c42d08562052168c43d16290af6202806a80330b34010801905a22e1422685d702160fc2134c24f0b1e0a343738b250e8609a469142ab859e0b2c21e839d04a702bc1bd4233815e059210ecb0d1a0508666818b0d19a9085e21e80af0221082e16582d107a1082621f80dd040b0a7c08841f9887e037408841f788762d7a0edc631087e2c520e9ca2305fa094407441c181fe16fc1f640c78f0601ae03582cb059a031a035c0df00d506d661183be82f3) (ReplayFast.packedGroup 6 0x127c5db404b8d162d542ae870d17b631044fc8a590246128c19440358002279401a86350c6204cc5f681ef14b218645e04039806e0f745234029806e291c0168a5b0006288c026804b1326013c0288a4f00520f744f140298aae12b400089e5092600e4318866b0cde1b445aa8713005204cc62084e5076607bc52c85ef08dd0146261861b0689013e0258993009a00044f28a23092600e401b8a4700a2293c1ee89e3009e01e433586d105ba0d8401b8a470006186c26186370c6212542808333062214dc2b089f914aa067434b40518096264c51e804d000227945118039006e291c0168a5b095a15a45b487130cde0f7403c804f13c5012e0268a230096293c0288a3d009300044f280490295014600089e5185e036c52a8c4f13510136511800113ca0134527831b0626264c51e8c2f14aa036c4d48c3109a227e42b281b3014d01365118037148e000c261861b0096264c18a83451479012e2618a23006e291c001800113ca09e420b82830842019c0be803b17a6273c10d8a5907aa246201bc02d083a10841f983eb006e00b452d804b18ca293a025c00113ca288c2498039000618d431884ad0bee0c5c08d8b9d171a29644e7870d041a1b4401483b31a9d00de01b84c3149e012c191831d04a2264a025c02d006e1344261804b00e200044f28a4f091a27e452d8d1300a21c34385899316aa1574026404b87e604c201bc3f3005a107421083eb005a296c01b8a4f00022794246804b1a261c2c2ae870d16aa01c4026899300a227e4091849f0651014600089e514b6293c2468d130e2619bc385855d095a01443168c21139e087c5a3404d800600044f2893b13f22e2463c89bf019a26a2025c037149e0c8c18e8993067a28f201bc6370c6a12645d78b50805b000c123802d149e013409f8037000618d4318885104aa36cc52c88cd1632232a01bc02d149e0f6c52384cd186618dc31a8067175e264c24c8319144500b6266802d1862264a016c3e513c6000c1ed8a4700022794015804f064601ec334855d005a17bc117845f13f2087c6e3402d87b6291c1f289e3000227940158323009e01ec3378713091a01f45a689f8800700044f28a0b00b6264c01680370006293c246804b00b228c422f83db07ca291c4f18323009e34b44fc81891c390166000872113c9012e00089e50006293c016803700b6264c0258b4d0e4228c2025c00314b6012c30f8a4f141600044f2805b132627e40c28bb301aa1a6418d8b5514462e3c36589ce8097000c527802d006e016c4c9800113ca1c84518804b0312303a025c037141600044fc818509e1000e0168037141600044f2805b132609e4141804b148e000c52d805914b2085431081f50af2254c3f4870900ea0c344fc8a231462126419440598026016c4c9804b148e00044f2802b0c6e18d424b8059090a123c2628a31192227e202cc00314b6016c4c98a0b0096291c01680370002279409189f9044a1c243f581f30632273c3658a228007004c0168a0b0002279431b863504f20a0c260813f092a1824001848514b208540fa87e2809700b40258a5b0c1e04fa025c013005a012c505800113ca016c4c9802b0c6e0a0c21080590c2a2964631868b0aba2ecc4fc8123098a13e40b440598026282c078802d006e016c00086370c6a09e414181f9042a254c4a787e9044a089c4fc89e3098a0f742428a31093203a201bca0b0bde00dc09f8a5b0bea17ec52c81f9148d00de2f78a0b000218d413c86310c660a0c52780370bfe0f2c5238a590bda142423581da805b016c4c98069149e0184091805914620ca400089e5141600ac10f802d093a2962034c061024601645188329141600044f2805b132600ac13f8283092e126452c8a2318c61a4c36a8bf3148e0f6c1ee823e80b3004c03081230c6e18d402c8a4f098a019624a848480b30bbc0308a0b0002279402d8993005618d420e827f0c660a0c210830f091a01944f1823f00b21c8433585ef16aa1ccc0e0813280cb00044f2805b1326018411c83cb0e41018610f800113ca016c4c9827f050627e411e823b07ca28c45f8869f0cde316c1ef8a46809709fc141804b00c2042411d40618096016c4c986370c6a18cc0ab807302c2056c5188baf00c2293c1878931121a024447f4061941600044f2805b04f20a0c24b84991bfa296407481f5122d012e02d841d0842012c039806f07e201cc51889930002279431b86350c66133c5d785ed092a17bc3908a4e8097004c0258017141618dc211841d082e27e40308a5b00ca28c403883db08be16144f18a47092a189c2518223149e2f7c511406580c2296c4fc8a0b0c6e18cc25e80650d3e322462c81a913c601a44df81b705b62952032c9f9097a018452d8a0b0002279402d8993005619bc36a8c5b148e019452c8c630d16157462c80e280cb18c4319860b0a122fac09f83b314460fec5274061941600044f2805b132600ac4fc804b182e01fa02dca0b050a107413f82830842016c030806500ce018c4df81bf13f2278c11d81b1044605dc1f8405b8002282c13c827f0506016c04480f101da082c3078615047a08540ba884a8417282c02d808901e203b40008279082e18c4141842103f2296410a820b1a7605d401d891d12360f545cb420b84fe0a0c11e83df047507e6000863504f218c414181f881e3)) (q (ReplayFast.packedGroup 6 0x76146824f043a1b9a008c1230242008412380fb0b12004412d82590c2e060c06c801d0f221de40a6817d0381007614f8176802303ec0108473090600442da825f029e0ae415b817503521d543cd801101f611cc24185b500420a7c12f814f05420ae415b817502fa091c15f86c316061164222811500aa1b2436086c50d562c042c48117002e1e1410b80ef0eda1d8c3a987a90ed207fc1008cc90c9617042e280bd03b204b409585431999005e21582ea80231de401080fb040e083410b82550b12091c0088017003e00740d987d303a61ee43e788210432201a0e9c14d03830afc3628b070f4606de2168d868367008407d8255048e16c40d9828b0ec506ce0a682bf0d921b043cd87910f161d5422281a28363343c6d28cda83531f3c0e587d883470fdc053414d854e0a8c3d840fb8ef2068c01082470ec60a2c3aa879b054e340c3628b0719d21e443d1842d0cb2361c3c5814d052e03ea093c42d08a503ee093812101f6086a0d1c7790042096c12c8247002e007c085879102fa1db43b887551b6a1b0c3628b0703461e2c0548ce90f45068e222847b0246005c090843907520ffc0b083cf0f52340400c417d85120a2c3e441758f661fdc04887d68043008447e80870efd05ce21f8204804305cc3bc879b0ec61e4447e80d302ea0fe41458771000a00843644175824a324c0e5876882e7372427e88fd090211cc0b98ce90a6505ce06980d9024604940ba8273037e05ca0bac48108e605d429981778022007c1b84175890211cc2d2853282e705cc3e387d703a21f6a0b9c1730f96073c3e84173839607343f841698b462c220b0c44d1b89053e318829f0d4505363cd876d0b1e1e8a0a5c5e501d1052615b8193038a0a6c14381e703d201640614147872232b209fc54f0ca904f60a88ae882670e5463d88d480eb071403a81be82630e5470b412f8092034425f834a823f177c61a411b960a044a08cc591078104162f285e1009103c622184290cc202a2061c193018503b60c98b41018706fc06181a681d3113432640e7887e33a406a8de281c72c0c5c140db99522e0a036c47504ae078423b846b00d9035619c852b0a320122025c4c70a1a012a068c50d09920122066c0e70442047c33e8104814f10a4229408f8a1e023c1af40138026378204fc0131ad5023600985988113004c61e407f8026166a03ec0131a690096009802480f7004c2f140798026301203ac0131a2d01ce0098d3c80df004c665406d8026174a034c0130a9101960098cfc80c3004c679405f8026147a02ec0130b5d016e0098b4280b3004c04f405380261062028c0131769013e0098ba8809b004c2d6404b80262dea024c0130909008e0098022807311342eb864c806f10b422182aa806b2c04653402d8cce00ae1248db4805313140ba8d88800700b4527802900061074210802b0c22186c1f3402b805a293c0148a31000610742108035045e04fc4fc8235097a0fa401584950a0900d601a802d149e00a45188003083a108452d84b900720f9c1f889f90056074c616899306120cbc51e402b805228c402f8035005a293c001800113ca18cc0be899301d200ac184849917de28f41ba89cf1352068c01b868b0aba05345f281a914aa15c42ad40378002279431a863117da04bc52c81ef01a100d60168a4f005228c4001803514aa12d401b86df0d4200e462689f8807310742108b6d07e20fa4309822e806f2eb417889f900ba2db44f14035802600b452780291462000c31b8635097e00d43e18064806b00044f2817302fa27e44c98bad00561b7c33882f8805b00a420e8421005a0f9c0148a31005a291c0018037045e27e40148a31006a29540168a47061600044f2848d1a3500de18584af0002279424685ef09ca1c2c5c9873113f22ff468c8992806b00a4518802d148e0c2c25780030c6a10743198421006a27e401b873317fa18344c98a591a322f9c3824037805200b40a44035861600044f2848d00be00d452d8d1317ce2f6201ac05f0002279418584af091a131c25b85ef00fa053c385821f1726051a016c029146200d44c982e1000600b4309822f13f200044f2848d005228c425b84c71a36295201ac003005a184c11789f9005228c4257800113ca00ac18784b708d6346400089e50c6e18c436d86dd16aa1c4c08c806d033a1584299402d805228c40168993061e00044f28a5b095e123426a8035179601b42f782f70ac200044f286370c6a18c424e813d0b6606741d983c50afa288a01ac30f00022794029802b17a900b652d8003005a00d40b88231001e090a01ac029146227e402f800113ca123431b828504f200d438f8a55006e288c0248a3d01b626a40d3868f191e15bc1b0868b011a2ec201bc00113ca123426a8bdd05ee1cc201ac029067500b6014841d08420fc2014c013005a296c00186370c6a09fc1418037148e00a401a8a4f09860f7424c89e3066612144fc824504521dc201ac029006e291c0168a5b000600044f284d5091a12b401c804b139e00d45aa870d009a28f4190899317ba0bdc2b484e0809b000c01b8a47005200044f2848d0096273c01a8b550e1a00b452d8373095a00044f2848d09aa18dc31882e705ee13842b08c0c809700a401b804d148d00e600089e5091a00a401b8a47005a296c001803913c6012c01a89cf009b) (q (ReplayFast.packedGroup 6 0x1343d28063008d037601c84c901cd018e03182f301ba039e14f80390112019428680e680c70fcc08580dd0072071c286806282171134288851d19d2041407484c901a22d442c08c8080c70aec2648558808f018c0858043808e010c0b9410b85860b1456a4063821611341f98063047e03746bb8ce9038e00e42d082bb0a1a04bc5fb81aa821711341f983b107ce175c06e4063887e113414f83f301ba2d7c2eb80890bb20fb4276810b001e018c07e820906a10136026807319da1e92026c0730f4a001c039804d0eae110c31582c9058e04340b487870856104437d82ea82d3148c3cb8cc50a760e543a5866502d501361f982c30f4a1eac3ce83f90f02113402686f50ef61e5c3b7822f05121d5c22282a71a06046c36480ff0d822f846a885e90f0e097c171839b04ca2ada06ec78d07ee1e72053c2f500b501ce3ab842d0c520b24163810d088a104439c8dd10ef5015e27d81a4800f001c3c98057085a18ac0398756811f10e41d4824c80af1e9400387930886015c077877b011e0374053878d0586090c2918d9d045a0e4c40040dd81ba1bd422b87070cce1dbc6e1826a81bb115c07786fd0dda1e3416182c908520efa023c0471979023e3c384430c5610ac129875680af0a7c00387930c56023c02b82170fd9023e14f8217000e1e4c0478443036a001c3c986f502d20904215822d1019023e0b980070f26110c11c877b0a46023c37a82250b12090421588110fca08bc1448dc31afa1b1c29c86630c0e135406e4241800e1e4c2218241045e1e72047c173087e18c4221862b05860b2416282c704fe08fc61d8a13141a023c1eb40578856015a11cc44319da148c0dac27f047e0942053c2c3059210a40da80a681bb03742ba4007800e1e4a112c173087e366a003c0070f3a08e4214878d047210ac1128786809b33a4288804d0297152c0a54225844a1e9429187570ef602bc0b2822f0f2e1dbc1ca8289063e115a11cc2390ef509361fe83d284730a0c3d58279048e09343ae87730bd20ae408b8c610eae08e46774283845e09e62208240845f093c3b74007800e1eac11787f50fde10b4314805785920b1c02b87b4845f089413c822f104d09e62268823058a0b1c67280390fbe08e429c87bd088203141c58b0b022908be3de82a710460e5422b822f0df61f7c3748d610a7205aa112c79304f21d5a0b5c2c5058e11041c2407385920b1c02bc10d088a30ea003c057000e205c29785230faa20a40e887f8800f33a414f8d0b087e2d7c3188007089a08fc021836d02e60ec45614057853a0d8414f843f19d2342c2c48057000e0d8414182c305920b1c412881f10520ef41cb816b0ddd001e2cb849d0bde119c161800708c60b142eb803901a201cc5698ad11556172c11e872f156a1a841128c20853b0d8416182c9058e33b467480650506162414e83bd0dde1b8c1b2838f050a209214ec81f050b152c01c4279888a09e2141c27f103210bc404427f885210ac4014279821a0b1c1648629085a195c37e812684d733b43ce42658f260e541c787970a461e1a129c2c9058e043461d424185920b1c22982410df6099c1328410845b0e54116425185860b241638a21143e30ea121c3c9079a2b62120c2c9058e05d4135826d187508fe0218173008e127c176423d8c32190a11dccdb0702343a116c447058a0b1c1164239854a0a9c3d7422f818a08ba11ac53b1af908be16282c708920e1c08a422d9b6214ec3754229851a340a087c10f1ba603f2113c1e11982086c12a8c7e8447088c56d830315c9088e18d830f15a9088632785d50b9e01ba10fc2c70592195a10ec5170091086627d839906a5084e126824b111d083644d82491179082e2b98b20840f0aa41468077085a0afc2fd8601194238120fccdb10a760e5438d40ed82da03b2008c01103f1061e0088186829300440a44059802201620d9c0110365070600881c081a30044068410580220412097c011025d012e008804a81ab004406a40e78022039a036c01100d90276008809c8143004405040138022004a04fc011013d0236008808c81130044044407f802201fa03ec01100f901ee008807a80f3004403c406f802201ba034c01100d10196008806480c30044030405f8022017a02ec01100b9016e008805a80a70044029404d80220132024c0110091008e00880228243228443281cb10f100463ad81210021081621683f908820e4c65586e684031b0457e41ff96022c0c2258113048219220fcc08d030f10e402d8b08807b13f40c3803d030107d60f38cde829310dc2d1851d0a22190c30e827509d60eac02440ed807a3142027c2b719f2064c0df815b02920adc31a8633168218dc0c981bf009e148458e4059856e064c0df815b0c620a740768db900b103b614e8631056e064c57780ec83e72c3c34141d38856214c0bb852f03a5076e14481da80ff095c03f4169886e05a209fc2bb027d023e1b7808e83d309ec6ad41db849208b20ecc29b1bad01fe15b807e83a705dc291817c838311345b88517020906ce22681050ca106a66ea86c282fb216442781d1108d05de216885c82eb0bf4229414f81c61bea092c6311b9d048609281210279053615d8286827b0a6c1db40fb81f6340a091c20d04bd045e12a813c81f71b0c5818b01036102f61248021851a34cc31f401f885a) (ReplayFast.packedGroup 6 0xfdc435420b8dd22c0c0868355070a0bbc1f383ed074603fc208826d022507c64378cd311e1065e46783f511c9059e60a88cb07ee231205cc29b0171058e10988a0826f059c0b14001841e0002017c441005d046e24a820a822f0adc08b406d856e01b2074c2a702350066221801881cb0a2c292887481832bfc157408d832e030404683931185023607280c101d2065c0f8825d071a04cc046813684bb20e4153844110fe236446b8b83051a2c0c10f4179885a099209bc17910fd0186288806081cb065c41c408d89f6100422685d70c9a18743128b85050a151c118808d04ba04dc04382f5165631dc0724265851a05d20accd4d1ba101860ac805d082a147403081050b0d07c60cb80c1072a03a443f826711a900de1468036832f0e3c0604007800e1b7a0acc29900ba190a074c0c1071e22d2060c0c1032e0bfc0ac80e911120c74445415985fe065c060826503e20a9c222887f0856115437d870716062c04333811301fe360c43b82890056340c43c8247181621240ac8065063107c615c862b05fe09941538445021a065c43f8767110e10ac16684551bda38043a688770df61bf425985c10dea2c0c35e8881022601541aa81f1074e195a15cc1970182222a132c197105d07c621580bf0a8207c465d422d815a05920f8c2d905ae09920d6c1f50139065e06082ff032e10ac0bc8838832f0bac41c822d108905e604888da81830bfc16181790182111407484550dfa2c1c43f8331111103060bc82c305fe0ca416d88d9054e111422a86fb1606044c38386670dfa2c1c6f680c1021a18a4146863f045206b435f857b03e203320bcc17910fe05e417f819704cf149418f419785fe0c540bcc2c3088a10ac22a87070cce0bfc19481790a4a2e144308879051600ac00288771b06221a0bcc32905fe0b0c15384450856115437d8b03022603fc38386670dd20434226888503a221840bc85d7064e00e443c853900560d5443b838516be0bbc1854179885611543838667110e370443b842b089a0d540bc8d850bd20ae4191884882f3221c22a87070cce1bec43c8005087e02b4133884908222c5c1d1819702f10ca6161842b05fe0bae0628dec858720e441782ff06520c942158843051a072c41682c30072071c142844105d6151c13d808d0dfa20ec58380a9105618fc418825b0c5d0b0e42088430856110417582c30dfa20ec58380ad19c20594418432985fe0ca4197c1cb10590ca617f85250649065e0ca819706bd0c960e7883e812f19cc04b42ff85fe21ea191c25515d205645fc42ff916a20d421582b105fd09f645a88bf04fa219a190c1cb10dd0c7e0e58868863b110c1954319910a36c44454317839e23ca18ac1cf11a90c4e1458004843704e410d412f87fe04ba161cd3f16620b0a188c8a10b8e22f2187c871055e2192118cd8d0b5201220a1c09f02e501060a18045008205ca0b3c167184a08c41f642d185e613b42ed84d2834f125428040b98bce02e40d341eb993a2482007c3ed07ce003c1d482d0816f064c05b81930a5a054c03e81eb00a105e63198178861b11346c2430b882a0fc20fac10703e903960c180e5169104de1a58351007e382a061c19316b6030c5d2813703d6008a184c1351aca2c5a183c88107ea21f20d3c1a709b20c1625081a68607056c0848c0a8603110c42240e9885a10ac4a4408d811a03a217fc0c505d9053e0a78afc85fb113467242f9889a14642958025020a2dc2038c3a907ce01c45f040e987fe175c30e84fb01d1070603e81c0859b110c6a08dc280e7113403940e987fe0ea422685d702c203a458983e6814b0ffc2ed82cc80a301440528022829b18cc0c9814c85ef0a9c6e042ed888a37aa106c2ed041a2282176c20d05cd0ba6084810700450b9e456824f1119035621f85db01a90b9615486fb1ade1c1a170c41518a9023e67b8bc3011d0836109820c85bf078412242dd8a5a146c024405180a2008a101c35d00b50006000820285b710b421588d885a702a447242d1882a0ec41b442cf89da13dc024422384460d0a166c3a9011a042c1728e2080a301445d240eb81d605ca00dc01b07623262015c28900550b2e12488ae8593164c01042c78a9e3582162c2f506990b0e220838f19ad0b062c7859311c1005603d864e801b005400680fc857b12fc0e140eb8326043c0758124855714ec29e412d80f230aa095c12b025a099214ec1e700450a0e29580d5067201f42ea8c2a82d70eb40b5427f8a561464024402d8e0e0a24016426b9ae23742132c26504d509f621684551662334a13cc681170509be31a8aee800f001c32e400b800e002a135c00708d10996003865a84a709646dd425185c6100c10c424d9aca162431d424396023602115c6830d0a09c4359822a828f11240a3424185161b8437286bb0d5a09ba0a3c53f018a2e0c58581468473064c5918c930a7202ec0a3422f99462cc40d1422d871e15147004225872a14ec700402f872a00ba10fc6c30df61ce415f81270c0206da0dac1e104aa2ef20d5c28d193e2bfc002416b81ea2cfa0b4c27d192905262d58d9c825f052428e85110217176c2e8804881cf0ebc2c340738bd204fa031c5f30c7d013614d8340800f1e4c003804d0ef60aa4221862b0f1a1d5c214810d043e1d2434186fd0c96343c023c38108a9001e3d5800700e6)))) (q (q (ReplayFast.packedGroup 6 0x2e00388db00b222d4018842911a2149437a8ced1126011446b8dc300161b0c70688a48063023400388db00b2110c45a80310a4a21a4145806500de20e42a684eb114a0b941ab85748063016400388b511ae1494434828b00c6002e003808d1072235c02c88b5055207d400586c30062370446886f51125018e01988a480b3001c45a82db11b20164452828d04d620e202ec24919610166003808d116a0b6c46c805511ae0a342218839001611541c988c3024a214a02ac28d0552110c03b8207043e1b145808b0700c63812000c5df056e0a5c12b806d03c23634136830317ea0124083807f1b2e03dc011821503320002022c28b051224e2019c0c10009006e0fa86c2802f1374560400b8df60bec3834007803600cc003883f106a02340058017005b07444164017906a0be45c28831106611040168016801720fc0468843019a002a019c01b05fa023200dc007011a006c41f8835108a10ac112401b871e006c4228443106a10ac3a684550b7e1bec3838b010cce00cc4208525105a0a2c0a08d8300de2efa019c2af1b8620cc41881171055006e4228843106a0e3c146844308562cf2005c02f1059001e019805902660234072811f008a006c673842b088a115438386670dfa1af437d8b03000e37b422c805500ba07443b0800b0202219202ec8ef10de0c4c455400799ce10ac22284550e021c7437e86bd0df61ba43bb88bd1176228443382ad02de040c08082ed109e02ec003829f057611345b881c5038633d42f085e50502066c0a9805d0091006e21f829f0576113431985e9061a304c2a881990372006c16f8109013a050a022c08d0266339c215844508aa1c1c33387010e3a1bf435e86fb0d5e1ba422680930eee22f445d888f10ce011445081d702c60ab40b7810302020bb405d80fd000f14e42b584dd09ae0d541c280bf06ce0bc404a800681fb2dc465c81c2808b10ac099844508aa1c1c333808d023e339c049843f089a18cc2f4830d0a72154400d804481270a9c04981d110e23704431409391de370444c40458856111422a87010e3a1bf435e86fb117a22ec105856b06ce213c26a84dd01260544459817307fa021c07e80450305047e215844508aa1bf4583827d03e2074416a40e580660234133808d00660164066cddb0aa2057202cc08d05fa00ce06684450856023401988c111e60e5c6a88ded0dfa1c1c05d8b070cce37440e888f910ea01640c988b10056227c0568b1710bd00ce0668133019a039437d8b01011a00cc0918cc50df62c0c68780bb10de22ec14582e510b2047c45541238066033407286fb1602192404681f5061e0c4414580ed83a20b944554033819a039437d8b010c9216fc66d85391606343c05d8daf01fe10ac04681930b4e2d0413d8033024604bc05680d701da09fc1d082f308020fb2097c3af1a3d048e07286fb16021bf4583842b198a23c46e888ba80672c0c68780bb011a2c0466d8539168209cc0e185a7032619242598daf00aa0b0c21f80ad01ae33a40888211183e048c0ec8045041a160c55c816d14f22b240198a690aca122c18d8c6e81cb1114215813308a90336215808d019a039446082a7071e0bb409780bb11f2217c15c8064825f1114215832a81cb0234072812f071a01942a684eb0ae904be072812f011a0ad42158b7505da14e405d81c3076a019411f84eb02aa057c2688575041200ec0cec22310a103961c780e481db2c0c5808dcb036206ec070816d01da100414e40e5856a0234222842b08aa350c37d86fd0e0e16fc583866701ca067413e8dd110e622bc14582e4833b10ac2228455056a0bb437d8b031b5e015437e8b070d7a06741138dd10f420684457422780aa1ddc45081a18202002a072cb031b5e03fc22285a704da375413e85bd04dd0336046844505ae0334460801711ee039415386fb0e0e2c0c3338459022a340c00280ff0176091c4588dbb10bd033616b808d071e089c15a862b088a043421584551a860bb437d86fd0e0e2c0c35e86671b5e01540fa83110516340c17282e7115a07bc2e080cd0d7606841b342278a4a10ac1c7887110ce0ad45ba8d4305da0b3429c85c70176218c432822703850b5e222808d05ae230400b88f711f20a9c37d86fd0e0e0a345818b070cce001408a8cd3116202ec027887485af0234215838f088a115416181f50df50b566e8887285870ad422284550dfa2c1c6a183111ba223d42e388ae857315346cf429d96022c0c6d781b101fe35ea137c2470281086e2ba84950a6d057629880f98536064c056830481af064c09e406f80ca1534275815d0386035c2ba4069856e0a6c0c980ad060a09bc03780691ae503d607c80f5012f03240658022801710ac05f8367197600cc005809680bb027c02e821a824b09640a880871b7903ae092829f0c620adc0568b1101d5049615b819300b2049405980c901960a7214cc2d51975089e318829f056e0784143819917ea05740ad805d0286027c28e822683eb2c0432485bf19b614e45818daf01fe343c05d81b1056e06b46ea815b02a2372c67a826304ee027c0fa809d0222105420982e107e2101419a832d01c106b615b843916062c046e581b104ee06640ad805b035a0442136c25718ad099e15d844d19c619442f0855304fd09961fc844e84bb0a4c11742138a8a0e4c5ba420f90e2) (ReplayFast.packedGroup 6 0x20dc1fa883a81c7014441a8527065d031e6c685d7050a00e42a38231009213cc30e40ad8a5e0cba04dc00700a202b404d88bb107e07dc057806d11e22e0c3418b03160e1b0c0db822910b216241238308813701440e7800700a202b441a809b0ab6031c119814a818f16942948d8d0a2e01240858d9501c60fcc70a82cf05a2188c12d8136813707dc0a5844d0bae05840a483a907fe031c03883e7168e2cbc04d414b92c6053a08ec58b074a170c0ee81de815b014408e806d015a0594084814b039e2e0c3418b0711e2237c69f88ee829702b40b281478562258c6f38143818a341a071c0e30df60e5422b411d864a20d2046c5670691014643b814700a2001c08e888b10f6360c444808d07e60a5c41780b504660c1c27d82170a4e03cc430814304ae177c3118589036e379403d8738828721ec6c18889023a222c417828d10f2047e6b88058823b21ec6c18889011a36541f983070bae0a1401c84fb0a8e08c430e408d905e1114093811f0df90146003814700a2222c442887b04662204214822480a302341f98885105e111443d82a71b0622240a1842d051a07cc08e8459022a21fc07f80bb016a08cc2f3830701e6175c6bc8050811b20bc6c18885088a21ec1538889028610b4146812702f2047437e824710fe023458380af026a093458b407b856a01ea0a3c00710f6051c1198156828f148c003814b028e21ec2ee8157905e221c4448881088a0a34117414b800e14bc0a3c87b028722140e8886082670a4c0994141917e22dc433837f117904ce221822e825f11041c98264825b072c29388628247149c003411f960e016208bc8ef03a221c2088c1cb041d04262978006820f03dc47940fd885a015207bc1d110e9031e2d58cd0810b10e458480f51b56061a041c0850106008a050c0050a5e031a03dcb0300f607fc6878157017602845d2802281d7032467a40c7818e148c00240e782a2096427e803d1bba0602012c25900490396043839b01c1035628b8529038204142cf80e681a30aec29480d1011209d410e859716ed034623a85530259033614381b904890106250804080eb0a040f28074818306a415f40618296018204ec243053901ee140816880f303441f6406f849e37a2036c06d064222ea036c1cf013901a604888c080cb111c0d540638396024443a402190e6072c444401b905a072c41740158396221a002c8d300c622e40028015003622a40108525044223ac476806d10790086436801b1152001445c88d3107a0084476806911d601946c1889680d30a2c7074065803622a40eb88b9049221b441e802111da18ac08682a3002a0014469806300ca33a467684eb0a9a162446e8575076a0904217838d0532231a010c015000a0b1c031401b80c6001400a85b711da20f400d8d5d10ad006e41e8063000a00542db88ed11a621b400d802111d5006e669801b0e71008600a800500de018a00dcb031b5e343c07f80bb04a6215a00ac00511a6018c441801511d622e42198883107a00840e5886d0036225c034815911d901a642b84fd026a096c1428d90803720f400d81cb10da0a342198629053622a40eb8249107a043415280ad06aa11245c180c50d061a1c13886570cca062c1d18305045606bc28a80ff071601e42268376804320f44418b8500370244476401580c622e429281cb10d9001603188d30182001400a88eb086622e4475883d054e01a401040158a4a001606088e9117221b4145801511d610cc66987390e86199c00288a9056e20f400e8229112e091c42b8297022e07846ea815117ea23b403d813909ea060200ac8b910da0a2c06088e9107a0a9c00a88a91ad20bf4476844b1b4d005641e80c1002a23b400d8897036a215a00dc8b911d2006c6e1402191d222e44548d6901aa00842c78896818322e444182a511d220f4060886d0a4a23ac219801d112e033406ac8e9117235a432c822d11b903360188856818322e40e5888280c7234c4738063018e030445c883d087e02b40a388830506064c07588ed115236c43a7866710ae00ac59c40c191ce22e403180c711a620f421f804d19d202b40a38883032603ac06b81d903da084403b889711da0a2406040c79172239c0e8886c8183112429d8d5d1ad235f204ec1cd10cd025617783848127137442d408d9092073c427407f83a221ca031c8b911ce234c03187390e861ba4333807f107a073c44181d1089221b411c885680ff073c44188a90056074442b889710da04d406b407785360532036c433051a09aa031c8eb066222e202cc42d1ba1011604f8110802b144428e8014806302b412a8135162e031c0ca809f0102055c661402582b602040bf400b81060382003c08d00160aec2268633000e22d40188133004a109c203840b081a10a416d88d119ce0a7c37a883911ae224c1538289049e370407486c30d9203fc58186af0d82045422b80bb07e62f842df85e9009622940eb81e91acd009600580310266001c46a88b5011a20e42228ded08aa02ec383866703a221a407c804f198e2294012802b112500c604682fd0017001c46d8059088622d400588d5006210a446886f511260a2402285a307fe14ec0e881f91afa21a426a824701aa188a022c00700b200c421488d10dea224c0468839116a235c6e186c3160207d415788a48063001c46a82251169)) (q (ReplayFast.packedGroup 6 0xe8c1c4838501760bbc072840507cd00566d183fd05c605ac04182c500b5002600a842d00120a6c003821701de007413480070a36009c44382bb01f206ca013c007039e149c477401d800e10b445e8ce10e821b0457e85271175005600488bf11ea0a2412780bf1112001c42182f700ee035c2f386c503aa04a40fd4009804e001c0048871002a00bc477844d027e17842f2805e802b005445e4009804e10b42c78009003a02f45c288328013009c670873f0d5a1d0c2c782910c5207bc4338b85106a08344508009021a075c0fe819f0d7d009e45f88f5049e0a244398843021a111415382f700de03a436286c9017603fc3608007017e2224051807d081611345c288af03ae09c40c580270a9e0744478407d91ea068c47188bf049e0a240f78175025e0fcc466844d07520fac65780a700f902fe05f88be81bf08043a040db8a52145c082406d887602bc0208217001e00345a38401047a0fc420f803f030a01b448540ab906a043443388bf0c5221ec5c18683160e06340eb80a912a9019e27d839d015e09441718403170e02ac033820309cd03660e7888081ab07442978860819b22c4062885e8193228c42880c58a4e039a05fc28911ea210c062806e8173074443140b787260e544b840b1928a053c4b3406f888a0a9c03740999b822c346704095817609246f44059851a0162049c2790151023e204808e80d70a34222806b1c2d023e22480da809307bc024408d837a02da03ec439011d01d61ca859107ee10a414784450dfe198c37e86ab0df62c0c36082ad049605bc08e811503fa18140818101017e16fc2e48b71025614e40c78359032101ae216808c80270a7c28b801280d300ac39c4063873a153c32785cf00d10186159821280572c0c580823a801700ac12486c3001603ea02cc2e508a9014e15880c507260bb2014c09507d9009e15d8b71039216fc0a281da80330a9c145844508a605d400c806b0df50066145844501da114a005cb4d0031000e2228300800300040918007001600040f78049052a064c05880a3162e0c1428d843d0bce02e40ec809f01963634085800305b9002e003800103de01240c980b1162e1774005850702ce101457a802710a1008e31982bb03c60a540a68295032602c4051813b060a01d401140038c3e057c15e4001800e000c02981ef009200a4119805903de0124005819700c207bc024805300b2002c70a828d0002018c22281f7029201f41fa88a705ca0e4c22a407d851a09ac451406380b207bc024800b026d018602981f700b207bc02488e307ea002c46640598466000c02981f7029207bc02482c700020184031844508a61bf458380590dee219a031c82d069e2112030c84310e622fc47c88af05160b946a340538466014c0b381ef0092002e0518111015e027c065800a80a708cc00181ef00920bf4030814903de0124031844508a61bec37e8b0316022c1c0498daf1a1e192407f80bb0b7e05040888dab013e014c03e803711e901f60a48c9d00f9024e47b88f910ea0974472407d915e229c12e886480c7018c42040618a46000a029c2b702b60b7a014c2bb0a9e358c1ce80688007001c08880f30466018422280b50126000c0f780491b1a000404c800900a622ec455828d0146008c06488f30576175c6b0807d005203a40bc80ff07e635e47114029848e00a442c40c9851a047a029c1ef0092024c03082330132000c0008d8d022203cc05a80a3004600bc433805301ee0aec6b0807d108e096c014409991e221cc0e888be8053054c0144061907e0184049cd830005014e029886a811722dc029c42916e5000e0018006805b00b441f4009854e0ab44504003846607bc02480a300120a5c05a80af042e027c0ad80cb03c2002c0e18003056e2fd40518b8505d215542f580cc801307bc02480a3052e085c04f80af00120aec32980d5089a154432881b303de0124065800b00a602040a9813901c2046c0c1405382ce10141308507158e2bd447d844502ee114c37e8b070296009e0498858801307bc02480a3052e085c04f80cb015e00240058166801307bc02480a3052e085c04f80cb015e0d84064808102a603940e18405163e2c740298a7f151229c45598afb0116009c25d850b00120262064c1ef0092028c14b8217013e032c0578261001610142838ac715ea23ec42a842901b2159419b892703a2241a005c39b0015028e0cc80c90145034e1cd8b8680eb032c03a4029827206040bf849701a600a206cc93703d624d2055c2e307360d2a01fc0df01b232fc05580df007d00a6014817b028d052e492892f125a34fc494413b83260a5409d41479aca06fa01fc03f06f5050e1ca88f2826720fc030c0611059044614b821681c713fc0c440c791be0744435409b872a23c2034c57509d6017a031c82d108620ec099884480c300bc4214049800e026c030852700d2038c02880631b2a36340fb82b1088a175c14280c700720fcc20085390a8e01242798d5f048e05e40a384090852036c1c9896c80d3026c03080e300a201a40fb8d9512c60ac406383f302850186028809b01c601842918527046604440a4c42d0852238a088c111028f0314678406181c6014403081490466051a0a4c2b10dea0524214814307ee02444b4414981222592030c0e3013601441198061028d038e071809a826f) (q (ReplayFast.packedGroup 6 0x2bc00180210032149c2de8027113a225401b83f307ea212c44880e5010e02ec10c8de91792091c0714027800e002400b801d0042003400081490032149c2de8003004a00a401380c509fa229c01b80a907e600ac39c402790aa03c405483f31c26009c39c402b80560692014c85d018a22ba012c2a9088609241728d7d008e37a200cc1490886000444c88f10032237a010c1490449007600b80090886001c0578003001a22fc2168835056a007400a83ff11662dcc1c988bb05da11545ba839d01761bec29c838301c206b404e81c302e222845a68d49157500762168001111e110c45b801981521ce401c8740802f001c291852f003a00b40068007015e05cc0018523014600642d1805b01ea005c010401f8102038200bc01d03a2007c0038003003202bc0b9800d0146016c00e80010a5e0104004844310c6005c14482490469007e00380af02e6003400c80f50146016c00185a30a46007c010c3a907fe38841b980e10102216200cc01d000e14bc29180190852031a00cc009003a0aa400680070a5e000c2918443000202bc00f889910de0a2400c8e2310b2049407280951155007e0048225003b001c00185230012110c41a88bb056a00741ff8b73072a32d429d851708121d2c6ba80a50cca03fc014401b919a01ac4644017801a219401281d28013000400380af001a028c0018009113e230400b88f9003621d40e888f3073a007c2c4859311ca061c06580e10102217a00fc009002e23e421688c1001a006c43a81d111e6000444f8007000602f4066401b801221142228001113e230414480070a4e050c70b40178012230400385230a5e041a009c3931665000e00480030002004c44e889f113603f444740138026110c0008007001a005c42088bd11ea01ac21688ef073a006c00a88cb0726115402c86fb035a22b200dc8f511c211bc16080a900d22bca00bc013001a005c00d82890552370c01980990d86210c0d688ae8037001c45f8015040a22ca00bc4430292005c14482a9049e01540ba83f711c5005e45f8de701e222da009c00911f223dc460801f1089000e0018007000214bc447886303a2148c44c4003853e10fc0068009000e028c10b852f0006006c00b85230a5203d402d8ce9002616741e4815f0042045c144800d02be093c6d48d7c8043003441a88bb0a7635d40e180ff009601e200bc0070a46006c0048007000614bc0f78ce90b7211b42aa801d022e0aa46e086c90d82068c00b8b7d11bd007641a808b1175006e0048007000623dc42288c105ee1b2436081a311ca148c0a18457002a381a00bc007071a0e6c00e400d801a20bc00680170092008400d8843085a001c41a81cf00aa20fc420806700c220da010c8311076006c42180a9006a1ce200dc007015a20d200bc017001b006c006802f004100e60158df0805f10b4003887b00d601544428887005e019c1ff887d0726069427e85271bca2182017c42d00aa221c035888500a2220405480f10e720fcc18380278056015a010c01b1112001c43d852301aa2212006c00d0037024400d8021009210b40038009113e230400f88f71706014c34188cf160e019c16940218122006c00380090a4623e200dc01b00410056057839b0029008600489670a7e02c41ca808e8037002418b401780122112006c88b0013000400b82fd001201440068017000e002409640178002002444c8009002e003444e828d088204c200bc00911320034003852f001202e2007c2bb0c6610f400b800e801b223c004c009004e001c00680630a4e006c0048027000e003403185230a4e0084153832700ba0482006c007001200bc006842d0c72001c21e80af004e00240f7863300720aec051800f02661114153844d0bae3584063855301521ce43a08b030d82044c686812708aa03fc05d83f3071a106c1f680e11b32020c6184039807220fc46f8093110900e621680d901be02a200bc2bb087a0a6c02680b301ae064c07a8cb3037e0234663400f8536005c026400d800e0024017802700da017c003843d015e00240f7829f01a2022402081730baa00342268327007203745a38bf70996003c1f88401047a107c021803f030a0672036c007087a02bc013800903de0a6c026852f001a210c04d88f1029237b40e7844d0bae02ec4448b7110ba0aec061405f80fe23c2013c009000e009c017c5d7089a18cc1d4857f07fe0f9c1ad835d00e2004402d84c91202085a013c0070012009c1638523064e071c29382a10155009e2208027117e00242eb844d000e07bc14f83270072339c06e80890a5e132c25f806c804f0a4409888ba802f064c34a810e8013005c00480070a4623bc45e81d10a5e21c200ec16708ad005e00b80070012148c00e802d0012001c2918633004e14a4017886f089a072c2bf888506b60aec0d9402f872a00ba00ac0d306ba0052017c009000e148c01382f70d921b041278445051203a407f845707e6001c22680db17c1009e22282f70d921b040d180c6803b04240044017801220d40848867089a001c00481ef0c66148c45d81cd072a21ec00e857f0a520d6c0e0810508ee16746ce8c3906d6069c459825f041a005a00ec0070012148c45d829f042e073443d839501de02bc22684450eee379c45b8457085201d437d86fd11421ba4376884f0bd20c3408c8539081e) (ReplayFast.packedGroup 5 0x140168001002a000c019800f001600446ae80168007000400a802b03a20072000c00b0002001c001803f0045001e00e8001008a0032001c5df04b2000c0a88c3503ce00f404b4001803a000400b82fd00910006017864500620a34154803700020afc05d86c30d8a2c0c58380070042196441d863d0b1e00e40124001805a00040488028800300c414680350022000415b804f005a11240098047057e35f407d86c30a7205440ad8dcb01d6066c0048263013e044410d817c80130adc01a828d057e1b0c6e580fb02a211246be80190012005200cc28d04ee03ec0ad81511afa14e400280af042e03841da803a80270044123802f001630d46dd82371779004600e800d8096004c01b80050056072c28980af087a00a400580a3001a0104065801e801b00640188043003600340138431059100360218017005a00140518031051a03ec006815502a60042025c03f002700c41468015039e074400b800b0052111c29d802b032604f409a80431af90036000801d0026006400b80650019012601480050a4e072c0154003856e000a023c2b50181011667380290046011401f8014808b073c00e4023803a008c01540098a760022021c01d0032092400d4041852e011201fc527000900e60678164806f0e7400240358552005a019c01d039e00a2018c001002500be0008247005e002c002801d001a004c127801b006202d41198111005600b401380f31b2607440e58739002a00a403d8073002d008e0e58028801f008c007400180020282017c0011ad100b6000883c8057000443640298002220a013c00111b90096000890280430004482401d800222e200dc001112d006600088a8802f000447640158002239a009c00111d5003600088e88017000442b4009800224ca002c0010009001e2248d0c8007177c6bf4001802e002c000842d10850006006800b000e007400b8009087a00040578003044a20fc1ce88311086004c2c4859310762c2404280f501c202044154013906202f441980c51055002e00e8017001200040038003001a0064009852700ce16f400a842d113a0ffc0058028802b005c000801d000e004c29385bd00060064033800908860054172802508aa0e4c4484015802e000400e800d000e004c29385bd0006006403380090886005406483931679005600680070026005c00080290005004e00c8009003a0aa400b84430002001c0068013081210b444e88f10512005405b82ab03a214ec05d88731afa013c16540138032007400b800908860004003800d044a22641448025002a22ac00d81ad00250066004801d0552005c22180070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21303 : (runProg 6 (evenMask 217) (s21303,get4 s21303 0) p21303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h39 h64 h72 h76 h78 h80 h88 h103 h107 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s21303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1333,Z6508,Z1333,Z1333⟩,(R u107 Z2276 107),Z3068⟩,⟨⟨(R u72 Z173 72),(R (R Z4972 u12 12) u76 76),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1493 93),(R (R Z7067 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2517 113),Z3460⟩,⟨⟨Z524,(R (R Z5205 u20 20) u79 79),Z524,Z524⟩,Z1821,Z2675,Z3761⟩,⟨⟨(R Z1037 u88 88),Z5996,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u39 Z1987 39),(R u113 Z2927 113),(R (R Z4083 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4702 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1363,(R (R Z6567 u64 64) u128 128),Z1363,Z1363⟩,(R u109 Z2323 109),(R Z3101 u128 128)⟩,⟨⟨(R u72 Z277 72),(R (R (R Z4991 u12 12) u76 76) u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1553,(R (R Z7530 u64 64) u128 128),Z1553,Z1553⟩,(R u118 (R u113 Z2555 113) 118),Z3506⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5359 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1837,(R u118 Z2773 118),Z3840⟩,⟨⟨(R u24 Z1098 24),Z6080,(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R (R Z2077 u103 103) u112 112),Z2983,(R (R Z4113 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4934 u12 12) u76 76) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1410,Z6640,Z1410,Z1410⟩,(R u45 (R u39 Z2384 39) 45),(R (R Z3182 u54 54) u64 64)⟩,⟨⟨Z317,(R (R (R Z5011 u12 12) u76 76) u96 96),Z317,Z317⟩,⟨Z1659,Z7706,Z1659,Z1659⟩,(R u113 Z2603 113),Z3613⟩,⟨⟨Z933,Z5528,Z933,Z933⟩,Z1859,(R u39 Z2801 39),Z3878⟩,⟨⟨(R Z1196 u88 88),Z6184,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2159,Z3000,(R Z4266 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4952 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z6763 u64 64) u128 128),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,(R u49 Z2496 49),Z3331⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5039 u12 12) u76 76),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1737,(R (R Z7775 u64 64) u128 128),Z1737,Z1737⟩,(R Z2650 u20 20),Z3671⟩,⟨⟨Z982,(R Z5714 u96 96),Z982,Z982⟩,Z1924,Z2840,(R (R Z4061 u12 12) u76 76)⟩,⟨⟨(R u93 Z1281 93),Z6288,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u107 Z2232 107),(R u107 Z3037 107),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4603 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1347,Z6528,Z1347,Z1347⟩,(R u45 Z2299 45),Z3080⟩,⟨⟨(R Z191 u76 76),(R (R Z4977 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z7157 u64 64) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2524 49),Z3465⟩,⟨⟨(R u107 Z558 107),(R Z5328 u20 20),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1825,Z2680,Z3773⟩,⟨⟨(R Z1041 u88 88),Z6016,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u39 Z2001 39),Z2946,(R (R Z4088 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1380,Z6580,Z1380,Z1380⟩,(R u45 Z2330 45),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u72 Z285 72),(R (R (R Z4997 u12 12) u76 76) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1557 29),(R (R Z7587 u64 64) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2575,Z3555⟩,⟨⟨Z883,(R Z5375 u20 20),Z883,Z883⟩,Z1847,(R u118 Z2777 118),Z3850⟩,⟨⟨Z1148,(R (R Z6100 u64 64) u128 128),Z1148,Z1148⟩,(R u109 (R u107 Z2110 107) 109),Z2987,(R (R Z4118 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4938 u12 12) u20 20) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1414,Z6660,Z1414,Z1414⟩,(R u45 (R u39 Z2397 39) 45),(R Z3234 u64 64)⟩,⟨⟨(R u72 Z329 72),(R (R Z5017 u12 12) u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7722 u64 64) u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2613 113),Z3618⟩,⟨⟨(R Z957 u20 20),Z5557,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1863,Z2817,Z3882⟩,⟨⟨Z1200,Z6212,Z1200,Z1200⟩,Z2178,Z3008,Z4318⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4957 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1473 29),(R (R Z6838 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2505 49),Z3351⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5048 u12 12) u76 76) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1761,Z7797,Z1761,Z1761⟩,(R Z2654 u20 20),Z3680⟩,⟨⟨Z986,(R Z5751 u96 96),Z986,Z986⟩,Z1951,(R u24 Z2859 24),(R (R Z4066 u12 12) u76 76)⟩,⟨⟨(R u93 Z1293 93),Z6412,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u107 Z2237 107),(R u107 Z3044 107),Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1353,Z6540,Z1353,Z1353⟩,(R u45 Z2312 45),Z3087⟩,⟨⟨(R Z244 u77 77),(R (R Z4981 u12 12) u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1507 29),(R (R Z7277 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2531 49),Z3493⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5336 u20 20),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,Z1829,(R u118 Z2762 118),Z3797⟩,⟨⟨Z1065,(R (R Z6027 u64 64) u128 128),Z1065,Z1065⟩,(R u39 Z2033 39),Z2962,(R (R (R Z4102 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4924 u12 12) u76 76) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1394,(R (R Z6600 u64 64) u128 128),Z1394,Z1394⟩,(R u45 Z2335 45),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u72 Z289 72),(R (R Z5001 u12 12) u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1567 29),(R (R Z7611 u64 64) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2579 49),Z3574⟩,⟨⟨(R Z906 u20 20),(R Z5381 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1851,(R u118 Z2781 118),Z3860⟩,⟨⟨(R u24 Z1154 24),Z6132,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 (R u107 Z2122 107) 109),Z2991,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4942 u12 12) u20 20) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1437 u12 12) u20 20),Z6692,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,(R Z2457 u16 16),(R Z3260 u128 128)⟩,⟨⟨(R u72 Z383 72),(R (R Z5022 u12 12) u76 76),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7734,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2617 113),Z3633⟩,⟨⟨Z967,Z5613,Z967,Z967⟩,Z1869,Z2828,(R (R Z3898 u12 12) u76 76)⟩,⟨⟨(R u24 Z1216 24),Z6244,(R u24 Z1216 24),(R u24 Z1216 24)⟩,Z2184,(R u107 Z3028 107),Z4354⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4963 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1483 29),(R (R Z6868 u64 64) u128 128),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2509 113),Z3359⟩,⟨⟨(R Z483 u12 12),(R (R Z5052 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1789 u43 43),(R (R Z7814 u64 64) u128 128),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2664,Z3729⟩,⟨⟨Z1023,Z5784,Z1023,Z1023⟩,Z1961,Z2872,(R (R Z4074 u12 12) u76 76)⟩,⟨⟨Z1311,Z6428,Z1311,Z1311⟩,(R u107 Z2241 107),Z3054,(R Z4538 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4655 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1357,Z6556,Z1357,Z1357⟩,(R u109 Z2318 109),Z3094⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4987 u12 12) u76 76),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u93 Z1533 93),(R (R Z7369 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2551 113),Z3500⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5345 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1833,(R u118 Z2769 118),Z3823⟩,⟨⟨(R u93 Z1082 93),Z6060,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2068,Z2975,(R (R Z4108 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4928 u12 12) u76 76) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1406,Z6620,Z1406,Z1406⟩,(R u109 (R u78 Z2362 78) 109),Z3158⟩,⟨⟨(R u78 Z293 78),(R (R (R (R Z5007 u12 12) u76 76) u96 96) u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1592 93),(R (R Z7696 u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2589 49),Z3585⟩,⟨⟨Z924,Z5434,Z924,Z924⟩,Z1855,Z2787,Z3873⟩,⟨⟨Z1187,Z6148,Z1187,Z1187⟩,Z2152,Z2996,(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4948 u12 12) u20 20) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1448,(R (R Z6708 u64 64) u128 128),Z1448,Z1448⟩,(R (R Z2461 u16 16) u64 64),Z3318⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5027 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1730,(R (R Z7753 u64 64) u128 128),Z1730,Z1730⟩,Z2640,Z3642⟩,⟨⟨Z971,Z5669,Z971,Z971⟩,(R u45 (R u39 Z1885 39) 45),(R Z2836 u103 103),(R (R (R Z4056 u12 12) u76 76) u79 79)⟩,⟨⟨(R u29 Z1260 29),Z6268,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u107 Z2220 107),Z3032,(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4967 u12 12) u76 76),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1488 93),(R (R Z6991 u64 64) u128 128),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2513 113),Z3417⟩,⟨⟨(R u78 Z503 78),(R (R Z5056 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1814 u103 103),(R (R Z7831 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2669,Z3756⟩,⟨⟨Z1030,Z5968,Z1030,Z1030⟩,(R u118 Z1969 118),(R u49 Z2895 49),(R (R (R Z4078 u12 12) u76 76) u96 96)⟩,⟨⟨Z1327,(R (R Z6448 u64 64) u128 128),Z1327,Z1327⟩,Z2259,Z3061,(R Z4551 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1341,Z6512,Z1341,Z1341⟩,Z2282,Z3072⟩,⟨⟨(R u72 Z174 72),(R (R (R Z4974 u12 12) u76 76) u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1495 93),(R (R Z7127 u64 64) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2519 113),Z3462⟩,⟨⟨Z529,(R (R Z5242 u79 79) u112 112),Z529,Z529⟩,Z1822,Z2677,Z3762⟩,⟨⟨(R Z1038 u88 88),Z6000,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u39 Z1996 39),(R u113 Z2928 113),(R (R Z4084 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4703 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1368,(R (R Z6568 u64 64) u128 128),Z1368,Z1368⟩,(R u109 Z2325 109),Z3102⟩,⟨⟨(R u78 Z282 78),(R (R Z4992 u12 12) u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1554 29),(R (R Z7538 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2556 113),Z3517⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5360 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1838,(R u118 Z2774 118),Z3842⟩,⟨⟨(R u24 Z1107 24),Z6088,(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2083,Z2984,(R (R Z4114 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4935 u12 12) u76 76) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1411,Z6644,Z1411,Z1411⟩,(R u45 Z2385 45),(R Z3207 u128 128)⟩,⟨⟨(R u39 Z318 39),(R (R Z5012 u12 12) u76 76),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7710,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2604 113),Z3614⟩,⟨⟨Z934,Z5529,Z934,Z934⟩,Z1860,Z2802,Z3879⟩,⟨⟨(R Z1197 u88 88),Z6196,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2171,Z3003,(R Z4274 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4953 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R Z6778 u64 64) u128 128),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,(R u49 Z2497 49),Z3333⟩,⟨⟨Z406,(R (R Z5040 u12 12) u76 76),Z406,Z406⟩,⟨Z1749,(R (R Z7781 u64 64) u128 128),Z1749,Z1749⟩,(R Z2651 u20 20),Z3672⟩,⟨⟨Z983,(R Z5736 u96 96),Z983,Z983⟩,Z1937,Z2846,(R (R Z4062 u12 12) u76 76)⟩,⟨⟨(R u93 Z1286 93),(R (R Z6292 u64 64) u128 128),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u107 Z2234 107),Z3038,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4604 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1348,(R (R Z6532 u64 64) u128 128),Z1348,Z1348⟩,(R u45 Z2300 45),Z3081⟩,⟨⟨(R u1 Z195 1),(R (R Z4978 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1502 29),(R (R Z7247 u64 64) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2525 49),Z3488⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5329 u20 20) u96 96),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1826,(R Z2705 u54 54),Z3793⟩,⟨⟨Z1042,Z6020,Z1042,Z1042⟩,(R u39 Z2003 39),Z2949,(R (R Z4094 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4921 u12 12) u20 20) u76 76) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1381,Z6588,Z1381,Z1381⟩,(R u45 Z2331 45),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u72 Z286 72),(R (R Z4998 u12 12) u76 76),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1564 29),Z7588,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2576 49),Z3564⟩,⟨⟨Z900,(R Z5378 u20 20),Z900,Z900⟩,Z1848,(R u118 Z2778 118),Z3854⟩,⟨⟨(R u24 Z1149 24),Z6108,(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u109 Z2115 109),Z2988,(R (R Z4119 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4939 u12 12) u20 20) u76 76),Z88,Z88⟩,⟨Z1417,Z6664,Z1417,Z1417⟩,(R u45 Z2398 45),(R Z3235 u64 64)⟩,⟨⟨(R u72 Z332 72),(R (R Z5018 u12 12) u76 76),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7729 u64 64) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2614 113),Z3619⟩,⟨⟨(R Z958 u20 20),Z5568,(R Z958 u20 20),(R Z958 u20 20)⟩,Z1865,Z2818,Z3884⟩,⟨⟨(R u24 Z1203 24),Z6220,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2180,(R Z3020 u43 43),(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4959 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1475 29),(R (R Z6847 u64 64) u128 128),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2506 113),Z3352⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5049 u12 12) u76 76) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1762,Z7801,Z1762,Z1762⟩,Z2659,Z3684⟩,⟨⟨Z988,(R Z5752 u96 96),Z988,Z988⟩,(R u118 Z1953 118),(R (R Z2861 u54 54) u64 64),(R (R Z4068 u12 12) u76 76)⟩,⟨⟨(R u93 Z1299 93),Z6416,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u107 Z2238 107),(R u107 Z3045 107),Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4612,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1354,Z6541,Z1354,Z1354⟩,(R u109 Z2313 109),Z3088⟩,⟨⟨Z247,(R (R Z4982 u12 12) u76 76),Z247,Z247⟩,⟨(R u29 Z1509 29),(R (R Z7291 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2532 49),Z3495⟩,⟨⟨(R Z747 u16 16),(R Z5340 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1830,(R u118 Z2763 118),Z3799⟩,⟨⟨(R u93 Z1070 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u39 Z2035 39),Z2965,(R (R (R Z4103 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4925 u12 12) u76 76) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1395,Z6604,Z1395,Z1395⟩,(R u45 Z2337 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u78 Z290 78),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1568 29),(R (R Z7617 u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2586 49),Z3575⟩,⟨⟨(R Z907 u20 20),(R (R Z5411 u20 20) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,Z1852,(R u118 Z2782 118),Z3861⟩,⟨⟨(R u24 Z1155 24),Z6136,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2136,Z2993,(R (R Z4210 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4943 u12 12) u20 20) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1439 u12 12) u20 20),Z6696,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,(R (R Z2458 u16 16) u64 64),(R Z3261 u128 128)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1712,Z7739,Z1712,Z1712⟩,Z2626,Z3635⟩,⟨⟨Z968,Z5614,Z968,Z968⟩,Z1870,Z2831,(R (R Z3899 u12 12) u76 76)⟩,⟨⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z6252,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,Z2185,Z3029,Z4362⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4964 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1484 93),(R (R Z6873 u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2510 113),Z3372⟩,⟨⟨(R u78 Z491 78),(R (R Z5053 u12 12) u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u107 Z1799 107),(R (R Z7816 u64 64) u128 128),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2665,Z3732⟩,⟨⟨Z1024,Z5956,Z1024,Z1024⟩,(R u118 Z1962 118),(R u118 Z2878 118),(R (R Z4075 u12 12) u76 76)⟩,⟨⟨Z1321,Z6436,Z1321,Z1321⟩,Z2242,Z3055,(R Z4540 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4660,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1358,Z6560,Z1358,Z1358⟩,(R u109 Z2319 109),Z3098⟩,⟨⟨(R Z270 u8 8),(R (R Z4988 u12 12) u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z7376 u64 64) u128 128),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2552 113),Z3501⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5349 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1834,(R u118 Z2770 118),Z3826⟩,⟨⟨(R u93 Z1083 93),Z6068,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u72 Z2069 72),Z2976,(R (R Z4110 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4930 u12 12) u76 76) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1407,Z6624,Z1407,Z1407⟩,(R u109 Z2363 109),(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z300,(R (R (R Z5008 u12 12) u76 76) u96 96),Z300,Z300⟩,⟨(R u93 Z1594 93),Z7697,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2590 49),Z3589⟩,⟨⟨Z926,Z5441,Z926,Z926⟩,Z1856,(R u39 Z2795 39),Z3874⟩,⟨⟨Z1191,Z6156,Z1191,Z1191⟩,Z2156,Z2997,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4949 u12 12) u20 20) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1454,(R (R Z6712 u64 64) u128 128),Z1454,Z1454⟩,(R u49 Z2490 49),Z3325⟩,⟨⟨(R u72 Z392 72),(R (R Z5028 u12 12) u76 76),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1733,(R (R Z7758 u64 64) u128 128),Z1733,Z1733⟩,Z2642,Z3644⟩,⟨⟨Z979,Z5670,Z979,Z979⟩,(R u109 Z1905 109),(R Z2837 u103 103),(R (R (R Z4058 u12 12) u20 20) u76 76)⟩,⟨⟨(R u29 Z1266 29),Z6272,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u107 Z2223 107),(R u107 Z3033 107),Z4406⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4968 u12 12) u76 76) u96 96),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1489 93),(R (R Z7008 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2514 113),Z3422⟩,⟨⟨(R u78 Z504 78),(R (R Z5196 u20 20) u79 79),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1818,(R (R Z7832 u64 64) u128 128),Z1818,Z1818⟩,Z2671,Z3758⟩,⟨⟨Z1031,Z5980,Z1031,Z1031⟩,Z1972,(R u49 Z2902 49),(R (R (R Z4079 u12 12) u76 76) u96 96)⟩,⟨⟨Z1328,Z6496,Z1328,Z1328⟩,(R (R Z2266 u12 12) u43 43),Z3062,(R Z4552 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1343,Z6520,Z1343,Z1343⟩,(R (R Z2294 u76 76) u112 112),(R Z3075 u64 64)⟩,⟨⟨(R u72 Z180 72),(R (R Z4975 u12 12) u76 76),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1497 93),(R (R Z7136 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2521 113),Z3463⟩,⟨⟨(R (R Z536 u12 12) u43 43),(R (R Z5304 u79 79) u112 112),(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,Z1823,Z2678,Z3763⟩,⟨⟨Z1039,Z6004,Z1039,Z1039⟩,(R u39 Z1998 39),(R u113 Z2933 113),(R (R Z4086 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4707 u112 112),Z35,Z35⟩,⟨Z1369,Z6572,Z1369,Z1369⟩,(R u109 (R Z2328 u77 77) 109),(R Z3103 u128 128)⟩,⟨⟨Z283,(R (R Z4993 u12 12) u76 76),Z283,Z283⟩,⟨(R u29 Z1555 29),(R (R Z7545 u64 64) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2557 113),Z3545⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5363 u20 20) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1845,(R u118 Z2775 118),Z3843⟩,⟨⟨(R u118 Z1140 118),Z6092,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u45 Z2089 45),Z2985,(R (R Z4115 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4936 u12 12) u76 76) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1412,Z6648,Z1412,Z1412⟩,(R u45 Z2386 45),Z3211⟩,⟨⟨(R u39 Z320 39),(R (R Z5014 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7711 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2605 113),Z3615⟩,⟨⟨Z936,(R Z5541 u96 96),Z936,Z936⟩,Z1861,(R u39 Z2807 39),Z3880⟩,⟨⟨(R Z1198 u88 88),Z6200,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2176,Z3004,(R Z4276 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4954 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1471 29),(R (R Z6805 u64 64) u128 128),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2499 49),Z3335⟩,⟨⟨(R u1 Z408 1),(R (R Z5041 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1755,(R (R Z7786 u64 64) u128 128),Z1755,Z1755⟩,(R Z2652 u20 20),Z3674⟩,⟨⟨Z984,(R Z5737 u96 96),Z984,Z984⟩,(R Z1945 u54 54),(R u24 Z2847 24),(R (R Z4064 u12 12) u76 76)⟩,⟨⟨(R u93 Z1287 93),(R (R Z6400 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u107 Z2235 107),(R u107 Z3042 107),Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4607,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1349,Z6533,Z1349,Z1349⟩,(R u45 Z2301 45),Z3082⟩,⟨⟨(R u65 Z221 65),(R (R Z4979 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1504 29),(R (R Z7264 u64 64) u128 128),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2526 49),Z3489⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5330 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1827,(R u118 (R u113 Z2708 113) 118),Z3794⟩,⟨⟨(R u29 Z1044 29),Z6024,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2030,Z2958,(R (R Z4095 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4922 u12 12) u76 76) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1382,Z6592,Z1382,Z1382⟩,(R u45 Z2332 45),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R (R Z4999 u12 12) u76 76),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u29 Z1565 29),(R (R Z7596 u64 64) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2577 49),Z3566⟩,⟨⟨Z901,(R Z5379 u20 20),Z901,Z901⟩,Z1849,(R u118 Z2779 118),Z3855⟩,⟨⟨(R u24 Z1151 24),Z6120,(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R u109 Z2116 109),Z2989,(R (R Z4120 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4940 u12 12) u20 20) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1420,Z6668,Z1420,Z1420⟩,(R u109 (R u107 Z2420 107) 109),(R Z3258 u128 128)⟩,⟨⟨(R u72 Z380 72),(R (R Z5019 u12 12) u76 76),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7731 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2615 113),Z3620⟩,⟨⟨(R Z959 u20 20),Z5588,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1866,Z2820,Z3885⟩,⟨⟨(R u24 Z1205 24),Z6224,(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z2182,(R Z3023 u43 43),Z4344⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4961 u12 12) u76 76) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1476 29),(R (R Z6855 u64 64) u128 128),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2507 113),Z3355⟩,⟨⟨(R Z455 u77 77),(R (R (R Z5050 u12 12) u76 76) u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1763,(R (R Z7802 u64 64) u128 128),Z1763,Z1763⟩,Z2662,Z3708⟩,⟨⟨Z1018,Z5772,Z1018,Z1018⟩,(R u118 Z1956 118),(R u118 Z2867 118),(R (R Z4070 u12 12) u76 76)⟩,⟨⟨Z1304,Z6420,Z1304,Z1304⟩,(R u107 Z2239 107),Z3047,(R Z4519 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1355,Z6544,Z1355,Z1355⟩,(R u109 Z2314 109),Z3092⟩,⟨⟨Z266,(R (R Z4984 u12 12) u76 76),Z266,Z266⟩,⟨(R u93 Z1531 93),(R (R Z7352 u64 64) u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u118 (R u113 Z2549 113) 118),Z3496⟩,⟨⟨(R Z748 u16 16),(R (R Z5341 u20 20) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1831,(R u118 Z2764 118),Z3800⟩,⟨⟨(R u93 Z1076 93),Z6036,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u39 Z2038 39),Z2970,(R (R (R Z4104 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4926 u12 12) u76 76) u79 79) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1396,Z6608,Z1396,Z1396⟩,(R u109 Z2360 109),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u78 Z291 78),(R (R (R Z5003 u12 12) u76 76) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1569 29),Z7688,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2587 49),Z3581⟩,⟨⟨Z920,(R Z5412 u20 20),Z920,Z920⟩,Z1853,(R u118 Z2783 118),Z3866⟩,⟨⟨(R u24 Z1158 24),Z6140,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2150,Z2994,(R (R Z4211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4945 u12 12) u20 20) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1441,(R (R Z6700 u64 64) u128 128),Z1441,Z1441⟩,(R (R Z2459 u16 16) u64 64),Z3263⟩,⟨⟨(R u72 Z386 72),(R (R Z5025 u12 12) u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1723,(R (R Z7740 u64 64) u128 128),Z1723,Z1723⟩,Z2628,Z3639⟩,⟨⟨Z969,(R Z5656 u96 96),Z969,Z969⟩,(R u45 (R u39 Z1873 39) 45),(R Z2834 u103 103),(R (R (R Z4054 u12 12) u76 76) u79 79)⟩,⟨⟨Z1254,Z6260,Z1254,Z1254⟩,Z2187,Z3030,Z4367⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4965 u12 12) u76 76),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1485 93),(R (R Z6880 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2511 113),Z3375⟩,⟨⟨(R u78 Z492 78),(R (R Z5054 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u107 Z1800 107),(R (R Z7822 u64 64) u128 128),(R u107 Z1800 107),(R u107 Z1800 107)⟩,Z2667,Z3733⟩,⟨⟨Z1025,Z5960,Z1025,Z1025⟩,Z1963,(R (R Z2891 u88 88) u128 128),(R (R Z4076 u12 12) u76 76)⟩,⟨⟨Z1322,Z6440,Z1322,Z1322⟩,Z2253,Z3056,(R Z4547 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1359,Z6564,Z1359,Z1359⟩,(R u109 Z2320 109),(R Z3099 u128 128)⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R (R Z4989 u12 12) u76 76),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u93 Z1535 93),(R (R Z7382 u64 64) u128 128),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u118 (R u113 Z2553 113) 118),Z3503⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5350 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1835,(R u118 Z2771 118),Z3829⟩,⟨⟨Z1095,Z6072,Z1095,Z1095⟩,(R u72 Z2072 72),Z2978,(R (R Z4111 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4932 u12 12) u76 76) u79 79) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1408,(R (R Z6628 u64 64) u128 128),Z1408,Z1408⟩,(R u109 (R u78 Z2364 78) 109),(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z314,(R (R (R Z5009 u12 12) u76 76) u96 96),Z314,Z314⟩,⟨(R u24 Z1617 24),(R (R Z7704 u64 64) u128 128),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u49 Z2591 49),Z3591⟩,⟨⟨Z929,Z5470,Z929,Z929⟩,Z1857,Z2796,Z3875⟩,⟨⟨Z1193,Z6164,Z1193,Z1193⟩,Z2157,Z2998,(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4950 u12 12) u20 20) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z6730 u64 64) u128 128),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,(R u49 Z2492 49),Z3327⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1735,(R (R Z7765 u64 64) u128 128),Z1735,Z1735⟩,Z2645,Z3649⟩,⟨⟨Z980,Z5671,Z980,Z980⟩,(R u109 Z1906 109),(R Z2838 u103 103),(R (R (R Z4059 u12 12) u20 20) u76 76)⟩,⟨⟨(R u29 Z1267 29),Z6280,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u107 Z2224 107),Z3034,Z4412⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4969 u12 12) u76 76),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1490 93),(R (R Z7015 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2515 113),Z3424⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5197 u20 20) u79 79) u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1819,Z2672,Z3759⟩,⟨⟨Z1035,Z5988,Z1035,Z1035⟩,(R u39 Z1983 39),Z2916,(R (R (R Z4080 u12 12) u76 76) u96 96)⟩,⟨⟨Z1329,Z6500,Z1329,Z1329⟩,(R u107 Z2270 107),Z3066,Z4556⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4602 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1346,Z6524,Z1346,Z1346⟩,(R u45 Z2297 45),(R Z3078 u64 64)⟩,⟨⟨(R u72 Z186 72),(R (R Z4976 u12 12) u76 76),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z7144 u64 64) u128 128),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,Z2522,Z3464⟩,⟨⟨(R u107 Z554 107),(R Z5326 u20 20),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1824,Z2679,Z3764⟩,⟨⟨(R Z1040 u88 88),Z6008,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u39 Z1999 39),Z2942,(R (R Z4087 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1370,Z6576,Z1370,Z1370⟩,Z2329,(R Z3104 u128 128)⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z4995 u12 12) u76 76),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u29 Z1556 29),(R (R Z7551 u64 64) u128 128),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2558 113),Z3547⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5372 u20 20) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1846,(R u118 Z2776 118),Z3847⟩,⟨⟨(R Z1142 u88 88),Z6096,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u45 Z2090 45),Z2986,(R (R Z4116 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4937 u12 12) u20 20) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1413,(R (R Z6652 u64 64) u128 128),Z1413,Z1413⟩,(R u45 (R u39 Z2396 39) 45),(R Z3233 u64 64)⟩,⟨⟨(R Z321 u8 8),(R (R (R Z5016 u12 12) u76 76) u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7717 u64 64) u128 128),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2612 113),Z3616⟩,⟨⟨Z953,Z5548,Z953,Z953⟩,Z1862,Z2815,Z3881⟩,⟨⟨(R Z1199 u88 88),Z6208,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2177,Z3006,Z4314⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4955 u12 12) u76 76) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1472 29),(R (R Z6817 u64 64) u128 128),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2502 49),Z3339⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5047 u12 12) u76 76) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1759,(R (R Z7795 u64 64) u128 128),Z1759,Z1759⟩,(R Z2653 u20 20),Z3675⟩,⟨⟨Z985,(R Z5749 u96 96),Z985,Z985⟩,(R Z1948 u54 54),(R u24 Z2850 24),(R (R Z4065 u12 12) u76 76)⟩,⟨⟨(R u93 Z1292 93),Z6408,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u107 Z2236 107),Z3043,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4608,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1350,Z6536,Z1350,Z1350⟩,(R u45 Z2306 45),Z3086⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4980 u12 12) u76 76) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1505 29),(R (R Z7271 u64 64) u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2530 49),Z3491⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5331 u20 20),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z1828,(R u118 (R u113 Z2713 113) 118),Z3795⟩,⟨⟨(R u29 Z1051 29),(R (R Z6025 u64 64) u128 128),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u39 Z2032 39),Z2959,(R (R Z4096 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4923 u12 12) u76 76) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1386,Z6596,Z1386,Z1386⟩,(R u45 Z2334 45),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z5000 u12 12) u76 76),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u29 Z1566 29),(R (R Z7604 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2578 49),Z3572⟩,⟨⟨(R Z904 u20 20),(R Z5380 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,Z1850,(R u118 Z2780 118),Z3857⟩,⟨⟨(R u24 Z1152 24),Z6128,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R u109 (R u107 Z2121 107) 109),Z2990,(R Z4199 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z4941 u12 12) u20 20) u76 76) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1426,(R (R Z6672 u64 64) u128 128),Z1426,Z1426⟩,(R Z2456 u64 64),(R Z3259 u128 128)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5020 u12 12) u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2616 113),Z3632⟩,⟨⟨(R Z960 u20 20),Z5595,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1868,Z2822,Z3886⟩,⟨⟨(R u24 Z1210 24),(R (R Z6232 u64 64) u128 128),(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z2183,Z3026,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4962 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1477 29),(R (R Z6862 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2508 113),Z3357⟩,⟨⟨Z459,(R (R Z5051 u12 12) u76 76),Z459,Z459⟩,⟨Z1765,Z7806,Z1765,Z1765⟩,Z2663,Z3712⟩,⟨⟨Z1019,Z5783,Z1019,Z1019⟩,(R u118 Z1960 118),(R u118 Z2869 118),(R (R Z4071 u12 12) u76 76)⟩,⟨⟨Z1307,Z6424,Z1307,Z1307⟩,(R u107 Z2240 107),Z3052,(R (R Z4535 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1356,Z6548,Z1356,Z1356⟩,(R u109 Z2316 109),Z3093⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4986 u12 12) u76 76) u112 112),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z7361 u64 64) u128 128),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2550 113),Z3498⟩,⟨⟨Z830,(R Z5342 u20 20),Z830,Z830⟩,Z1832,(R u118 Z2768 118),Z3803⟩,⟨⟨(R u93 Z1077 93),Z6052,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2044,Z2973,(R (R Z4107 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4927 u12 12) u76 76) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1402,Z6616,Z1402,Z1402⟩,(R u109 Z2361 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z292,(R (R (R Z5005 u12 12) u76 76) u96 96),Z292,Z292⟩,⟨(R u93 Z1590 93),Z7689,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2588 49),Z3582⟩,⟨⟨Z921,(R Z5414 u20 20),Z921,Z921⟩,Z1854,(R u118 Z2785 118),Z3868⟩,⟨⟨Z1167,Z6144,Z1167,Z1167⟩,Z2151,Z2995,(R (R Z4212 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z4947 u12 12) u20 20) u76 76) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1443,Z6704,Z1443,Z1443⟩,(R (R Z2460 u16 16) u64 64),Z3317⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z5026 u12 12) u76 76),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1729,(R (R Z7747 u64 64) u128 128),Z1729,Z1729⟩,Z2633,Z3641⟩,⟨⟨Z970,Z5668,Z970,Z970⟩,(R u45 Z1879 45),Z2835,(R (R (R Z4055 u12 12) u76 76) u79 79)⟩,⟨⟨(R u29 Z1255 29),Z6264,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u107 Z2217 107),(R u107 Z3031 107),(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4966 u12 12) u76 76),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z6882 u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2512 113),Z3382⟩,⟨⟨(R u78 Z502 78),(R (R Z5055 u12 12) u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u107 Z1811 107),(R (R Z7829 u64 64) u128 128),(R u107 Z1811 107),(R u107 Z1811 107)⟩,Z2668,Z3735⟩,⟨⟨Z1029,Z5964,Z1029,Z1029⟩,(R u118 Z1967 118),Z2893,(R (R (R Z4077 u12 12) u76 76) u96 96)⟩,⟨⟨Z1323,Z6444,Z1323,Z1323⟩,Z2254,Z3060,(R Z4550 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1360,(R (R Z6565 u64 64) u128 128),Z1360,Z1360⟩,(R u109 Z2322 109),(R Z3100 u128 128)⟩,⟨⟨(R u72 Z276 72),(R (R Z4990 u12 12) u76 76),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z7521 u64 64) u128 128),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u118 (R u113 Z2554 113) 118),Z3505⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5353 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1836,(R u118 Z2772 118),Z3830⟩,⟨⟨(R u24 Z1096 24),Z6076,(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u72 Z2075 72),Z2979,(R (R Z4112 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4933 u12 12) u76 76) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1409,Z6632,Z1409,Z1409⟩,(R u109 (R u78 Z2365 78) 109),(R Z3181 u64 64)⟩,⟨⟨(R u39 Z315 39),(R (R (R Z5010 u12 12) u76 76) u96 96),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7705,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2602 113),Z3596⟩,⟨⟨Z932,Z5522,Z932,Z932⟩,Z1858,(R u39 Z2797 39),Z3876⟩,⟨⟨(R Z1195 u88 88),(R (R Z6168 u64 64) u128 128),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2158,Z2999,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4951 u12 12) u20 20) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R Z6747 u64 64) u128 128),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,(R u49 Z2494 49),Z3328⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5038 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1736,(R (R Z7767 u64 64) u128 128),Z1736,Z1736⟩,Z2649,Z3651⟩,⟨⟨Z981,Z5702,Z981,Z981⟩,(R Z1920 u103 103),(R Z2839 u103 103),(R (R (R Z4060 u12 12) u20 20) u76 76)⟩,⟨⟨Z1278,Z6284,Z1278,Z1278⟩,(R u107 Z2225 107),(R u107 Z3035 107),Z4415⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4970 u12 12) u76 76),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1492 93),(R (R Z7021 u64 64) u128 128),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2516 113),Z3427⟩,⟨⟨Z512,(R (R Z5198 u20 20) u79 79),Z512,Z512⟩,Z1820,Z2674,Z3760⟩,⟨⟨(R Z1036 u88 88),Z5992,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u39 Z1984 39),(R u113 Z2921 113),(R (R Z4082 u12 12) u76 76)⟩,⟨⟨Z1330,Z6504,Z1330,Z1330⟩,(R u107 Z2271 107),Z3067,Z4564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21303 ok21303)
