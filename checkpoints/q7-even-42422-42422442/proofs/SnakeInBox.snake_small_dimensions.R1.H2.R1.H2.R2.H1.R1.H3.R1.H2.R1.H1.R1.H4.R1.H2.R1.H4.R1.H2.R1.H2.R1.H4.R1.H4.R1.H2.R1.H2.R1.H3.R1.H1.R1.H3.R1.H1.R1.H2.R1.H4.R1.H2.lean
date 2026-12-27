import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s13821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 134149546344456) (lf 57349) (lf 57349)) (lf 8120639541) (lf 1080992019110461640) (lf 918820090991149084)) (node (node (lf 13624254603) (lf 127552879132686) (lf 13624254603) (lf 13624254603)) (lf 127007083520135) (lf 9298276040563618382004) (lf 1144030862041055272)) (node (node (lf 156132597465100) (lf 8707691955289546227748) (lf 156132597465100) (lf 156132597465100)) (lf 5839167571) (lf 3473693) (lf 9150539923744552026166)) (node (node (lf 130304007577741) (lf 114362497499206) (lf 130304007577741) (lf 130304007577741)) (lf 1990885) (lf 3539321) (lf 6051198663690790535176))) (node (node (node (lf 872488965) (lf 90169349013516) (lf 872488965) (lf 872488965)) (lf 1482909) (lf 132507057823949) (lf 138548935098396)) (node (node (lf 385039) (lf 7674728321559367811092) (lf 385039) (lf 385039)) (lf 57729259970569) (lf 140204310421687) (lf 9298059827641410191404)) (node (node (lf 1351843) (lf 6789194543922755797030) (lf 1351843) (lf 1351843)) (lf 12618104422856248672278) (lf 3359023) (lf 9371909865326282195008)) (node (lf 130853629116558) (lf 7315693605) (lf 10469531676) (lf 8707538817509052563464))) (node (node (node (lf 13221798021) (lf 5534689832924518449166) (lf 13221798021) (lf 13221798021)) (lf 175926223028280) (lf 140203773452463) (lf 11677319208)) (node (node (lf 1225005487863463944) (lf 91269531746326) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 12175328511995280900106) (lf 16712130745) (lf 136351119769646)) (node (node (lf 26940786663461) (lf 9002893910262034235440) (lf 26940786663461) (lf 26940786663461)) (lf 761931) (lf 3293511) (lf 136353133035596)) (node (lf 132504104607919) (lf 7047274535) (lf 11678277678) (lf 7305703361494888349704))) (node (node (node (lf 13355835527) (lf 7305703364793423233038) (lf 13355835527) (lf 13355835527)) (lf 46734412161093) (lf 1085498367919390896) (lf 1080969471201902632)) (node (node (lf 188435) (lf 8707908120375079010326) (lf 188435) (lf 188435)) (lf 8707854109071898132676) (lf 17114775790) (lf 117659824472116)) (node (node (lf 31339370061833) (lf 9076734934150581715000) (lf 31339370061833) (lf 31339370061833)) (lf 794719) (lf 3408225) (lf 9150666041026793046100)) (node (lf 65424633159703) (lf 1908841) (lf 14362001443) (lf 9002893888271801679880)))) (node (node (node (node (lf 1204357) (lf 7674485122781442850828) (lf 1204357) (lf 1204357)) (lf 136901614297269) (lf 7449976939) (lf 6641611578635998052380)) (node (node (lf 5167620109) (lf 82473304375316) (lf 5167620109) (lf 5167620109)) (lf 1035937878814244998) (lf 2023543) (lf 7084333445201925619756)) (node (node (lf 10537312397) (lf 8707745998485074772004) (lf 10537312397) (lf 10537312397)) (lf 64327135043605) (lf 3408159) (lf 112163071557696)) (node (node (lf 1433647) (lf 127557308317776) (lf 1433647) (lf 1433647)) (lf 1892515) (lf 3416479) (lf 7231790284410349322248))) (node (node (node (lf 4630618117) (lf 96766418878476) (lf 4630618117) (lf 4630618117)) (lf 2072733) (lf 9298240007368016167084) (lf 783720896249823272)) (node (node (lf 11678113930) (lf 9002947938064399990804) (lf 11678113930) (lf 11678113930)) (lf 128106595147973) (lf 9372063017957968363734) (lf 136350985551916)) (node (node (lf 88255274414891845003001860) (lf 8560118003799113007142) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14430036119) (lf 3375425) (lf 117661166649416)) (node (lf 4362477615) (lf 16443580645) (lf 94568939094056) (lf 6789140484234552836104))) (node (node (node (lf 1543626759) (lf 6493929531958414721038) (lf 1543626759) (lf 1543626759)) (lf 1581241) (lf 1144046262788341934) (lf 819754091852234792)) (node (node (lf 1543675923) (lf 7231952421693516349462) (lf 1543675923) (lf 1543675923)) (lf 1679437) (lf 1121531563521933496) (lf 9150666020136072118318)) (node (node (lf 31339370061863) (lf 114361021104176) (lf 31339370061863) (lf 31339370061863)) (lf 1810635) (lf 3178833) (lf 136353669906516)) (node (lf 131954281685166) (lf 7986798631) (lf 12080930868) (lf 96766150443016))) (node (node (node (lf 1122313) (lf 7231952417295469838350) (lf 1122313) (lf 1122313)) (lf 97926681115941660810297348) (lf 16577896691) (lf 963880277192015912)) (node (node (lf 5838921751) (lf 6494001601647080685604) (lf 5838921751) (lf 5838921751)) (lf 8707854109071898083468) (lf 3195139) (lf 139650057355316)) (node (node (lf 89464347826477860678582280) (lf 134152767569976) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15101321431) (lf 3211625) (lf 5239505895649074839560)) (node (lf 135252279746726) (lf 66527500509225) (lf 15033983072) (lf 8707754990291166740488)))) (node (node (node (node (lf 1335431) (lf 6789068428839538032652) (lf 1335431) (lf 1335431)) (lf 136352328261812) (lf 16040943819) (lf 7527136358968959959068)) (node (node (lf 774704907278172292) (lf 6789149498030877360148) (lf 774704907278172292) (lf 774704907278172292)) (lf 44535120453701) (lf 69826975162455) (lf 7896026213243641315372)) (node (node (lf 157236471513110) (lf 8707755005684329529380) (lf 157236471513110) (lf 157236471513110)) (lf 14295916741) (lf 3178789) (lf 131954281152576)) (node (node (lf 91277957943850287122169870) (lf 8781713156148537688168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8929278100447367282850) (lf 3539325) (lf 9002677715489687502856))) (node (node (node (lf 10000343173) (lf 8560117989505461846028) (lf 10000343173) (lf 10000343173)) (lf 8523358271) (lf 69826572574823) (lf 954857684640038952)) (node (node (lf 5435940877) (lf 129752305074196) (lf 5435940877) (lf 5435940877)) (lf 128106595147913) (lf 9372063017957162926262) (lf 9371909854331165917228)) (node (node (lf 1026919682161262724) (lf 8707908129171172032550) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 15101255881) (lf 3522881) (lf 138551887888456)) (node (lf 62126769446957) (lf 15906676901) (lf 1335336) (lf 6494001586253917896712))) (node (node (node (lf 4764917767) (lf 9002686725987477143566) (lf 4764917767) (lf 4764917767)) (lf 581699) (lf 62129722695761) (lf 1135006070465789992)) (node (node (lf 5704687637) (lf 8781478923887937257494) (lf 5704687637) (lf 5704687637)) (lf 44535388872717) (lf 14020088513050675347548) (lf 7822284277342989189172)) (node (node (lf 57728185999399) (lf 129754184122416) (lf 57728185999399) (lf 57728185999399)) (lf 8389369941) (lf 3539285) (lf 136353804124246)) (node (lf 64325255864357) (lf 15638257863) (lf 12215148598) (lf 8560117987306438590472))) (node (node (node (lf 4899282953) (lf 9076626824669780443150) (lf 4899282953) (lf 4899282953)) (lf 8412670172896167502018) (lf 68727597867061) (lf 14362001448)) (node (node (lf 1543675913) (lf 8707610890496253411364) (lf 1543675913) (lf 1543675913)) (lf 7583965257) (lf 3547567) (lf 7896071254737473241142)) (node (node (lf 59926672416781) (lf 8560226106682844512324) (lf 59926672416781) (lf 59926672416781)) (lf 193520556818524) (lf 3309935) (lf 8707493781512778776584)) (node (lf 1515577) (lf 108807751456828358694338600) (lf 16912769148) (lf 8707800026287440527368)))) (node (node (node (node (lf 1597579) (lf 6493992581253686394892) (lf 1597579) (lf 1597579)) (lf 1581229) (lf 68726792233005) (lf 116558702215196)) (node (node (lf 918828892453707908) (lf 96766955749396) (lf 918828892453707908) (lf 918828892453707908)) (lf 44535120453641) (lf 140204444672215) (lf 8855301941074556616748)) (node (node (lf 1835164) (lf 8707908128071660404772) (lf 1835164) (lf 1835164)) (lf 121510330671253) (lf 3309863) (lf 8855392024062220468288)) (node (node (lf 131403384938639) (lf 135255903092846) (lf 131403384938639) (lf 131403384938639)) (lf 7047258181) (lf 3539327) (lf 7231799291609604079624))) (node (node (node (lf 11074117765) (lf 114358605185036) (lf 11074117765) (lf 11074117765)) (lf 8523341871) (lf 140203907735783) (lf 1116987273641295912)) (node (node (lf 3288440841) (lf 7231862349700968775702) (lf 3288440841) (lf 3288440841)) (lf 128106595131529) (lf 1693419988264484920) (lf 9298059828740921819182)) (node (node (lf 88859811120685952352403462) (lf 101166881374256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16711950537) (lf 3227973) (lf 116561923440716)) (node (lf 7583703081) (lf 1892455) (lf 810742501865848876) (lf 8707610875103090622472))) (node (node (node (lf 11208302727) (lf 6494001589552452780046) (lf 11208302727) (lf 11208302727)) (lf 1630403) (lf 132507192074417) (lf 918839882200645672)) (node (node (lf 954862087519248530) (lf 107762206408726) (lf 954862087519248530) (lf 954862087519248530)) (lf 130306155323589) (lf 2089087) (lf 7822320306140008218676)) (node (node (lf 57727649128485) (lf 8560172056890246201400) (lf 57727649128485) (lf 57727649128485)) (lf 8389369885) (lf 3359067) (lf 138554572243056)) (node (lf 1098979476296204436) (lf 16040911015) (lf 963875879145463872) (lf 7305793433487435923464))) (node (node (node (lf 13422895238) (lf 8560226076996030562318) (lf 13422895238) (lf 13422895238)) (lf 8412670172895966150788) (lf 112434528969722038816768052) (lf 1008922871206674472)) (node (node (lf 153935386165268) (lf 96768029491236) (lf 153935386165268) (lf 153935386165268)) (lf 132506252353741) (lf 3522841) (lf 109963377180726)) (node (node (lf 97318390243469) (lf 129755526299716) (lf 97318390243469) (lf 97318390243469)) (lf 876645) (lf 3277175) (lf 6493893499862860808200)) (node (lf 8120639543) (lf 136905372803301) (lf 963886879429279828) (lf 127552476479496))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 135249057988616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4362543145) (lf 1117020816129425608) (lf 10469310492)) (node (node (lf 13624270987) (lf 134149948997646) (lf 13624270987) (lf 13624270987)) (lf 127008023044231) (lf 9150688575524852891828) (lf 1080981565829988392)) (node (node (lf 1279072873654419468) (lf 101166076067876) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 16309215443) (lf 3490077) (lf 9298276005921082507318)) (node (node (lf 11611185293) (lf 8707908146763358076998) (lf 11611185293) (lf 11611185293)) (lf 1876131) (lf 3187075) (lf 6124985639985762959368))) (node (node (node (lf 2483101701) (lf 6494001588452941152268) (lf 2483101701) (lf 2483101701)) (lf 2072757) (lf 139104396091597) (lf 139648446742556)) (node (node (lf 95667109314694) (lf 7674737328758622568468) (lf 95667109314694) (lf 95667109314694)) (lf 57729796874249) (lf 140204310323415) (lf 116559775957036)) (node (node (lf 1368227) (lf 7674638259462424887334) (lf 1368227) (lf 1368227)) (lf 103367511432038389123694614) (lf 3359031) (lf 9298276011418640646208)) (node (lf 1450033) (lf 7852564549) (lf 13087506460) (lf 82472499068936))) (node (node (node (lf 1105927) (lf 6493920524759159963662) (lf 1105927) (lf 1105927)) (lf 175926223028272) (lf 1144046262788374758) (lf 954858784151683112)) (node (node (lf 1225023082331226120) (lf 6789194535126662774806) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 15772262603) (lf 16712114409) (lf 138550143057966)) (node (node (lf 31338833174565) (lf 7674737344151785357360) (lf 31338833174565) (lf 31338833174565)) (lf 680011) (lf 3342663) (lf 138552156323916)) (node (lf 132504104607917) (lf 7986864231) (lf 819754099167117364) (lf 7674638242969750470664))) (node (node (node (lf 11208417415) (lf 7674638246268285353998) (lf 11208417415) (lf 11208417415)) (lf 97926681115943860034904130) (lf 1085498367650955440) (lf 1116998268757737512)) (node (node (lf 450583) (lf 127553416003606) (lf 450583) (lf 450583)) (lf 8117504253868195217548) (lf 17114775774) (lf 131953475846196)) (node (node (lf 57728186064937) (lf 114361557975096) (lf 57728186064937) (lf 57728186064937)) (lf 8523604055) (lf 3514795) (lf 9298239993616737894484)) (node (lf 93696104730989123407855638) (lf 66527500738601) (lf 14362632278) (lf 107761266884616)))) (node (node (node (node (lf 1335429) (lf 78074720927756) (lf 1335429) (lf 1335429)) (lf 136902151184567) (lf 7449960523) (lf 98966515908636)) (node (node (lf 5167751181) (lf 6789140490831622602772) (lf 5167751181) (lf 5167751181)) (lf 8486466154191170060422) (lf 69827109511255) (lf 8855220876281263800364)) (node (node (lf 1286293) (lf 8781532974780047196196) (lf 1286293) (lf 1286293)) (lf 12544308438262509879364) (lf 3440927) (lf 7822338327135587500096)) (node (node (lf 26941189316623) (lf 129756331606096) (lf 26941189316623) (lf 26941189316623)) (lf 1990891) (lf 3441021) (lf 7305577260705321746440))) (node (node (node (lf 4630683653) (lf 7231952416195958210572) (lf 4630683653) (lf 4630683653)) (lf 4362592311) (lf 9298226494919463764140) (lf 810742494416699432)) (node (node (lf 11678113926) (lf 114359142055956) (lf 11678113926) (lf 11678113926)) (lf 110514274869385) (lf 9372063017957968363702) (lf 138550008840236)) (node (node (lf 810742502000967812) (lf 8707691956389057855526) (lf 810742502000967812) (lf 810742502000967812)) (lf 135804116066455) (lf 3408193) (lf 123158724870216)) (node (lf 7583703087) (lf 15638241477) (lf 98966985670696) (lf 8560027915313891016712))) (node (node (node (lf 2617368583) (lf 6789077437138304417806) (lf 2617368583) (lf 2617368583)) (lf 1581233) (lf 1144045712696983726) (lf 864790088797028392)) (node (node (lf 14161191059) (lf 7305739397988488773654) (lf 14161191059) (lf 14161191059)) (lf 44535388921925) (lf 1024123) (lf 9372026949020989390894)) (node (node (lf 26940786663433) (lf 8707908134668730171440) (lf 26940786663433) (lf 26940786663433)) (lf 1728715) (lf 3211601) (lf 138552693194836)) (node (lf 131954281685164) (lf 6912794663) (lf 954862087988478004) (lf 7231952413996934955016))) (node (node (node (lf 40134925950981) (lf 7305739393590442262542) (lf 40134925950981) (lf 40134925950981)) (lf 125907840344261) (lf 135256306770130) (lf 1135017065582231592)) (node (node (lf 117657878806662) (lf 6789149506826970382372) (lf 117657878806662) (lf 117657878806662)) (lf 1712209) (lf 3219847) (lf 7896161325630509187124)) (node (node (lf 3154485291) (lf 7674737355146901635140) (lf 3154485291) (lf 3154485291)) (lf 17114603743) (lf 3244397) (lf 6493884492663606050824)) (node (lf 135252279746710) (lf 108807751488355205487820872) (lf 16107462768) (lf 9002902895471056437256)))) (node (node (node (node (lf 1597575) (lf 6789077436038792790028) (lf 1597575) (lf 1597575)) (lf 516139) (lf 130857723322570) (lf 105563585773596)) (node (node (lf 918820095354028164) (lf 6789194534027151147028) (lf 918820095354028164) (lf 918820095354028164)) (lf 57729259987013) (lf 69826975031351) (lf 9371765739143089799212)) (node (node (lf 157236471513102) (lf 9076689887159191650340) (lf 157236471513102) (lf 157236471513102)) (lf 117112149942421) (lf 3195173) (lf 136352327729216)) (node (node (lf 97318524477583) (lf 135255500439656) (lf 97318524477583) (lf 97318524477583)) (lf 1876069) (lf 3359103) (lf 81372987424776))) (node (node (node (lf 11074084997) (lf 9076626823570268815372) (lf 11074084997) (lf 11074084997)) (lf 4228309039) (lf 13503521126143666995246) (lf 963864884028997672)) (node (node (lf 3288457225) (lf 134150351650836) (lf 3288457225) (lf 3288457225)) (lf 14027399365) (lf 2039929) (lf 105564793733166)) (node (node (lf 1368103) (lf 127554489745446) (lf 1368103) (lf 1368103)) (lf 16711950551) (lf 3547567) (lf 139651399532616)) (node (lf 7583703085) (lf 16443547845) (lf 116559171977256) (lf 6789149491433807593480))) (node (node (node (lf 4765048839) (lf 82472901722126) (lf 4765048839) (lf 4765048839)) (lf 614467) (lf 62129454063665) (lf 864791188308672552)) (node (node (lf 46732801187861) (lf 101165136543766) (lf 46732801187861) (lf 46732801187861)) (lf 130305886871749) (lf 1711436586065756268) (lf 9150449850652492824628)) (node (node (lf 57727112241161) (lf 130853695766576) (lf 57727112241161) (lf 57727112241161)) (lf 6241820701) (lf 3359063) (lf 138552827412566)) (node (lf 64324987297813) (lf 15638257831) (lf 12886237248) (lf 8707691939896383438856))) (node (node (node (lf 9195012228) (lf 101164599672846) (lf 9195012228) (lf 9195012228)) (lf 7822338331541218279556) (lf 66528305913909) (lf 16107044904)) (node (node (lf 3825393685) (lf 91270471270436) (lf 3825393685) (lf 3825393685)) (lf 12396716473473078755400) (lf 3457297) (lf 8265006136212335362102)) (node (node (lf 59926403915789) (lf 9002947964452679057476) (lf 59926403915789) (lf 59926403915789)) (lf 1843423) (lf 3482023) (lf 76974940848136)) (node (lf 3825655861) (lf 136905372803303) (lf 16912449603) (lf 9002947931467330224136)))) (node (node (node (node (lf 1335443) (lf 6789140486433576091660) (lf 1335443) (lf 1335443)) (lf 1581213) (lf 110016382146554406048989228) (lf 117658213859356)) (node (node (lf 1171471) (lf 7674674278363839266836) (lf 1171471) (lf 1171471)) (lf 57729259986953) (lf 140204444672183) (lf 9298023798844391161900)) (node (node (lf 1835200) (lf 9003056033251550101540) (lf 1835200) (lf 1835200)) (lf 1761367) (lf 3326247) (lf 9150539929242110165056)) (node (lf 96768768655502) (lf 7047258149) (lf 89620666974236) (lf 7305586267904576503816))) (node (node (node (lf 13221601413) (lf 8707908114877520871436) (lf 13221601413) (lf 13221601413)) (lf 1040447) (lf 132507192058031) (lf 1135001672419213352)) (node (node (lf 5435924489) (lf 7305649325995941199894) (lf 5435924489) (lf 5435924489)) (lf 15638077641) (lf 1693419988130267192) (lf 116559910174766)) (node (node (lf 1035927981531652258) (lf 7305793455477668479024) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 136354475983060) (lf 3162439) (lf 117661435084876)) (node (lf 7583834161) (lf 7449944167) (lf 864785697394393132) (lf 91268592222216))) (node (node (node (lf 13355786375) (lf 6789149494732342476814) (lf 13355786375) (lf 13355786375)) (lf 1663171) (lf 132507057856721) (lf 12885426216)) (node (node (lf 954862087049461892) (lf 108861718052886) (lf 954862087049461892) (lf 954862087049461892)) (lf 130306960629957) (lf 14093884496544902398014) (lf 8855337974269622157364)) (node (node (lf 31338833158153) (lf 107764488110136) (lf 31338833158153) (lf 31338833158153)) (lf 15101305037) (lf 3391835) (lf 138555109113976)) (node (lf 1499191) (lf 16577781959) (lf 1135012670153392192) (lf 7674728314962298044424))) (node (node (node (lf 13422895236) (lf 9076734911060837531662) (lf 13422895236) (lf 13422895236)) (lf 1630279) (lf 136905641320629) (lf 1080980466318344232)) (node (node (lf 153935386165256) (lf 7231952429390097743908) (lf 153935386165256) (lf 153935386165256)) (lf 132506252353737) (lf 3375389) (lf 7896107283534492270646)) (node (node (lf 130304007577765) (lf 8560226107782356140102) (lf 130304007577765) (lf 130304007577765)) (lf 106994141370981130044981282) (lf 3342711) (lf 6789041405042750504968)) (node (lf 4362543157) (lf 132506789388489) (lf 1135043453861691459) (lf 9003074032256896827400))))) (node (node (node (node (node (lf 1106053) (lf 6493893502061884063756) (lf 1106053) (lf 1106053)) (lf 8120705081) (lf 1117024664621465800) (lf 954848888546983964)) (node (node (lf 1155085) (lf 6493929535256949604372) (lf 1155085) (lf 1155085)) (lf 1035945575462789314) (lf 9298262528114529304756) (lf 1117024657037197352)) (node (node (lf 156136825397268) (lf 7305793448880598712356) (lf 156136825397268) (lf 156136825397268)) (lf 8929188018558074372242) (lf 3522845) (lf 9372062982216054931510)) (node (node (lf 15906218149) (lf 127556637229126) (lf 15906218149) (lf 15906218149)) (lf 1925351) (lf 3219847) (lf 6493920521460625080328))) (node (node (node (lf 4630585349) (lf 6789194529629104635916) (lf 4630585349) (lf 4630585349)) (lf 1417373) (lf 132507057627309) (lf 7896161312436369653788)) (node (node (lf 9597698182) (lf 8560181044298291658772) (lf 9597698182) (lf 9597698182)) (lf 12101532530700077006856) (lf 140204310323383) (lf 117659287601196)) (node (node (lf 29140078370853) (lf 8560081975002093977638) (lf 29140078370853) (lf 29140078370853)) (lf 14430134471) (lf 3359035) (lf 9372062987713613070400)) (node (lf 3288719405) (lf 6778560549) (lf 954852741669879836) (lf 6125057697579801018376))) (node (node (node (lf 2617319431) (lf 7674512145478718750734) (lf 2617319431) (lf 2617319431)) (lf 1441187619047669808) (lf 1080995317913796782) (lf 1080959575597105192)) (node (node (lf 1225023082331209736) (lf 8560081966206000955414) (lf 1225023082331209736) (lf 1225023082331209736)) (lf 13758980235) (lf 16712114361) (lf 139649654702126)) (node (node (lf 22542605918217) (lf 8560181059691454447664) (lf 22542605918217) (lf 22542605918217)) (lf 12765696389844770111562) (lf 3457353) (lf 117661971955796)) (node (lf 105564995961004) (lf 7449927751) (lf 864790095440904244) (lf 8560081958509419560968))) (node (node (node (lf 13355901063) (lf 8560081961807954444302) (lf 13355901063) (lf 13355901063)) (lf 97926090784102505085681668) (lf 1085497268139327664) (lf 1135012667535654952)) (node (node (lf 712727) (lf 129752439291926) (lf 712727) (lf 712727)) (lf 8707800064226900869260) (lf 17114710238) (lf 136351522422836)) (node (node (lf 57727649128457) (lf 8707908139066776682552) (lf 57727649128457) (lf 57727649128457)) (lf 778327) (lf 3260771) (lf 9298276037806919712880)) (node (lf 135802102669479) (lf 66528037642313) (lf 14362001475) (lf 7674737322161552801800)))) (node (node (node (node (lf 1138823) (lf 6051198665889813790732) (lf 1138823) (lf 1138823)) (lf 105565532897460) (lf 16040960235) (lf 7896017197248293535772)) (node (node (lf 112710479093893) (lf 7305649324896429572116) (lf 112710479093893) (lf 112710479093893)) (lf 1035945575395639430) (lf 69827109511223) (lf 98967589650476)) (node (node (lf 157234323701774) (lf 107763145932836) (lf 157234323701774) (lf 157234323701774)) (lf 12544200348022960848916) (lf 3473695) (lf 116561118134336)) (node (node (lf 61026049777679) (lf 134154378182736) (lf 61026049777679) (lf 61026049777679)) (lf 1925283) (lf 3473789) (lf 7674512142180183867400))) (node (node (node (lf 4630814725) (lf 7305739392490930634764) (lf 4630814725) (lf 4630814725)) (lf 4362592303) (lf 1957999) (lf 819749693805658152)) (node (node (lf 1006739465) (lf 8707908119275567382548) (lf 1006739465) (lf 1006739465)) (lf 15638012103) (lf 9372063017957968232630) (lf 8855401020266358947884)) (node (node (lf 1026919682631049378) (lf 101166210285606) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9076798001593970114710) (lf 3440961) (lf 131954818023496)) (node (lf 3288703017) (lf 15638241445) (lf 105564055535656) (lf 8707601867903835865096))) (node (node (node (lf 4764852231) (lf 7674521152677973508110) (lf 4764852231) (lf 4764852231)) (lf 12953526449) (lf 1974385) (lf 954862082686615592)) (node (node (lf 3557007381) (lf 7674674279463350894614) (lf 3557007381) (lf 3557007381)) (lf 44535388921869) (lf 1040507) (lf 7084369478396991160372)) (node (node (lf 57727649128487) (lf 9076843016143592292400) (lf 57727649128487) (lf 57727649128487)) (lf 122060556353738) (lf 3244369) (lf 139652204838996)) (node (lf 3691421747) (lf 16040927463) (lf 963869287243235380) (lf 7305739390291907379208))) (node (node (node (lf 335881) (lf 7674674275065304383502) (lf 335881) (lf 335881)) (lf 125908377247941) (lf 2007157) (lf 13690830888)) (node (node (lf 117659959222418) (lf 7305658340891777351716) (lf 117659959222418) (lf 117659959222418)) (lf 5436448841) (lf 3449251) (lf 7527136373262611120182)) (node (node (lf 1417261) (lf 8560181070686570725444) (lf 1417261) (lf 1417261)) (lf 17114587351) (lf 3244399) (lf 6789032397843495747592)) (node (lf 1107986675685179542) (lf 108807751488355205487820840) (lf 16643981347) (lf 108860778528776)))) (node (node (node (node (lf 1204363) (lf 8559964867118130970636) (lf 1204363) (lf 1204363)) (lf 1414197357364789290) (lf 1941613) (lf 109961632350236)) (node (node (lf 918828891447050372) (lf 7674638249566820237332) (lf 918828891447050372) (lf 918828891447050372)) (lf 40136939708425) (lf 113038991888536552793096246) (lf 105564659515436)) (node (node (lf 15101075613) (lf 108862657576996) (lf 15101075613) (lf 15101075613)) (lf 16443416773) (lf 3162407) (lf 138551351017536)) (node (node (lf 131403519221927) (lf 134156257230956) (lf 131403519221927) (lf 131403519221927)) (lf 7315726437) (lf 3383707) (lf 6493929528659879837704))) (node (node (node (lf 13221568645) (lf 8560181039900245147660) (lf 13221568645) (lf 13221568645)) (lf 516151) (lf 140203907735787) (lf 1008900880973791272)) (node (node (lf 5435940873) (lf 6125057705276382412822) (lf 5435940873) (lf 5435940873)) (lf 15638012101) (lf 66528440393833) (lf 8855301942174068244526)) (node (node (lf 88859811084653856798556166) (lf 7674674293757002055728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15101239497) (lf 3178821) (lf 9298113886230101524552)) (node (lf 4362477609) (lf 15369543845) (lf 138549404860456) (lf 7674593206973476683784))) (node (node (node (lf 9597689991) (lf 6493992582353198022670) (lf 9597689991) (lf 9597689991)) (lf 680003) (lf 132507192107241) (lf 918834384642424872)) (node (node (lf 810733704834072708) (lf 7674728322658879438870) (lf 810733704834072708) (lf 810733704834072708)) (lf 112713566560397) (lf 1711436586065756252) (lf 9298023803242437673012)) (node (node (lf 31339370061861) (lf 134152230699056) (lf 31339370061861) (lf 31339370061861)) (lf 8389369933) (lf 3408215) (lf 139652339056726)) (node (lf 12416622757) (lf 16577847527) (lf 12885450816) (lf 9076626821371245559816))) (node (node (node (lf 109960357789828) (lf 7674737325460087685134) (lf 109960357789828) (lf 109960357789828)) (lf 8412634141899923931268) (lf 68727329300533) (lf 16643981352)) (node (node (lf 3825393673) (lf 6789194542823244169252) (lf 3825393673) (lf 3825393673)) (lf 123709085556937) (lf 3408153) (lf 9150449851752004452406)) (node (node (lf 11068532859376786292748) (lf 114362363281476) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1843421) (lf 3277173) (lf 5460875831733246869512)) (node (lf 4362543159) (lf 132506789404873) (lf 17046986878) (lf 114358336749576)))) (node (node (node (node (lf 7158066364012550996100) (lf 7305649320498383061004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 2072769) (lf 132507057873101) (lf 131951865233436)) (node (node (lf 122891) (lf 101165002326036) (lf 122891) (lf 122891)) (lf 57729796874309) (lf 136905775440055) (lf 109962706092076)) (node (node (lf 303139) (lf 127554355527716) (lf 303139) (lf 303139)) (lf 65426780905495) (lf 3457321) (lf 9298113881832055013440)) (node (lf 130853696299174) (lf 7852630117) (lf 774708756574732316) (lf 7674521149379438624776))) (node (node (node (lf 11074183301) (lf 9076842996352382992396) (lf 11074183301) (lf 11074183301)) (lf 1581121) (lf 140203907735727) (lf 1144008871808172072)) (node (node (lf 5436219405) (lf 8560027923010472411158) (lf 5436219405) (lf 5436219405)) (lf 15638012041) (lf 136905775554793) (lf 117659421818926)) (node (node (lf 1035923583015338118) (lf 7674728336952530599984) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 136353804878024) (lf 3211591) (lf 123158993305676)) (node (lf 106114751783085) (lf 7986815079) (lf 900814494413422636) (lf 6789194527430081380360))) (node (node (node (lf 10134610055) (lf 6789194530728616263694) (lf 10134610055) (lf 10134610055)) (lf 1728707) (lf 132507057856689) (lf 954868679756480552)) (node (node (lf 954862087519248516) (lf 8560226081394077073430) (lf 954862087519248516) (lf 954862087519248516)) (lf 121509793800333) (lf 14093884496544365527102) (lf 9298059832039456702516)) (node (node (lf 57728185999397) (lf 108863999754296) (lf 57728185999397) (lf 57728185999397)) (lf 14832804045) (lf 3440987) (lf 139654620758136)) (node (lf 31339772698647) (lf 16577781927) (lf 954873083104755784) (lf 8560172030501967134728))) (node (node (node (lf 1006739467) (lf 114358739402766) (lf 1006739467) (lf 1006739467)) (lf 12027736542807803314182) (lf 9298276040563618513108) (lf 1117009263874179112)) (node (node (lf 153935386148872) (lf 7305739405685070168100) (lf 153935386148872) (lf 153935386148872)) (lf 123159329734856) (lf 3391773) (lf 117659958689846)) (node (node (lf 11879686285) (lf 8707800060372300988486) (lf 11879686285) (lf 11879686285)) (lf 1892581) (lf 3424633) (lf 7674485120582419595272)) (node (lf 66524816023605) (lf 136904835899593) (lf 774704900767809564) (lf 129751499767816))))) (node (node (node (node (node (lf 1138821) (lf 6789041407241773760524) (lf 1138821) (lf 1138821)) (lf 8120639529) (lf 1117024664621449416) (lf 94568469331996)) (node (node (lf 3020136461) (lf 7674521155976508391444) (lf 3020136461) (lf 3020136461)) (lf 963880284776317062) (lf 9298276040562678857908) (lf 1135043453861691432)) (node (node (lf 156136825397260) (lf 8560172045895129923620) (lf 156136825397260) (lf 156136825397260)) (lf 1744981) (lf 3359007) (lf 109964048269376)) (node (node (lf 130303739076749) (lf 8707908152260916215888) (lf 130303739076749) (lf 130303739076749)) (lf 1990887) (lf 3391869) (lf 6789068426640514777096))) (node (node (node (lf 2483134469) (lf 7674638245168773726220) (lf 2483134469) (lf 2483134469)) (lf 2072749) (lf 130307497500845) (lf 8855392004271011168284)) (node (node (lf 95667109314694) (lf 8560226080294565445652) (lf 95667109314694) (lf 95667109314694)) (lf 13490512069) (lf 140204310192311) (lf 131952938975276)) (node (node (lf 88255274378863047984037892) (lf 96768163708966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16577650887) (lf 3350935) (lf 116561655005256)) (node (lf 3288719401) (lf 15906709733) (lf 963856087936163868) (lf 6493992579054663139336))) (node (node (node (lf 4764803079) (lf 8559955861018387841038) (lf 4764803079) (lf 4764803079)) (lf 175926222979120) (lf 1144046262788374702) (lf 1116988373152940072)) (node (node (lf 1204243) (lf 96767089967126) (lf 1204243) (lf 1204243)) (lf 1053954476615417994) (lf 16712016057) (lf 8855392014166615818286)) (node (node (lf 57727112241189) (lf 8560226095687728234544) (lf 57727112241189) (lf 57727112241189)) (lf 1810643) (lf 3293515) (lf 131955623329876)) (node (lf 131953275027628) (lf 7986798663) (lf 900818892459933748) (lf 8707655911099364409352))) (node (node (node (lf 13356032135) (lf 96766553096206) (lf 13356032135) (lf 13356032135)) (lf 97926681079912863791333380) (lf 7986913395) (lf 13422362664)) (node (node (lf 5838921751) (lf 130851950936086) (lf 5838921751) (lf 5838921751)) (lf 8707854109071898132620) (lf 3162371) (lf 138550545711156)) (node (node (lf 57728185999369) (lf 127555697705016) (lf 57728185999369) (lf 57728185999369)) (lf 1040479) (lf 3178857) (lf 9530466318)) (node (lf 101167352037526) (lf 66528037642281) (lf 15033172035) (lf 8560181037701221892104)))) (node (node (node (node (lf 1204359) (lf 6493920523659648335884) (lf 1204359) (lf 1204359)) (lf 136352328261814) (lf 15906726091) (lf 9150404801462079504412)) (node (node (lf 112711552966797) (lf 8560027921910960783380) (lf 112711552966797) (lf 112711552966797)) (lf 1646665) (lf 66528440148023) (lf 7896017206044386557996)) (node (node (lf 157236471185422) (lf 8560181053094384680996) (lf 157236471185422) (lf 157236471185422)) (lf 12544308438262509879316) (lf 3490079) (lf 117660629778496)) (node (node (lf 91276186993368266130636814) (lf 135253889826896) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1990819) (lf 3506557) (lf 8559955857719852957704))) (node (node (node (lf 9463472261) (lf 7674674273965792755724) (lf 9463472261) (lf 9463472261)) (lf 532543) (lf 69826572574827) (lf 864785690750451752)) (node (node (lf 3288457229) (lf 127553281785876) (lf 3288457229) (lf 3288457229)) (lf 13490512009) (lf 9150697582724241866934) (lf 9150548925446248644652)) (node (node (lf 1026915284114751620) (lf 114360350015526) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15101255893) (lf 3473729) (lf 136352864600136)) (node (lf 4362477613) (lf 15906676933) (lf 109962102112296) (lf 90169080578056))) (node (node (node (lf 2617434119) (lf 8559964868217642598414) (lf 2617434119) (lf 2617434119)) (lf 565315) (lf 62129856913489) (lf 1116991671687872552)) (node (node (lf 5704491029) (lf 8707691947592964833302) (lf 5704491029) (lf 5704491029)) (lf 59928820162629) (lf 2072701) (lf 105565196386356)) (node (node (lf 31338833174537) (lf 127555160834096) (lf 31338833174537) (lf 31338833174537)) (lf 8389402717) (lf 3424597) (lf 131955757547606)) (node (lf 1482805) (lf 16577798375) (lf 1144013272338382900) (lf 7674674271766769500168))) (node (node (node (lf 598025) (lf 8560117990604973473806) (lf 598025) (lf 598025)) (lf 117111747289221) (lf 68727597867093) (lf 954875276826345512)) (node (node (lf 117659959222406) (lf 8560036937906308562980) (lf 117659959222406) (lf 117659959222406)) (lf 7583965261) (lf 3514795) (lf 105565330604086)) (node (node (lf 59926672416805) (lf 108864805060676) (lf 59926672416805) (lf 59926672416805)) (lf 1843297) (lf 3285391) (lf 7674476113383164837896)) (node (lf 135252212498582) (lf 108807456308923179341512744) (lf 16643981379) (lf 8560226073697495678984)))) (node (node (node (node (lf 1335435) (lf 82472767504396) (lf 1335435) (lf 1335435)) (lf 1581237) (lf 68727060930605) (lf 112160655638556)) (node (node (lf 918828892453707914) (lf 8560081965106489327636) (lf 918828892453707914) (lf 918828892453707914)) (lf 57729796874311) (lf 136905775538359) (lf 8265006130714777223212)) (node (node (lf 1573020) (lf 114360215797796) (lf 1573020) (lf 1573020)) (lf 14295802005) (lf 3211559) (lf 139650862661696)) (node (node (lf 131403519221903) (lf 135255768875116) (lf 131403519221903) (lf 131403519221903)) (lf 7852597349) (lf 3506559) (lf 6789077433839769534472))) (node (node (node (lf 10000375941) (lf 8560226075896518934540) (lf 10000375941) (lf 10000375941)) (lf 516143) (lf 132507192090799) (lf 1080958476085461032)) (node (node (lf 5436219407) (lf 6493992586751244533782) (lf 5436219407) (lf 5436219407)) (lf 13490495625) (lf 66528440393785) (lf 7822320302841473335342)) (node (node (lf 88859811120682653817520134) (lf 8560118009296671146032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16711950549) (lf 3195205) (lf 9298239987019668127816)) (node (lf 62126769446953) (lf 9003074085041038983332) (lf 138546787147816) (lf 8560036922513145774088))) (node (node (node (lf 10134560903) (lf 90169483231246) (lf 10134560903) (lf 10134560903)) (lf 1614019) (lf 132507192107185) (lf 1008906378532012072)) (node (node (lf 954848892909928580) (lf 8560172038198548529174) (lf 954848892909928580) (lf 954848892909928580)) (lf 130305886871693) (lf 1711436586065690716) (lf 109963242962996)) (node (node (lf 26940786647049) (lf 7674728341350577111096) (lf 26940786647049) (lf 26940786647049)) (lf 6241755165) (lf 3424599) (lf 136355548954736)) (node (lf 101716973625493) (lf 16040911047) (lf 954868685058244672) (lf 101164197019656))) (node (node (node (lf 109960357789828) (lf 108861181181966) (lf 109960357789828) (lf 109960357789828)) (lf 8412670170696942895236) (lf 68727329169461) (lf 17046683688)) (node (node (lf 3825377289) (lf 8560081973902582349860) (lf 3825377289) (lf 3825377289)) (lf 132505178579145) (lf 3424537) (lf 9371810780636921724982)) (node (node (lf 11068532859376786243596) (lf 127556503011396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1843409) (lf 3252619) (lf 5534662808028219293704)) (node (lf 3825655849) (lf 136904835915977) (lf 17046683715) (lf 8707908112678497615880)))) (node (node (node (node (lf 1089541) (lf 8560027917512914272268) (lf 1089541) (lf 1089541)) (lf 1482925) (lf 130307900154029) (lf 136349911810076)) (node (node (lf 3154239499) (lf 7305793440084505690132) (lf 3154239499) (lf 3154239499)) (lf 44535120437257) (lf 140204310421719) (lf 8855337969871575646252)) (node (node (lf 319523) (lf 129753378816036) (lf 319523) (lf 319523)) (lf 12617996332616565440534) (lf 3457325) (lf 9150548936441364922432)) (node (lf 130853696299150) (lf 7315693637) (lf 810737553593761820) (lf 8559964864919107715080))) (node (node (node (lf 13221666949) (lf 127552744914956) (lf 13221666949) (lf 13221666949)) (lf 1441187619047669808) (lf 140203773485231) (lf 864786790262095912)) (node (node (lf 5436219401) (lf 90170020102166) (lf 5436219401) (lf 5436219401)) (lf 8560226109437932765320) (lf 16712130793) (lf 131953073193006)) (node (node (lf 1035927981061849222) (lf 8560172052492199690288) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 778333) (lf 3227975) (lf 131955086458956)) (node (lf 132503030849709) (lf 7047274567) (lf 11544059948) (lf 7231916385199915925512))) (node (node (node (lf 11208351879) (lf 7231916388498450808846) (lf 11208351879) (lf 11208351879)) (lf 1613893) (lf 1085498367919587536) (lf 1008911876090232872)) (node (node (lf 1237015) (lf 114359276273686) (lf 1237015) (lf 1237015)) (lf 130305886822541) (lf 140204243271902) (lf 116560312827956)) (node (node (lf 57727112224777) (lf 8560226100085774745656) (lf 57727112224777) (lf 57727112224777)) (lf 1826911) (lf 3318163) (lf 139654889193596)) (node (lf 30239992635415) (lf 15503777959) (lf 14227767363) (lf 8707745983091911983112))) (node (node (node (lf 9597722763) (lf 8707908115977032499214) (lf 9597722763) (lf 9597722763)) (lf 98531217821732469624815622) (lf 9298276040563618513076) (lf 1135023662652096552)) (node (node (lf 1286173) (lf 8560118002699601379364) (lf 1286173) (lf 1286173)) (lf 1728595) (lf 3440925) (lf 136351656640566)) (node (node (lf 15906250925) (lf 9002947965552190685254) (lf 15906250925) (lf 15906250925)) (lf 1925349) (lf 3449251) (lf 78074452492296)) (node (lf 3825639465) (lf 1117024664621465828) (lf 864776894657396764) (lf 130851011411976))))))
set_option maxRecDepth 524288 in
private def p13821 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb24084888f0056032413384e90746027c48d813903b6077447f824d098a083a1cac2cf073e098c133830700562804447437991e60b1c29d85670a86146c29f8525116e0e5448889d907e2240c126837907320fac22681cb0302247a1bcc9090302072c0e2844d08ae06241f5890b06f21592488c0b1104122e61b781188983076c0f0820f0982244a070c0e10b050fc602583f1141222e2477c2c9059e02540c089108b07093c025811f11dd0fc61cc815107e215a42b38537144a160c02b8a0f10410e561ca845107d5289602584470a76282416388ba935f0f5c14640c7855e01e2014c24f00fa160c01480c70a6924060c08900818f000c06380ea920b26bc0394541856e241228cc5190a820b1c48a4a1f86b60b82477c07d005223ba4eac8ff1036275447d45838052160a37dc0e501c61bea4fbc31704ed27be1d58274916f0f041e5890e916b00d402d8074826b22d402588bb117a22dc0a681348af315e447f88eb029a23d2477c8ef0b0527560148583077e287a4e7c05b050d272602b89d5135f002407549a1816e02c440c48ef800614d22cac3bf04f9162616389ef1391160e1688098826b0b1c1e5818b0a86146c09a45798af223dc0a488ee8af305440b188e88aef076c076457387be0a2a2b7c3d1051515961e284328abf0154039427f84a209fa2aec4cb139d04a608e812884c7093c1314265849e099209cc11f027104d608f813489b7133426d455b89962682299c4cb135d135626584d489af132c26b44dd899a1372282c5330a0913e629984f88583157c16045418abe15022a2c5730a8914762b9851c89e715cc27944e78b12139a2a3c5950a8d148e2ca85228ab315bc2bc454d8aee1532001c58300050dee2b2837a868b15741a245478ab20d12273c55b06890b062a382c08007139c00149dd87ae0a124ecc057141d272602989f6860b048c4ec42c780a6277212bc257139104f6091813c8277048c09d425b84b60b1a098c121026104b6090812c825f0484097427384ae09ca13cc25704f10a2e12c828a84bb0974182412b824204aa13ac25704e909c612b827086570f6c195458584ae1612511c015012128861eb89c2943f27c413e4a1d80b201ca16ec3af05b9149e10f81ca83cb01640f2451b8a4e146a504c1511411286e02a8074943301cc00380a6942f00d415b89d4937f0f542068390936726cc0394319937e0fba0f2c12303c903be1ed80ee86270c641894269849e09a209bc11f026d282608f83c11411285618b833c83cb0f740f249bb80ce26ea195c25900ca0cac14549f581fe15b611e81168a4b15dc2b6438b87560c5c4fa42158b2a149410a42b187161112144c25907a20ac4144457b892a15ec28d427784ae09da509c03100e528461bf8444941f00bc0394a0d8752100a505c02f00e928260ee813685bb095c01d82dc940f0934084811693df27bc2a042dd85be09d216ac2dd05aa0d322bdc5270af504fe091813e940b0f441548a038756100a500c10901ad07960f2813e93ff103422249fd88aa0f3422249f584ae27d24fdc4fd0a1127e608f83c903c204da4fac03f13e927de08f83cb026d27d615a827693e7001400983b3062a09da4f8c5370a7912be25684af07aa27324f7c55f0a3127b613e89bf8a76159a1e3c067137d024e01b8109012509fe1e3831d04fd27ae1d484c3080527a600280ea850b096414249e7857a01e24f2c499093603b2077c327050902560178073001a0252076c0ef001e03b24f1c121007204aa243c20704061b4a240c487070212022c6c2f506b60ba20bac4cb06aa022c4e7841902ea163428fc5730a3d1c7623884730e390c4e189834c896301fc04844ad895a0e1c258409380fe024a4f0c07f0149277e008839093bb0f2c13ec25104f915d62b7857493b7048c1ec839093b30f6402c813c93af111c2b345498a761522185c30b0aff162c2a7c57f0a9d15f61e683fe89db13b42be4267849e099a29dc5830a75049e08e812693ab015c03a44d38996134a04cc24f07320a741334097812e001c04c44a786da129c27149d3846a038c08849d1845a090a4e7c41909ad27361b584e4939706f40cf432186ca039408780dd864203662ab850a80f7036400480dc80f301ec0028078939300fc13944eb802a003c05244e9800613ac27444f78afe13da4e3c21b02310d761ae82e68b0b0ed402082748a27161428949c587a2270a143c259050d270e12c8288937f09644df44d1899613424e0c40d088526fe1ef8288937b03fc08c428d84b20a324ddc25907be0a324dcc35b05ea0b8a2b5c5770ad511a6234847c936f0d6c17145378b0a14da2a9c5950aa5155e2768556936b14dc2c285688b1f163c255c40d0851101e1be84aa880b10141be84068b1f0df41bf844289df13bc2c7469f837606bc34f4511899614424d9c007014926c62658359135f11c426a49ad8a2a09024d5c52b09fb162427e49a984b609741a649a786020c3a4d2c3010641268e0dd824293430d6420b84d68a630d6408245158b0e14aa288c35909a9112628884478b061452055c447070a1122054c0a9001a02aa278c4f10a6114862ca85208b0f16242c3499f80aa02924cec1130ac714a4283c5950a0d143e2b1850e8b2716542c945038b26165429444ef89de140a4cdc2c305c109160fa822b0489) (ReplayFast.packedGroup 6 0x88408c408b811610640bb49ed8b2e143c48749d58462090a290c20700da03f228ac5150a210d7e06789ec8323081c07d4113846e141c290811303220d7c4ea49ab82ba24923bcc5050ef123de3d987a502ba1eda3bdc0bb0ef523a64d5824081bb0c041b280dc89eb13d407e458991d223dc2c487c491d327dc0a9815f11d124461a989109403015402c819a93fb1f24493814511f127de3d381470f61269e06789a682cb284c018800f01ad05860b08165029624a23f2c2930fc9226603687bb0f9205343fc48058f92226407888c68ef31644268476b8ef2201405d88628caf1de43b580b10f8515ae32b87ba883710242b5841a90e71dfc440816710e513861ff857d079e13824f6c531095f141425749df92ce276e0ad8151029e1fe20adc92d0f76056c47949d980aa28624eac42d09c9013602c804c827f067c0cd83d900b204fa4e8c23d0235078e07181e2936b0d9c4e946578f5e051c3fc4573845607d4120453f840607d432b42db8ae6166210ac3e30a7e04420dfc1bf087a0b6c4da83dd0339063e2838521031e08524bdc36712f50ede21083b686ab028411b835488bf0bdc212845e937f08bc10288ff121d077e1be8a10831f063c0ef810c91db12944764635836a06bc31a49b5833a26840cf41838072060a4d0c05f027d05d60d7817492f70284089423f8ac608fa4b8c03b04f1246e0588828888311041c8490583522742476c4a1072115ce278824086ab0d94089421381c604320bac35502ea164410984f1048503a6074836502210b861a582e089df0d6447643b784d60eda26dc55b06b213bc476449d892e12741c84341886e10ec1c842c785e20b1a04cc29101310b2e1a082ca84c70a5c131427b877e09ea26ac0471209043e1b2810e8583094c16043e386ce136a18cc02d063109fe1a884d4827b00fc1f1412b807204aa077c25901dd0146028827e8083010409e406780ce15ca48ac4e5137e138a26dc23b09b5244e1a88911819e0412485c497093a1072262c35311d90d5e1ab890a81bb037408840c382261314061490f86ca0394088490d86b2041a189c03f06262072485c089020d0b6e21e84e085a70b4c16d834c920f14dc483490993e6270a009c01313bd241e1cc8266830f00e40c3445d88ae0f640ca89fe830f0ec40c3812e889300cc22442e588ba0e9c172488d87aa1112224c17b1119049e2248126920b0a5413e490186ce044a26bc35909ad23fe2b1824091fb10344fe41d383a6172247dc40d13b523c61178240821f0394087441d883a10841c848ef88220d32241c38706fa120a476c087020d1fbe4b887ef052a25ea45ec7ad1232054c478434380c20cb2165c34305960c3224cc49906da138a45dc43d09c9140e28184da916f11c4239873491670f7409d432b865615cc0f4488f84760d9c26e488d876204ba445c0d11165215e1d8812c8abb126c271435586aa15722bbc3630aed207e11884da895f164425744d588ee135240ec3af04ed1b6628a84d68b170f6409d4589828a24922c1c5050aa115de24584da8acf11bc23886d88acb0f6c142454d819a04122a1c35108de1352257c46f0a210ac625783d5056110061e684008a83162c27684ba89eb13f427a453f81be12240f54525875a04b228dc72d07d21d5a28cc065050d1316279850c898300cc09744b1844611f2223c05d01d50b1e17782c688270dac27143f180c22882163c26713e20b1a1d1c3b507450d1601e834487d700ec13943e3854e27da1e0c3b5008209e21d1c04104ed0e5618b825684c70eec2278262869304242584345875a075e0eb8130867701944e24319874a099a174c2c308250b961e88400851301844e2412b83aa04aa13dc453052e0fba132c403079a1182131c31904f9076e13389b507dd062e2a7834483130df44e14077806601da0c1c3ad025d04ae0c1812a827b0ed4097413580b60a22070c0330255031e0198072813f0b941a482e881330efc4f6402990ae00a402c8a0f1222245a026c3dd027900a642b88f300f20af403c828f013e0b1c2a1851b0796013413d8029018e062c09c809901c604d2063c02911f1027e48b8029122a016c50789a0813315dc09c4095879a0e9c22a83fe80970e9c1ff402990ae01e415e80c7005223cc48b84b300f20a3c163853d0a7e14dc2a6804b056e241c058881f005e283c006800f072a24640c0809501220b24084888f00560994183833b06de0454179844d0395012e1478917058e150c28d83cb009a12cc025824d041e076c2c4813907ce0f8c0c481c5056e24440c0890d01320b3c48f40998a7e153429e853704c60bcc183836f0675012e14781dd058e150c28d853d0a6e013445f8a09056e275447d802f141e0e64007804b0132098c01583071402222a025c2c9059e240404a402991e6245c03c802900960abc487404b87460a3c15788bb07d623f412684c10096223450380e11039012e1e0824f0096047c064802b0b06207447780990a6a111c001809f02710fae0258519141100a64ec8029055e23b2014c3a300ae047c02582af121e00a440e43a3855e1502063c079057a031a1bcc4590af9077602b8904818f215c0638079051e245c15b891504a20134479811f116e0b1c29e8543016214dc28d8379120e207c01789d9141e22f4006800f072a24640c080950122)) (q (ReplayFast.packedGroup 6 0x16d419c83068927048c09081ff0f52224c0a08890860f002c00880730b6616bc037897a83cf0ccc00d801101d60c1c2e285cd148a141c28785290b2e079c24983e30b9d124e2e2840f0ae6170a0f3c5c50912079c20985ce83cf048c24988f10b8607c40f343078b7a0c1c19b85d68b7b24842f143078b7a002c00d830701b60e0c1c7828b090a00442e485dd0bb611dc03985ad00da1e422eec5c70be116e611885b88b8f08bc2dcc5b904fd16f606885c88b3f033c068859e85170ddc19c800b002201d42ee838906660a2c19b838304ee006c06d85bd0b8e17e406782290b3d16f61bb83390016004403a838906660a2c19b838304ee048406885f90f121e0411385bd024a16ba3c4c33906660cdc1c1800b04ee00441c4828b00ea0ddc06885f900da16ba2fcc5f90f12228c14f889e8f130a5414c88a08bf31e2c3c482910f19177619b8333067217e400883890516006c07280eb0bba0e0c0058277002201d403787990f360a441bb879c8efb08a44de45b98b2213c4407459d8b7203342ce476f933a091a3b4c5a9010e166a10ac2150ede1da43be80b9101123ee47d879d119a03dc44348fb91f61e3407a889a91f703cc07887ce8337067c47d819a91ff23fc08848e989960d4427344a381ee03d44444469875211a224fc4a3093e0e422cac1af13a904de1ac8a2e824f23a448840d386a6034c4ff40dd81ca0372011c023028a011409381368a930a5c17985490b29126e02089df013d103e24d8412881b0184143425b881e020412d4237846e1032476c23711d9242e11b890a91f708dc47d4341846e0d0224ec2370939195611b8914883b08dc20e4391846e0e4200ec2370039014e1e58053058e026432a4349806e0d2232fc1f50cbd041e1ac8106916f0df42544567916e159c36e492183f626b2081c0cf020508e64828563047123d647a820103f6198a47ac64b040a193a004c00913d117a60d78242846f17a41b78237023523ae1b584de904306f40ce4237846e271a2bcc23b121d151e2b5814502be24ca0aac5790a8e05540ac81411251151e2a3814313551f6614b82a30fb108de08a82368f6b245c3da89228f6f055c0a081590f6d17a64d485e88f5323ac47a814b0f51151e4908147126d0b2e18080cf0596151a0b7c16f1041295e47c8a55923a05344794a53835a049440c4a51837a066a527c22f134508ae0fd822a935b29142b188f08b470a6c3ed44f59222033c27a4237935a168a073c0e701f1030e11b80c293ff04142c1830e901f07ec120480d9022203c40681d102de13424dec21d022d26b64d489bc8fcb0a843f249a986e60dd44d447c589fe153c18643d587aa115c4ff465587360fba195c32b0f8909ee1cd815904f513ae15b807889af19640fa865483af26b426b405f80be029201ec03d03ad0f761ee84a8888f13ac2234a4d86521462525c38104b903e606780f91221056e0ad814f02861eba524c143124d291e15c8078944305e4020481f82f2060a281c23106c6140c4ea42db85b6207a4fdc00f1441278e29889fb022106c60d884170db31b64121457787a20a121d9c23b0aed0cae4f182a1053624ea12cc0650655035e12c81230765005600a80d6820f23a408349238f8605144914a45845e243a3b7c215016602bc05b876e8ed302fc05e8768801b0034002809092e300ec13a42df85be25c24f1c93f052a25123e2c7c50f7e0a4c3e040cb8196035a3dac14102ae1ed20a4c14913c5290e1d1809e87670f7c20e42578b0a09c412b83b303b11ece1d582768e3f1234249871e82c71db43de80bd0f9d05862d481af0b5905260b08149029a058c3d9414982c21edc0a487d094830e0c1c6842a93bf0ec426049db845e090a4b8c3af12e101de02d8076933b08bc4ce48f793be276c520814702be23da520c7a902a623aa4f1c9e3124224940b387b093c7278c3e281510f79278e0a9814f126d1a264f18689034e069431746898d1206b431f4a3f870e0df423e4a3d935a150a4f1c1af035206d431448578082215c4f1809e9473271c08d44ab81ca1e5a1d3c3a7095526ce0fc80fa802728e4009839092f711dc069879089c301544d940a3800e00140524019875a1382009c0130032028a061c0a1018508e611c897a9477284c018800f01b5078e20b81e286070c0c1a641e388e2134a0e6c1cd03e6078a4f6c23b13da15da51cc0170022028a51bc08304b528d600a800f014d197e11d865e904f08c44134a3194621f2441480bb129128c651880bd017e1dca519c87d129202cc3fa4a31907202e43fa48ab8fea22ac07888de945f07ec474854c899307f4120442d8a0e164c480888f013610b40d040f981f213fa236c46d099128ae1d88a2a945b00e41d68130945700cc0984a298a0a16444d84a2786b21532082c35301a60412115c22b048103a611a80e88ef30024007807288830d643bc890c887f20bc3e780ad10d9103621f844087b310341ec8442944b27840308055057d288600280d694330d9c11d8110920308ec4804a09851e0c62379c3e71412150a32fc2410ac626d229fc53f0de607dc32f4a1182a21eea504c46f0a81281e27b850a93ef06b432f482785b613723b5c05513c1195e1c284288833283c017800d0121085632b876b015a02d441340f989ee03e20bbc3670476141c2c982148233) (q (ReplayFast.packedGroup 6 0x1a940d789db0a56161c0e082210ea2078c37041c1835e0c1c207874f082e07020f4c593111e1d520c2c4790aea06120e0c22f0db20cfc0ad86fc8333089408b416b8ab20612089c063024a1af40cc81a9120a14a4352816b0142044a092c12500c5066611c875481b3018c092873b02ea1a92001c0d90005061606c837a82c303642744125847a0ed4112861a811707d411f406394720d541c1861b00c6086419c808a80c7186c10c806301170d6404585050b22085c12a408b842e0c32031ca3901160c2c09281c105f20864183861b06b2085c18684fb0a0a141c2c8842d041609441fc8079030a118421b816f02c2125c0f480090332018c10a834f944603aa0c2c3a7030a067c22381ea84a3119420a818504a10c361ac854d09de1a3a0e1c1e708c504960458a390616186c1c68357071a0c3409282f9038610942308465079a112c1bf8402861b0be44e680a9061a08641a7887d10ee10f443380bd017e202c3bf800d141510f622c824d00f2220443982970cd10e3619c838d043204961a781250a1213f427786a4871b0dac209855d13ca02a403c834f07190d5e19a83568617086418543578ea20d7c3a2412592021d52045c73b0c36085c1ab85010a3e086435281250ce206b4045442d8eaa26d437e438d90a61dfc03786fa8713033406786ea87070d5408b4361819e278a1aaca39022a1c3a1a7c0a10d790c8e05e880a8617186c3a784db0d4909563a885330dc1049633881250dc1094e28e816884a311b4268424f87f61192124c22f1479036612485f3043a0362124c24f06c2094c12a84cb069e139c2b0824881b3036408d424f8bce036618585d501b204542fb821d0be6093c2f2841309120d94265825504a2094c07283230aaa139c1ac85a081b3093c185825504a20d542ec83630476039406c890e86ab08ec1c1836706a90e0e1c4824f07050e261c6821d07120d642f94389899a093c12a825306ce139c284823b121e1792127c32f0bbe10b4127838d06660e2410e85fa871310b41c4855109f210f406785210b6d10f610e838c87130d4c1c4442d8b4204541c6c30b0ba90c7e1618122861710b44fa85a1071a179419785df061608a42f940d981b20c7a216c42d066617ba216c38d0bc910a6142828706fa001413a430d850a1594186418984e609c40028188861b10e4475418b83160c32069c47301a5093e1ac824f04aa033c3e28912883b160c4884389849e09541c44245840a09121dac0ff022d0e46114811686ab0d54487438f80b6283a1c6c365148a0d56285855706a90c2e127825508de0d4418585428713033c1864383822a169a1aac25504a2039418f434180da07fc07e431981421afa011c1e1004509160db8246846f259c3fc814f1265079e030856e82ef0564094400b801605da0e9c00b046d063e00588ec830b002c485416f80160d020b0c00b0939055e0058654825f002c20e412380160e4200ec00b003904860c2812e809f013c4fc40d582ae1eea008c14b0f5d002e00585b1002203540b784c70b62048c008812113fa03541c48383057a100a0a2c8bd02c224c40a287f682c3057c0a387b882b7274c2b182448287056c4968903028a1f5a085c1431265005e4b3892d028e240a009c5470ad623cc0a9891c8023063c00880130346048c11782430a5210b42fa40118026042c091843d0342004400b80a4821728e412584410ba60e341c1856d044a088421481e7021616fc2f585f107060e3c23f8121082e265448f81d31161004e0098161031f092c2e940138496174c0d1801308b60c62009c38f07060e341c480130346136411782430a52116c2e08767031d0c6611782430a52141c48085f4831f141c1aa80a10bea16fc2f1816b031e129c2e840518b1622cc26f404985a20a4418c89f100a1000e0648049000500f61da803c892f125c0f5449f840211c42a081e282070d4c0814493853a1f921d3c455074d096e16b825a85d3107c174418f8466063a0e6c235039905de1b6849f09c501ce0bb8528803708bc2f4400b8036086424985ad0246002c008806d00e6143c0a087ba8a1f04843d7449380360586112856c8037068c00d816081ab048c06a8485124e051c4a7448582820564499445b814217020b0c161036a06b42dd4441845208742b685d286e302843b7430786d622ea16cc48901b90a2e28a824084930d3c1b84101810e04020edc2f908c905c6110811682df048c09088f9149224e200dc21d0b7e086c00d81db024205c40b7882902e304840b9817111f1076e0058017012107460a687aa81ab048c0908a5680eb0a740ed401b8436085c005801b0242005c0488075051603540e887690b3616ac2da85a9121a0d6406685050b22092440641d18036002c06a8123024206b42ce806d0f0205043c14075871a0e241c1800b002225442148a4103a2116c16c82f7138601d409181210b120cac2d741d18436002c00b8091042e048c090828b04920c1c40c8823104a050c2cd85ab0b6a07442204307824604843b487b501761ef43d381430f610a2e005801100e5079e0f3824b066e006c00581e7022a0354091801102420a2c2e5859f049216ac039806d0f0e1e040a1878285170cdc0f3811504920e0c1c7828b090a006c00580d5002201cc18385a50b36167c24943078016004403980cd0926) (ReplayFast.packedGroup 6 0x4ce52781330dc505d619789d0813b0274399413393a208ac1bd872f081e1be204ec09d048a0f8c2cc84f100361a7204ec9d109120db4099823106ce08e421281750b2a14a429585070b26124432f8901143213741b486f9013a037c1e181ef05820cbc1e38727065a0bfc4744425848a1a721b6c77d0e61091610f82450dad0a2e21281da848b1df439885c713a21c9c0dbc23d12421232099c23d13a2199c0db844d06ce197c101806d090e1be41b6828b01be12240f7813306660912248c5790e51123e11286148767164c1d9848d865e05a2243c203135a1ca2242c377147107fe0ff81f70d9911fe4428887016e210223bc2290e61056e0ad847706ca05a223cc3330416103c37c81f51359059e398872d02ce1a7223bc4a701b21be223ac23d02d210f61178437948a141c29489a284e70cbc139440180c226ba1c0c7490dca11dc3ad40d58dc603543b284770ec109b621e8436822309b4088435186a210043434141870222da06ac47108e61d8a008c0d513fa05040084401899e0d4433e84770c9d0f9e1d2812885631b8c06682b081ab0354493426b91c61fe407888ae84a7109c135858c848b1cbc383872d040e09141f382530a5d0de60ef8379067210021aac2af139d0c4e1aa831288db087c108430b856a101216dc2db0616124c3ec436f8406081c0fb86f486a70d4c2c2436389ae080c0fb86ec85b70c2c16d829f05221f9a16dc7dd053225b2158c6e301a2189a145c23105b50496092836f0e41078e34e873103c61b5a0ebc9cd0562104a045c08b01d106161188363040606d409381d7104e0a2c0c28502868303341a0853088130df432b439d91ba257c07988a6861b270418642b987560ebc2324035857200d413b436186ca03941b041858812119c1ce81848437086c2a44469843614fa22dc21b0e79110e10d867885e7086c17943c184361caa06cc1f501c608bc0d480a101b10196244841280af019402b82be86a70cd41e041078462041a081c0cf06a60c041b2810288830eb41ff443d843618d221dc7bd126a02ec4124437843627dc34b435186a219fc238864c86a311bc239865083630d440d842d18afe0b42219c5070af110c60728168868313fc27b8340885f21ec426831d10e910b60d581b3037218a2075c05701d5107e43c815d10d9102e07486fe86df0dbc392848f0ded049626c812485a30d44168436f86360dba203c353134d093e210824e8583102c21982c10ae109fe346827f0d450d760da81af0bf90c4618882d2861b266c22142bb8576101211bc23714aa121411b42f7835e18da128c251061907a617b8407025e093c0f4426d891609b21aac20506a90d66230846307e604ba18fc12f133509462518250861b1e8c3eb80f30f25050e0a185250219062e0c58910849f0bdc127412586de0492136c4b30222123c3494151894a1284097815082cf08bc1ac81b082a3027c1ae826d063d053e186814f02a2059c3dc414f9262053c3fb430d92ca1f4c0a9892a848308ec24580dc80e701cc12040d38602034a168c30106190b361fc816e831f063c20942cb8146286a0fec47103fa0a2a0c5c41f09f5040e165810305a20b340c5441f8aa62692165c4fb09fe153c165419180da06421c4c3890c1a0344312436f8e3e122c37a41858922061210dc8b906de086c08d44078876101a20bc8f503fe121a082c735020a1b72208c24d0285101e1fa846282430ec409041f9840e07e20bbc39b02ed0aae15588b487fb12f42344075873201d21b6c22f11fd01461b684a700a1008e1e48022801710d4005425184a2234a1bfc0a10d810c8e42a8865028e2162173ca3306fe02fc05b877e82170b9c085832310cd0fde0dc81a70d910ed61c0840683f307e41008648874f0284361434781421b1211bc927129e051c47c410b85ce21f200bc017021605440ae88f2821b08dc08687d702a624b2085c10b1239074603685890f6e07443d240cb81960b52170c34705c10e360dd81a9036a19121c1c0a10d650dfe4a48867016a1f221bdc22f09910dc605086ba86af104451b435583ea1bfa19fc33f0da61c8c23b871a867f1c7436a846f0da10c4e33181f90ca50c3e213841f02450436086823685cf0b9c05b80af10710b9e48d894885770ad415d809e85c70b8c18982e6861b11bc187430b8fde124c2d1896a85d30fdc1fe8122815b1fd443e80ad1071095647782e881ab035447940db801e001406d425181e22272121c115147108fe10e80628417018c10e816883d305bc23041c1838a118a029c02d074a014a0b4c1170452018a0adc1a906e10496390871f0de1044608886b08227044c31981b30d05044e0dc81ad0d590446357848d0d2104360b38a1081b308fc08640638ea60364092811300c628e40e0822f0d4a06bc12185290a5614bc28385930b0e14743aa815b0ea208142a18367022210b41f1874501be12240f78671026601b40b483e9066a1ca20adc1af045e090c29485070eaa14bc28e859302b61d3c17c8367022210b41f180df091207bc19c867100f204cc033872900da080c3fa8169052e1fb20b5c0790fe9056e25981af045e090c29481e90a5613f4277861b0eaa161c2c98417085e10c41b3815b07c61784269822108ce1b8424a847502d5070635281af13b614ac27e81c109de186a0e0c3070e9e)))) (q (q (ReplayFast.packedGroup 6 0x28f429483b30c61010e02181af036a0e4431d404380860e443324043835a0e4434d403180620ddc08d40318236017419c820f0062010c0a88962806300c40d1813e8063017403089d9069e0ce41078151006221b2030c0a9068500c60a8820f0062010e030804300b9018605f87d6806302f4018805c808711a419c815080630af415b82af00860454415882d1062157c02a80c70732007c018881b102209ec2b485370a2609a4068817680870abc15b82bd016e1dac0178a0f10d221ac4378a1d00860efc229839910b6053404c828e80bb068c03c810100ba01bc0308343011a022405c87cf07d61f2c14e82910fa20a243e6408981120bb40734089814a023402e806f020204440da808909ea1802088c70b0cb20a9430840e780f2018403787f481130294046810100f2022419640a584420832046c08d014a046410640a580c20174037810100f21f3c176845a811b01e4030834300ba01bc08081a3066e083c05c87cf05b60bb439f832f011a1f2c0fe81e705221f32046c2b912e101861bb82fd00bb046c02e8199020d017603c81a305f20d0c02e83f100c20ccc0e1406180f20be41a1805d00c2068c080820f13c202e202ec1f305ee01e417c834306b604040d1805d0842108c046820f022202e41b482dd05ae061c0928387065e11f41a4816703b206fa046c337066605a40d1807903e61a2417c8343059a07d403c8343070e26840d18101041a131c0828041044202340e8865d0ca6039c2ff408d835e06d4044835d01ce18b202ec2f90346017410784c708c901760f982f700f20be41a18101034602e403f81f502220da408b808d065e076c3d982e1014a01741e783b5080507d603c8101066603b40b4806f095507ce0d1810100f20be410f820d017207c60478116820307fc03c8469020207d417c834302a207cc0f881a30d12095c1b98238859b0d64166836e84730be411c834b05860b441f983f9097e11ac09142d186960be40fe82d303b508e61ad82d10471095e261847b06dd08e60ec834905c507d60fa836682030d8c176806f03ea05440f9846903e201e419b82570472197408083770fb508e60fa81f70ddd07d60da81af03ea18b40ffc21f03e707cc0da823883e707fc32981f30c950dbe0fe8463057205ba0b1c1630f390db6034834286cf196c0dc8710869f08ac0da8382839b0fdc0e641678346059c1a780bf052a25fa1a7c7eb05221fca1a1c1a305cd0cfe0c7843509c90bde08383070d1106fe1a881b5067d06461c68190834b10b40d2868b035a19120d2c1a5034e18da083c107036a06e40d68698820f041c0d981bb0c5d041e17b866081131df40d181af035206d422186310c8619fc30281bf0d02041c042808914620be4337432d865a06ec0da867a865b1c640dc865c8657013c0f0857a862704244fd4303800a09da179c993131e113c4cc413f89c204fa178c009001a0d3a168c041143e061c4db42a580e213d20d5c2d10a8506461528191035618fa152c1910cc10a3e14783ee84d30a3c1344267851e099a13ec28f04f9022e152808a85430a84045406b80d6022a176c2ed01150b6e178808a853f0a7c045429d853a022a14dc29b01150a6614c808a852f0a5c0454295852a022a149c29301150a46148808a85470a8c04542c187d2022a15fc3e50115000614b800084c311641bc4053852e014a122c3d3088100d61d5803480e708ec039414788220042029c14700a508e60fd81f50c91017602e834284570284320406f80de022a0b1c0b70eed02e621d80b902c507f608283f108c504ce21f81330ef6201a0f1c7850f1a02dc3ba4191836a06420e6c64703561a120c8c1b9034e1ad20bac4831385056e1ef83d3020904be195808a80030bcc10d854b0002241a092c303025d0446256815b024a06d40d781110c71059e3f08973017e250205cc0bf017220ba0adc961017e1f520a8c36f062504ce05a80b10ed9045605b80bd100d01c6038808a820b0afc16d808a8203098404540e982a2104a045c08b043a03a40828615022a289c066810104321a8208ac2170dad03a608a86d7044604cc03180e501d21cbc27f84f70322199a099c3c1065e1c9c0828615026603a4257872e826703a439784ff09ee041430a8735019e148433540e9878213ec28380e900c60ccc1e040e981d215e437c840f0e6504561e0815b065e04cc2678063022a0f0427d850702ce1cbc20785790e65059e0828615145204ca0adc15b067a056c08a83c1081e1ccc09984cf00c610cc27d415b87820ccc0828615026614142c889b10e5d04ce10e8730822b1be41e084fb0a46045420984890399045627d8507136a1cca082c08b022a0f0204ec2070de5022e383808b13a208f4082872f0ada027411482050d7208bc4df8a3d026605a204ec23d020a0274397820502b504ce19786b6820b027423c89d08117274404e8307020a05b409984cf0116059c30a408b93a20274183810502da1a7c117823d02ea05a40f1808b0df1078e04e89d1081e26fc3974175845e0414099809d13a2126439785e90a56161c267830702da1cb411081e2826711dc2b641058d3a123c4e8809d044e0c1c11e822f020a05a410f81330a52141c07486f9081e1cbc23a873703fa1b6a082c227043e274424c872f060e04cc29584fd0b0e05d42b385110209) (q (ReplayFast.packedGroup 6 0x87c0e2410186fe26fc1c140998012026411182d681ef08a43ad40458efa0112046c0ff1379011604682ef008a02340b387590c3a132c07b80630206070c3a340f784ae059a022c16701e2090c1718a450a0e14a44788203008902360b380f705c60024121808d0c2d03de39f8167037608bc4ed85290a0e243c078c25700c502360e182570e72033c046404583f619b201ac3bd07da275c0274009890a002426381f303ce076c01a80f1008a26243fa82a1050e25d2022c045050e00f2022c29f053a1fe201ec7e3054625da01ac00903e612142638034801300f400481e7008a10c2078c1e706a9032646f829d11c500260f981e70192002407b8355090a0402064c1f3001212140fa8072806b01e408d400983ea002424280c903e6046a004c1db071600d400482508193079c0ed81f3050d01160f981e703b6011414380f103ea00f424281f30192040207bc1e703e615da064c21d03ce058a022c1f5090a07cc03981f5007a03240f981db03ea00f424280450486085c03d40f183ce07cc2bb81f5007a12140f9807301930e2c12840a3831a236a01ec1e703e627240f38485001207cc05180728013079c00481f303b61ecc01e401d85860b140918283003901160648044807b121401e40c9819223ec07880f70532232a064c045019223ec079879f052e1e6a022c119008a229414c88a6808b046417b82a3114500f601e8a4d142e046a01eca4d007a0114148829d130900f65268975007a2622051c25901d90106051824b008104060b0810105420a8c46a4041838601e42428041025204140df840d05cd028e0518129837e070c2bb81c3090a0104092c07900e5028e0e1848500f201040df810502d201bc28c80e502c101060e1807900de04943fc81c300f201042428213024a028c03781db02d60b6c28d82e08147070c125846505720b7410a80a3041a09d2092c0410426121410e81c303b610141d58a0304960e141e68461024a09bc10c842a824b08344f7411f8496118a020c48503b6045c020806b84420842020c317022e08940208315038601e40ed806a8237047c17a811b05321fe208fc98913020a6c3fa411b852e0bd2064c7cf0f9a0a5c3e8409780f201ae0ec8417023501164ba896f052e25da013c027027d00f61498980804f009c148829f0f81009e3df8299127500862428021004e1fa43f882970fed009e01382a30532260a013c987053625f2010c021090a04944c5402182ea009c0a183c712f20624498811f008a00840a5806b028a053c4a583a3007a28840df88ad10760a1428c840d13ba15941dc88e110fe04e44cb81e1019201f404b4021878e24c452680ef11c2265c02785170a2609c41348325037e03c416a83a3115a20ec48c813d00420e4c1be81291386073c06d4271949a2384143831701e222b20c4c06712f105d64bc842904e600144e1837d037e09c20a1c0270fbe1fdc033c3ab0aee271400281bf04ed009e03787df00ce06fc0c48067037e0e8c3d6839b06521e841938997064a079c134831b07c20b543b883c7004e1ee40a2804f0a2e144c09481cf01721fec4f98174817312d40a1406780ce1ee414381db062a1fec52680ef0f42265c0f084b501721bfa143c287050a0df4181411982321e3217bc29b052e1e3217ac98505461fb2135c1ef041d050e2338142831b236414888de80d301a445582a304d505863ce8799053a1e7a06ac0d5056222a209cc93110fe06344c8409782c2145c09c40818122025c040829485c71c24177871085c30b6c33942d7947e283203fc07f147106d60da8a3880cb019451c40e981d228e2168c33f147106de0db8a38859b26dc51c4295943e28e20c7c18f14710a2e1458a3884e709cc51c428f86a628e2130c2611471094e1298a3883af075c51c4289882628e213fc58d147109ee4e68a3884db26e451c426986d228e212bc331147108ee1b58a3884730bd451c423586ea28e2090c35b147100ce11b889900660482109c37314710836188881c841328e41ad83cd11fa266c22241ff94720d6c1e6830c80b7016c4d741fd94720cc403c41fb85de19ca0fac07903e70ce451c41e7866628e20edc3371471070e19a8a38837f0cbc51c4155889e254a0a4c155145605220b1c0e500c502ce0b180b3016a22520b1c845017e210a052c1630f29020e4e583d914a101fe041807f137101ce0528072836b0f5420980aa835b08d410941ab860e28e20a6c14d06fd038e07189b2834708ec1b0408b8612022a0ccc825126a02c442e4177943a005a0b3c2db05da1cfa061c06f018504fe09f893c80e701cc4ba414d874e0e0c51e837082870f24195413f8f860a544a14125853e1ff208dc1110fae258c14c82a312ba28144b341198f1e0a5c3c541158232045414f829d0fa104664ab87cf0542257a08ac7cb05462562088c7d712b60a7c4b1410191ba0a7c46b406581ca0d94032818a81f7102c3a840e7832a050a05cc5650a3207ba052c0a505220a643f140a58fda0a7c4b74099890627aa046c7410e761ce40d58742811301bc07d40738fea0a544c04061855e0ab447b405d857e2622021c2fb147100c60188043035a1a52021c65b0063010c018826d05ee06bc0da863d022e017431c806103f60884315406191e226b4039852b02d208242c3832f04fd0176117820511e2) (ReplayFast.packedGroup 6 0xe941c480f305620c7449b82c7129a07944924033833e001c10e8039000e279c03c804104ae017c3bc825d0242018411d828903a60d341d8825b0052057401981e503310186041858e80bf00e402f40078072001c02fc09f00af2804507400793ce00cc01c800900b2283c00381710422105c0cd8421084e041c0cc4007943a001c02f4039847201e2018c07f133d001600282a7000a00c402b8077007202141ef8009055e018404d82110a4e0742042c005006209fc02b807700720c3c06e82af00c2026c059407787a20aa4136827f05860ba40254057800a0ab400282a7000a00c401c827f01ae0abc0094031871e01dc0508031038a00140608009010a00e40208257137623dc10782110472002402882a704ae088c02b83b702de26ec51281a080af26ec23e8a3f02820a3402b81ee80630014050808500ee00e412b89bb00610306002803900ee021405082af0396095c4dd81d08167072c018c0310b1102861c78005010a00e412b89bb11ee026e12681d0810b0ab400240818242048c18f83fe80ef0014156838f0072001412b89bb02fa074201cc039054e001201cc005010a01dc040837d050200e41ef83d704720024157809b10ae002c11184088137061c13682c50472003c2368821014e085201cc27f007207540984081800a08e4040808500ee048c1d8812b04fd02060908080810b08e409083d105520eb409180818586266c0c382cc80ef001415782571376043200ec239010209fa007c17b02f209fa002c005003a003c1e380770219020601c8080801f0214126800e8133121408f4085803a001404283c700ee025c00480ef149a07b40a884850229025e00481710421007600283c700f2004a007c079000a0f1c44c400587a2003c1d684850009003e0048402800b02144e28005001e15dc19d83c701320b9414a809f001200741d4824b037e03bc189826b012d026609a83c700210216042809905560f1c009409980820e8a042c009140900364f08219001901ee4a48155129d01ae1e783ff04c209ec0a04065843e041a005c06b001601ec03282170dd10196020806b00161d3403d8065040219dc042875504ae090c1528622810b073c005804100f601ac03282430109002e020807b049601942598485014209ec144833d001603bc15c812480f70104035807b0e2e06ac359805100de0194259833d094e054437782330132184c114814d035a281c071409980f60194259806b0e2e014419e84a702a21c3403784f480f701ec028809901de0a2204cc07b00a201e403d828900f606ac08b8065040a122404c83e10972160411284f10d12091a04cc48500a2046a03dc11700ca01ac10282290ebe26fc08181bf041501ae032806b013627b4031406b80d626f403581170496095c0378485037e01ec03284b3042e120405980d1013102ce36f835f0dcd02664c6880112aa0b2c05b888280f701ac03284b3013206fc30c809b0c4211bc08b821700f61204445860a813701ac4de409980d601944f6861a80d7090c04c8065040a12cc4f6820b04ae01bc03c806b0fad026603282290e2a27b410581bf04ae1c34037846f00f2196c40082c101321fe2042c6230e9a034c37440658012021438980650486187a032c0650136142406684fd0dca088c3ad84ef043e1aa204dc0850e26019428484fd0a6208743ad406580ca06fc3a88579021e1d740d5837e80cb1d2448884fb0a0e030404d875d00ca129c3a8409b810a1c4c3a480c30d52021c07f824b122213ec283821700f61b9406784851202026c05981e30cea10640708a528187021438982170dca089c3ad83410ce9030637f80fb136a06b4134875d11760dfa042c0f70eba06ac360822d010a1d2406080d90dfd0306253828905b21d42042c0f70eba06ac3608051090a06fc3a88a4506ca1434279837f00de06a406180d901820bb437f808501d21d0207bc23d022e03dc08c86e50b7206dc3a441198232088430f41198cea08c409b85ed040606140938751021706fc3a4410384921d32068c47308e21d2a052c2df03860b72021c2570012105c3bc80eb02d2138402180e50271014600480a101a2084406880a5035608ec021827b08ae10e422a8103029201444dd8305027604141d782d0820706ac13d80a9014a115c06880090142105c0e18103044e1a24115885c8207105c240835112d1034611081170143085c0d580a905121224052824b048608ec0e180430206095c11a820b01420c8417f834d04b6042a050c371019e03440508608820706ac05481c3048601ec021824b0166078c12b820b01ca077423f40dd84ae26ea052c23b01ba0fec16881c30356002412b820b01da02940a8821d0512085c1fe80a903f203941bf838110a1029611d80dd07f60b4412b80ed03560024021844d0206029410788cf119a0ad415e88c90f2e02fc1cf8025059e230c1338459038a14e4468816d08350296081823b01ba0fec168825701da06ac021824b01520af4052806d06da08ac424410384ae039410540dd84ae082c07281190086037408181ab015204cc12b81dd0273204c46680b110950376021846504ae082c12581c303560024144848901ba0e0c19083010e190376102822f01ba1d22094c0ad016202d43b94119808611940d5824b02fa0712081c04308ca092c0d580090422))) (q (ReplayFast.packedGroup 6 0x1f8c1f0811b0012003c19e83a306360c9c40183c71386004c3dd89f301722002008c00105420a8c4ba80ef131e0044484898c80230a8c1508975001e0e8c48b815f00120cf418d83c7017224ba007c1bf0509000e00383e1023600041be800305420a8c4ba813d00d1000e1f0811b07b60f7c1eb83870fea1ffc3dd8803053a113c3f1800f10020e5c25a803500061614009400f86fa0e1c00483150962120a003c009000e00343fc4007800e2624007838b1155003e03980ef131e15dc0df83c7125e27144ba8025000201c407a88ab009e044406d8517068a073c28983e7122d001e0048007001b002c2024007853e00f4003839500d1001e14f803d001200040038a1500d1001e08d8269037e0c9c19282d50746264c169883f123a0f1c0108933074205cc01140018002121446f400180022364003800d001e236c14c8a470f45003e00680070002019c46c400d800e000446c88e305460a5c3d188b511b5001e000800711b10006006800104be0bac14f80a3026a1e8a006c00d0f46000415688db001200444738047001e0b24000825f05d6002c0ff8209002a22fc50485350a7609f405a83cb017e214c4608193118d005600c80008023003c1648001078a135405f80bb0a7a231c40b8537103e282445f400d857a000600782eb0192238c12f8001102e027c16680bb017a02c416287a3118e214c22482af00aa029c45f88db0326014c460400185d6032412b88e3073200042288453089e239446388e703020034444802b08ba230416388db0802016c42980b50f45003608481c3006e0054048400185d60324471825f001e0b2412b80010f46041401280b510a6100447383bb00ea26ec0064001801e0b2447182eb01920abc00088da801f002c022400d82a62302003c2b70f460a9c46d80470566237c15a88e3000e0b2405d8817014a2394228821a800f0adc3d18007042608d415388db008e0ad447182b311be070c12b828f117e057c1cd80b504c6214c4738357069a1e8c05d80bf102e201401d819704f228d452540078566237c00380bb016a205c0498852800f00fc10982b311be070c05d88170212032a002c41d080d000e0038003000a046a003c00b00da002400380170422007400180650f91001e0048405001e08e418580070006090c0a3815b009600b400682e6801f002420282570006003c1e7806b042e12a40de827b049a039a007c24d001e07ac004821d0022012c10c8408802300242028257048600b410c82f0801f0024202825700060874144806d048603b4020800900c612ac0fb82070e021c1430781a30e05001e00483ad000e0c2c20283ff0022207c007801d005a08742044011800e00441d68009000e10142be8245061600a40c3802f0472002400180270062007c0c84031904202a410a402f875a00240038245005204b40138217020d001e0208003000a121400383a300e500a602084150052207c0168485000e290a016c009057500a620a8011075a00242428265000f121415a8006802300241858405048a09fc00882171459009e036804100061f1c0c3802707460ad444c4027800a000c0168029090a001c013402d820a08e409740298012101411c8a308023000c00e801704220754008401f8472007400180170422087c0028105003e027c0c18010803f000c00e8239000a041404a819c803b005c2938210802f01b400b8203040e1c4a00bc7d7000707f400b820b00061de403c801d0072010415b821304ba007c182802904960a2c12784c1046d00a601c801f060a276402880090242045c477844b06fa00a414584c10d1204041914029838a115c047827e803f026422f81c0803b00e45238006802f279c0fe8079000600e400282c90012010415b877913b209741098017003e00a418c81a5003900a609081b900f6077c05588ef031e075a00fc017000607f403c89e7056e084c00480390052007c09081df0156075c0ab899b031d00a600181fd13ce00240208079056e084c00b822700c61de412e89d900720014090831904aa0b24014888d051202aa014c27b0052007600e8864805307340d386c704821b2a00fc1b900f5005e00181fd00f2279c15b82130ef203ac4ec8041001200e400281c9038e0934121800f044e05940148063005a027c12981b502ae11f40ec8017009a00cc01782f3003e010c217402f8632010c06a402d838e003c0178176803f0dfc2458346803b217c431800110c1001e00483f507f60202001c07904ae1384003877901d600b403c80390592002415e82b70062007402c8a1d032a031c5078a13003e09ec014811d07ba012420f839d02ba226c41788cd12ae01f4001853514110126002823f006602c4021c04302ba211c079884e808721c4434884b009221aa019c03302ba204c416831d106500ce41e8815063a20d200ec031000e06f401c8079057a00b400e849b002d00c60038033001600c2019c00700f20adc0168039013e045c01981cb0442010a019c17f000d00c60f881ca805b001c1268096803b090c20c400789d601e40188079000e07a401c89e704ae00b410c803302b200a44ef8243003900ce3bc80eb0066044c072884e806702dc0578057106d00b603c80050072279c12b8779000e03ac0f4804100be00cc49f8945128e231410b8a2b147600a41218897005a) (q (ReplayFast.packedGroup 4 0x2c002800d0d2a05c4367849f03860afa007c01100160014386809d0cb50036112800c8017004411e8205087a23c4003c1690a5a13dc12b801d00310016002800700261c5421e800a800f001c0008229044e181a003c005001e00440108257000208a43098015035e06fc003861880430004105801f0452184a00fc9bf0021003e00880050e2a26fc005c16904ae004400981bb000e06fc3a540058002090c10e86208003001400f80ff038606fc00082f11392003a002c011003e02340058023098a008400280f0804700441af86aa8017002c35184db0e95008600885010a0a13cc2c880210a86002c2ad86a28043004c355806f05b6021c0d980c4803f03fc006c219022d002600480110386121400682db00b9007606f80888023007411e81170452007411e801f02d20024008822f0eb6089435481b10215007e00e822f086e004200ec01d00230024008401d801200741218712803b045c004821d04321d6c30f84db0d51006612b80008017002c3a3401780161a9a00ac00b0c39004e00587588023002c3ab400f888e12140078129015a02ec3bf400f8252202a003c205048e14bc296854509ee13b403782db057e03f404584ba800b0d94072800501f212dc0c5400380161c42000c079090a000400383e10236000c00887f5053a) (ReplayFast.packedGroup 1 0x4001800504860052002c0110006001400082430012186404e860280070044006800b002e000c00d801f040a001a005c011001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13821 : (runProg 6 (evenMask 217) (s13821,get4 s13821 0) p13821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h64 h72 h76 h79 h80 h84 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s13821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6882 u64 64) u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u12 Z1429 12),(R Z2677 u84 84),(R Z5079 u84 84)⟩,⟨⟨(R u65 Z227 65),(R (R Z7162 u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1801,Z2995,(R Z5402 u84 84)⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u30 30),Z7517,(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,(R u45 Z2084 45),Z3455,Z5690⟩,⟨⟨Z1137,(R (R Z7775 u64 64) u128 128),Z1137,Z1137⟩,(R u113 Z2508 113),Z3864,Z6750⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6958 u64 64) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u94 (R u93 Z1532 93) 94),Z2772,(R (R Z5170 u39 39) u103 103)⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z7249,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,Z1834,Z3038,Z5471⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7567,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2212 u44 44),Z3536,Z5742⟩,⟨(R (R Z1200 u85 85) u95 95),(R u49 Z2529 49),(R (R Z4159 u39 39) u103 103),Z6774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2831,(R (R (R Z5332 u39 39) u84 84) u103 103)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z7331 u64 64) u128 128),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,(R Z1894 u39 39),(R u108 Z3088 108),(R (R Z5563 u39 39) u103 103)⟩,⟨⟨Z990,Z7649,Z990,Z990⟩,(R u45 Z2299 45),Z3649,(R (R Z5793 u39 39) u103 103)⟩,⟨Z1236,(R u49 Z2579 49),(R (R Z4390 u39 39) u103 103),Z6820⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7109,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1723,(R Z2890 u128 128),(R Z5369 u84 84)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z7383,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z1971,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R Z5626 u39 39) u103 103)⟩,⟨⟨Z1006,Z7710,Z1006,Z1006⟩,(R u45 (R u15 Z2386 15) 45),Z3759,Z5847⟩,⟨Z1380,Z2628,(R (R Z4625 u39 39) u103 103),Z6845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6893,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1443,(R u49 Z2682 49),Z5102⟩,⟨⟨(R u8 Z262 8),(R (R Z7187 u64 64) u128 128),(R u8 Z262 8),(R u8 Z262 8)⟩,(R Z1814 u103 103),Z2999,Z5420⟩,⟨⟨(R u80 Z708 80),Z7526,(R u80 Z708 80),(R u80 Z708 80)⟩,Z2156,Z3462,(R (R Z5717 u39 39) u103 103)⟩,⟨⟨Z1148,(R (R Z7807 u64 64) u128 128),Z1148,Z1148⟩,(R u113 Z2514 113),Z3875,Z6754⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6981 u64 64) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u94 (R u93 Z1536 93) 94),Z2782,(R Z5313 u84 84)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z7269,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,Z1847,Z3046,(R (R Z5485 u39 39) u103 103)⟩,⟨⟨Z907,Z7582,Z907,Z907⟩,(R u108 Z2224 108),Z3614,(R (R Z5762 u39 39) u103 103)⟩,⟨(R u8 Z1209 8),(R u113 Z2550 113),(R Z4254 u84 84),Z6795⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7056,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u94 (R u80 Z1644 80) 94),(R Z2838 u103 103),(R Z5340 u84 84)⟩,⟨⟨(R u1 Z408 1),Z7343,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1924,(R Z3100 u128 128),Z5581⟩,⟨⟨Z994,(R (R Z7666 u64 64) u128 128),Z994,Z994⟩,(R u109 Z2315 109),Z3689,(R (R Z5820 u39 39) u103 103)⟩,⟨(R (R Z1252 u72 72) u84 84),(R u49 Z2590 49),(R (R Z4438 u39 39) u103 103),(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨Z141,Z7118,Z141,Z141⟩,Z1736,(R u113 Z2921 113),(R Z5376 u84 84)⟩,⟨⟨(R u15 Z531 15),Z7489,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1976,Z3319,(R (R Z5631 u39 39) u103 103)⟩,⟨⟨Z1014,(R (R Z7731 u64 64) u128 128),Z1014,Z1014⟩,(R u109 Z2409 109),Z3794,Z6713⟩,⟨(R (R Z1408 u89 89) u95 95),Z2648,(R (R Z4632 u39 39) u103 103),Z6851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6906,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1465 u76 76) u84 84),(R u113 Z2719 113),Z5139⟩,⟨⟨(R Z294 u72 72),Z7216,(R Z294 u72 72),(R Z294 u72 72)⟩,Z1819,Z3016,Z5448⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z7534,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,(R u108 Z2164 108),Z3488,(R (R Z5728 u39 39) u103 103)⟩,⟨⟨Z1172,Z7833,Z1172,Z1172⟩,(R u113 Z2521 113),Z3879,Z6761⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6986,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u29 Z1557 29),Z2792,(R Z5320 u84 84)⟩,⟨⟨(R u8 Z357 8),(R (R Z7286 u64 64) u128 128),(R u8 Z357 8),(R u8 Z357 8)⟩,Z1854,Z3050,Z5498⟩,⟨⟨(R Z933 u84 84),Z7618,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u108 Z2273 108),Z3619,(R (R Z5766 u39 39) u103 103)⟩,⟨Z1216,(R u113 Z2555 113),(R (R (R Z4282 u39 39) u84 84) u103 103),Z6806⟩⟩,⟨⟨⟨(R u1 Z103 1),Z7065,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u49 (R u1 Z1675 1) 49),Z2852,(R Z5350 u84 84)⟩,⟨⟨(R u12 Z475 12),Z7349,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1937,(R Z3179 u64 64),Z5601⟩,⟨⟨Z998,(R (R Z7681 u64 64) u128 128),Z998,Z998⟩,(R u45 Z2335 45),Z3715,(R (R Z5825 u39 39) u103 103)⟩,⟨Z1322,(R u113 Z2604 113),(R (R Z4482 u39 39) u103 103),Z6833⟩⟩,⟨⟨⟨(R u12 Z161 12),Z7126,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1759,Z2959,(R (R (R Z5391 u39 39) u84 84) u103 103)⟩,⟨⟨(R u12 Z567 12),Z7496,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u8 Z2049 8),Z3339,Z5657⟩,⟨⟨Z1111,Z7742,Z1111,Z1111⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3824,Z6726⟩,⟨Z1413,Z2652,(R (R Z4642 u39 39) u103 103),Z6858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6947,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u94 (R u93 Z1528 93) 94),Z2754,(R (R Z5165 u39 39) u103 103)⟩,⟨⟨(R Z299 u72 72),(R (R Z7237 u64 64) u128 128),(R Z299 u72 72),(R Z299 u72 72)⟩,Z1825,Z3031,Z5460⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z7552,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,Z2180,Z3505,Z5734⟩,⟨⟨Z1193,(R (R Z7851 u64 64) u128 128),Z1193,Z1193⟩,(R u49 Z2525 49),Z3886,Z6769⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7015 u64 64) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 Z1568 29),Z2818,(R Z5324 u84 84)⟩,⟨⟨(R u8 Z365 8),Z7310,(R u8 Z365 8),(R u8 Z365 8)⟩,Z1860,(R (R Z3077 u44 44) u64 64),Z5549⟩,⟨⟨Z962,(R (R Z7642 u64 64) u128 128),Z962,Z962⟩,(R u108 Z2285 108),Z3635,(R (R Z5789 u39 39) u103 103)⟩,⟨(R u8 Z1220 8),Z2575,Z4318,Z6813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7095,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u113 (R u65 Z1701 65) 113),Z2873,(R Z5364 u84 84)⟩,⟨⟨(R Z508 u76 76),(R (R Z7361 u64 64) u128 128),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1962,Z3211,Z5610⟩,⟨⟨Z1002,Z7691,Z1002,Z1002⟩,(R u45 Z2339 45),Z3733,(R (R Z5833 u39 39) u103 103)⟩,⟨(R Z1357 u89 89),(R u113 Z2614 113),Z4531,Z6839⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z7146,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,Z1763,Z2970,(R Z5398 u84 84)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z7511 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z2070,Z3439,(R (R Z5664 u39 39) u103 103)⟩,⟨⟨Z1133,(R (R Z7762 u64 64) u128 128),Z1133,Z1133⟩,(R u49 Z2491 49),Z3855,Z6736⟩,⟨(R u12 Z1423 12),Z2665,Z4650,(R (R Z6873 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6883 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u12 Z1430 12),(R Z2678 u84 84),(R (R (R Z5080 u39 39) u84 84) u103 103)⟩,⟨⟨(R u65 Z233 65),(R (R Z7171 u64 64) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1811,Z2996,(R Z5404 u84 84)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z7521 u64 64) u128 128),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R u109 Z2121 109),Z3456,Z5705⟩,⟨⟨(R u94 Z1138 94),Z7782,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u113 Z2510 113),Z3866,Z6751⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6959,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u94 (R u93 Z1533 93) 94),Z2774,(R (R Z5171 u39 39) u103 103)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z7257,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1837,Z3042,(R (R Z5481 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7570,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2215,Z3572,Z5750⟩,⟨Z1201,(R u49 Z2530 49),(R (R Z4160 u39 39) u103 103),(R (R Z6778 u64 64) u128 128)⟩⟩,⟨⟨⟨Z88,Z7041,Z88,Z88⟩,(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z2834 u103 103),(R Z5333 u84 84)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z7332,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,(R u109 Z1905 109),(R u108 Z3092 108),(R (R Z5564 u39 39) u103 103)⟩,⟨⟨Z991,Z7652,Z991,Z991⟩,(R u45 Z2306 45),Z3651,(R (R Z5794 u39 39) u103 103)⟩,⟨Z1242,(R u49 Z2586 49),Z4422,Z6821⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7110,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1733,(R Z2891 u128 128),(R Z5370 u84 84)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z7387 u64 64) u128 128),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z1972,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z5628 u39 39) u103 103)⟩,⟨⟨Z1007,(R (R Z7711 u64 64) u128 128),Z1007,Z1007⟩,(R u45 Z2394 45),Z3763,Z5848⟩,⟨Z1383,Z2643,(R (R Z4626 u39 39) u103 103),(R (R Z6847 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6900 u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1446,(R u49 Z2693 49),(R (R Z5119 u39 39) u103 103)⟩,⟨⟨(R u8 Z263 8),Z7204,(R u8 Z263 8),(R u8 Z263 8)⟩,Z1815,Z3005,Z5427⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z7527,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,(R Z2157 u44 44),Z3463,Z5718⟩,⟨⟨Z1154,(R (R Z7811 u64 64) u128 128),Z1154,Z1154⟩,(R u113 Z2515 113),Z3876,Z6755⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6982,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u29 Z1554 29),Z2785,(R Z5314 u84 84)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z7271 u64 64) u128 128),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,Z1848,Z3047,(R (R Z5486 u39 39) u103 103)⟩,⟨⟨(R Z930 u84 84),Z7583,(R Z930 u84 84),(R Z930 u84 84)⟩,Z2235,Z3615,(R (R Z5763 u39 39) u103 103)⟩,⟨(R u8 Z1211 8),(R u113 Z2551 113),(R Z4262 u84 84),Z6800⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7057,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u94 (R u80 Z1646 80) 94),(R Z2839 u103 103),(R Z5341 u84 84)⟩,⟨⟨(R u65 Z441 65),Z7344,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1925,(R u45 (R u29 Z3115 29) 45),Z5583⟩,⟨⟨Z995,Z7673,Z995,Z995⟩,(R u109 Z2322 109),Z3690,(R (R Z5821 u39 39) u103 103)⟩,⟨(R (R Z1253 u72 72) u84 84),(R u49 Z2591 49),Z4442,Z6829⟩⟩,⟨⟨⟨Z157,Z7119,Z157,Z157⟩,Z1750,(R (R Z2942 u89 89) u125 125),(R Z5380 u84 84)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z7490,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z2030,Z3320,Z5632⟩,⟨⟨(R u29 Z1044 29),Z7733,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2411 109),Z3813,Z6719⟩,⟨(R (R Z1409 u89 89) u95 95),Z2649,(R (R Z4634 u39 39) u103 103),Z6853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6921,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1474 29),(R (R Z2731 u85 85) u125 125),(R (R Z5140 u39 39) u103 103)⟩,⟨⟨(R Z295 u72 72),Z7227,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1821,Z3018,Z5453⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z7537,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,Z2171,Z3489,(R (R Z5729 u39 39) u103 103)⟩,⟨⟨Z1180,(R (R Z7842 u64 64) u128 128),Z1180,Z1180⟩,Z2522,Z3880,(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6990,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1564 29),(R Z2810 u39 39),(R Z5321 u84 84)⟩,⟨⟨(R u8 Z359 8),(R (R Z7291 u64 64) u128 128),(R u8 Z359 8),(R u8 Z359 8)⟩,(R u108 Z1855 108),Z3052,(R (R Z5534 u39 39) u103 103)⟩,⟨⟨Z936,(R (R Z7622 u64 64) u128 128),Z936,Z936⟩,(R u108 Z2274 108),Z3620,(R (R Z5767 u39 39) u103 103)⟩,⟨(R u8 Z1217 8),(R u113 Z2556 113),(R Z4286 u84 84),Z6807⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7067 u64 64) u128 128),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u49 (R u1 Z1678 1) 49),Z2859,(R Z5352 u84 84)⟩,⟨⟨Z478,(R (R Z7352 u64 64) u128 128),Z478,Z478⟩,Z1956,(R (R Z3180 u30 30) u64 64),Z5605⟩,⟨⟨Z999,(R (R Z7684 u64 64) u128 128),Z999,Z999⟩,(R u45 Z2336 45),Z3716,(R (R Z5826 u39 39) u103 103)⟩,⟨Z1327,(R u113 Z2605 113),(R (R Z4522 u39 39) u103 103),Z6834⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z7127 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,Z1760,Z2962,(R (R (R Z5393 u39 39) u84 84) u103 103)⟩,⟨⟨(R u12 Z568 12),(R (R Z7500 u64 64) u128 128),(R u12 Z568 12),(R u12 Z568 12)⟩,(R Z2051 u39 39),Z3395,Z5658⟩,⟨⟨Z1114,Z7745,Z1114,Z1114⟩,(R u108 (R u80 Z2468 80) 108),Z3830,(R (R Z6730 u64 64) u128 128)⟩,⟨(R u12 Z1416 12),Z2659,(R (R Z4643 u39 39) u103 103),Z6860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6948,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 (R u93 Z1529 93) 94),Z2757,(R (R Z5166 u39 39) u103 103)⟩,⟨⟨Z300,Z7240,Z300,Z300⟩,Z1828,Z3032,Z5462⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z7554,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,Z2189,Z3506,Z5735⟩,⟨(R (R Z1195 u85 85) u95 95),(R u49 Z2526 49),(R Z4126 u84 84),Z6770⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7022,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 (R u15 Z1569 15) 29),Z2820,(R Z5325 u84 84)⟩,⟨⟨(R u8 Z366 8),Z7311,(R u8 Z366 8),(R u8 Z366 8)⟩,(R u108 Z1861 108),(R (R Z3078 u44 44) u64 64),(R (R Z5559 u39 39) u103 103)⟩,⟨⟨(R Z984 u84 84),Z7643,(R Z984 u84 84),(R Z984 u84 84)⟩,(R u108 (R Z2291 u76 76) 108),Z3642,(R (R Z5790 u39 39) u103 103)⟩,⟨(R u8 Z1221 8),(R u49 Z2576 49),Z4326,(R (R Z6817 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7096,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u113 (R u65 Z1704 65) 113),Z2878,(R (R (R Z5365 u39 39) u84 84) u103 103)⟩,⟨⟨(R Z509 u76 76),(R (R Z7369 u64 64) u128 128),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1967,(R Z3234 u64 64),Z5613⟩,⟨⟨Z1003,(R (R Z7696 u64 64) u128 128),Z1003,Z1003⟩,(R u109 Z2357 109),Z3735,(R (R Z5835 u39 39) u103 103)⟩,⟨Z1360,(R u113 Z2615 113),Z4546,Z6840⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z7150,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,Z1765,Z2976,(R Z5399 u84 84)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z7512,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z2073,Z3451,Z5666⟩,⟨⟨Z1134,Z7770,Z1134,Z1134⟩,(R u49 Z2505 49),Z3857,Z6737⟩,⟨(R u12 Z1425 12),Z2666,Z4723,Z6875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6889,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u12 Z1432 12),(R Z2679 u84 84),(R Z5081 u84 84)⟩,⟨⟨Z247,Z7176,Z247,Z247⟩,(R Z1812 u103 103),Z2997,(R Z5412 u84 84)⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u30 30),Z7522,(R (R (R Z694 u13 13) u16 16) u30 30),(R (R (R Z694 u13 13) u16 16) u30 30)⟩,Z2133,Z3458,Z5706⟩,⟨⟨(R u94 Z1139 94),(R (R Z7786 u64 64) u128 128),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u113 Z2511 113),Z3868,Z6752⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6971,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u94 (R u93 Z1534 93) 94),Z2776,Z5172⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z7259,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,(R Z1844 u44 44),Z3043,(R (R Z5482 u39 39) u103 103)⟩,⟨⟨Z894,Z7572,Z894,Z894⟩,(R u108 Z2217 108),Z3589,Z5751⟩,⟨(R u8 Z1204 8),(R u49 Z2532 49),Z4162,Z6793⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7045,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1631 u16 16) u64 64),(R Z2836 u103 103),(R Z5336 u84 84)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z7337,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,(R u109 Z1906 109),(R u108 Z3094 108),(R (R Z5565 u39 39) u103 103)⟩,⟨⟨Z992,Z7654,Z992,Z992⟩,(R u45 (R Z2312 u13 13) 45),Z3656,(R (R Z5817 u39 39) u103 103)⟩,⟨(R (R Z1248 u72 72) u84 84),(R u49 Z2587 49),Z4426,Z6823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7112,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1734,(R Z2892 u128 128),(R Z5371 u84 84)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z7391 u64 64) u128 128),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,Z1973,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z5629 u39 39) u103 103)⟩,⟨⟨Z1008,Z7718,Z1008,Z1008⟩,(R u45 (R u15 Z2395 15) 45),Z3771,Z5869⟩,⟨Z1395,Z2645,(R (R Z4627 u39 39) u103 103),Z6848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6903,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1460 u76 76) u84 84),(R u113 Z2708 113),Z5121⟩,⟨⟨Z291,Z7206,Z291,Z291⟩,(R Z1817 u103 103),Z3006,(R (R Z5435 u39 39) u103 103)⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z7530 u64 64) u128 128),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,(R Z2158 u44 44),Z3464,(R (R Z5725 u39 39) u103 103)⟩,⟨⟨Z1167,(R (R Z7816 u64 64) u128 128),Z1167,Z1167⟩,(R u113 Z2517 113),Z3877,Z6756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 Z1555 29),Z2787,(R Z5315 u84 84)⟩,⟨⟨(R u8 Z354 8),Z7278,(R u8 Z354 8),(R u8 Z354 8)⟩,(R u108 Z1852 108),Z3048,Z5495⟩,⟨⟨(R Z931 u84 84),(R (R Z7587 u64 64) u128 128),(R Z931 u84 84),(R Z931 u84 84)⟩,Z2241,Z3616,(R (R Z5764 u39 39) u103 103)⟩,⟨(R u8 Z1213 8),(R u113 Z2552 113),(R Z4270 u84 84),Z6801⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7060,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u80 Z1649 80),Z2840,(R Z5345 u84 84)⟩,⟨⟨(R u12 Z471 12),Z7345,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1928,(R u45 (R u29 Z3121 29) 45),Z5587⟩,⟨⟨Z996,Z7676,Z996,Z996⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3691,(R (R Z5822 u39 39) u103 103)⟩,⟨(R u29 Z1255 29),(R u113 Z2602 113),Z4446,Z6830⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z7120,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,Z1755,Z2946,(R (R (R Z5382 u39 39) u84 84) u103 103)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z7492,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R u8 Z2043 8),Z3333,Z5654⟩,⟨⟨Z1095,Z7735,Z1095,Z1095⟩,(R u109 Z2420 109),Z3821,Z6720⟩,⟨(R Z1410 u89 89),Z2650,(R (R Z4637 u39 39) u103 103),(R (R Z6855 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6926,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u29 (R Z1483 u13 13) 29) u30 30),Z2734,(R (R Z5149 u39 39) u103 103)⟩,⟨⟨(R Z296 u72 72),Z7230,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1822,Z3023,(R (R Z5456 u39 39) u103 103)⟩,⟨⟨(R u80 Z819 80),(R (R Z7538 u64 64) u128 128),(R u80 Z819 80),(R u80 Z819 80)⟩,(R u108 Z2176 108),Z3498,(R (R Z5730 u39 39) u103 103)⟩,⟨⟨Z1181,(R (R Z7847 u64 64) u128 128),Z1181,Z1181⟩,(R u49 Z2523 49),Z3881,Z6767⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7003,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u29 (R u15 Z1565 15) 29),Z2815,(R Z5322 u84 84)⟩,⟨⟨(R u8 Z360 8),Z7307,(R u8 Z360 8),(R u8 Z360 8)⟩,(R u108 Z1858 108),Z3054,Z5538⟩,⟨⟨Z959,Z7635,Z959,Z959⟩,(R u108 Z2279 108),Z3632,Z5772⟩,⟨(R u8 Z1218 8),(R u113 Z2558 113),(R Z4306 u84 84),Z6810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7083,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u49 (R u1 Z1679 1) 49),Z2867,(R Z5354 u84 84)⟩,⟨⟨(R Z506 u76 76),Z7354,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1957,(R (R Z3181 u30 30) u64 64),Z5606⟩,⟨⟨Z1000,(R (R Z7686 u64 64) u128 128),Z1000,Z1000⟩,(R u45 Z2337 45),Z3718,(R (R Z5827 u39 39) u103 103)⟩,⟨(R u94 Z1344 94),(R u113 Z2612 113),(R (R Z4523 u39 39) u103 103),Z6837⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z7137,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1761,Z2964,(R (R (R Z5394 u39 39) u84 84) u103 103)⟩,⟨⟨(R u12 Z573 12),Z7501,(R u12 Z573 12),(R u12 Z573 12)⟩,Z2067,Z3433,Z5660⟩,⟨⟨(R Z1119 u30 30),(R (R Z7747 u64 64) u128 128),(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R u108 (R u80 Z2474 80) 108),Z3847,Z6731⟩,⟨(R u12 Z1419 12),Z2660,(R (R Z4646 u39 39) u103 103),(R (R Z6862 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6950,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u94 (R u93 Z1530 93) 94),Z2763,(R (R Z5168 u39 39) u103 103)⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R (R Z7247 u64 64) u128 128),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,Z1830,Z3034,(R (R Z5465 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7556 u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2209,Z3512,Z5736⟩,⟨(R (R Z1196 u85 85) u95 95),(R u49 Z2527 49),Z4130,Z6771⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7025,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1606,Z2822,(R Z5326 u84 84)⟩,⟨⟨(R u8 Z369 8),Z7314,(R u8 Z369 8),(R u8 Z369 8)⟩,(R u108 Z1864 108),Z3080,(R (R Z5560 u39 39) u103 103)⟩,⟨⟨(R Z985 u84 84),Z7644,(R Z985 u84 84),(R Z985 u84 84)⟩,(R u108 (R Z2292 u76 76) 108),Z3644,(R (R Z5791 u39 39) u103 103)⟩,⟨Z1229,(R u49 Z2577 49),Z4330,Z6818⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7107,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u113 (R u65 Z1705 65) 113),Z2879,(R Z5366 u84 84)⟩,⟨⟨(R Z511 u76 76),Z7371,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1968,(R Z3235 u64 64),Z5615⟩,⟨⟨Z1004,(R (R Z7704 u64 64) u128 128),Z1004,Z1004⟩,(R u109 Z2360 109),Z3737,(R (R Z5836 u39 39) u103 103)⟩,⟨Z1368,(R u113 Z2616 113),Z4562,Z6842⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7151 u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1788 u39 39),Z2993,(R Z5400 u84 84)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z7513,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,(R (R Z2078 u72 72) u103 103),Z3452,(R (R Z5681 u39 39) u103 103)⟩,⟨⟨(R u94 Z1135 94),Z7771,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u113 Z2506 113),Z3860,Z6740⟩,⟨Z1426,Z2668,(R Z5073 u84 84),(R (R Z6877 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6890,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u12 Z1433 12),(R Z2680 u84 84),(R (R Z5094 u39 39) u103 103)⟩,⟨⟨(R u8 Z261 8),Z7180,(R u8 Z261 8),(R u8 Z261 8)⟩,(R Z1813 u103 103),Z2998,(R Z5415 u84 84)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u30 30),Z7525,(R (R (R Z695 u13 13) u16 16) u30 30),(R (R (R Z695 u13 13) u16 16) u30 30)⟩,Z2136,Z3460,(R (R Z5709 u39 39) u103 103)⟩,⟨⟨Z1140,Z7803,Z1140,Z1140⟩,(R u113 Z2512 113),Z3874,Z6753⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6974,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u94 (R u93 Z1535 93) 94),Z2779,Z5174⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z7266,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u108 Z1846 108),Z3044,(R (R Z5484 u39 39) u103 103)⟩,⟨⟨Z906,(R (R Z7577 u64 64) u128 128),Z906,Z906⟩,(R u108 Z2223 108),Z3613,(R (R Z5761 u39 39) u103 103)⟩,⟨(R u8 Z1207 8),(R u113 Z2549 113),Z4167,Z6794⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7047,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1632 u16 16) u30 30) u64 64),(R Z2837 u103 103),(R Z5337 u84 84)⟩,⟨⟨Z406,(R (R Z7342 u64 64) u128 128),Z406,Z406⟩,(R Z1920 u103 103),(R u108 Z3098 108),Z5568⟩,⟨⟨Z993,Z7661,Z993,Z993⟩,(R u109 Z2314 109),Z3668,(R (R Z5819 u39 39) u103 103)⟩,⟨(R (R Z1250 u72 72) u84 84),(R u49 Z2589 49),Z4430,Z6824⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7117 u64 64) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1735,(R u49 Z2895 49),(R (R (R Z5374 u39 39) u84 84) u103 103)⟩,⟨⟨(R u12 Z522 12),(R (R Z7394 u64 64) u128 128),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1974,Z3317,(R (R Z5630 u39 39) u103 103)⟩,⟨⟨Z1009,(R (R Z7722 u64 64) u128 128),Z1009,Z1009⟩,(R u45 (R u15 Z2398 15) 45),Z3793,(R (R Z6167 u64 64) u128 128)⟩,⟨(R (R Z1407 u89 89) u95 95),Z2646,(R (R Z4631 u39 39) u103 103),Z6850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6905,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1464 u76 76) u84 84),(R u113 Z2713 113),Z5135⟩,⟨⟨Z293,Z7209,Z293,Z293⟩,Z1818,Z3009,Z5437⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z7533,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,(R Z2159 u44 44),Z3465,(R (R Z5726 u39 39) u103 103)⟩,⟨⟨Z1169,(R (R Z7817 u64 64) u128 128),Z1169,Z1169⟩,(R u113 Z2519 113),Z3878,Z6758⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6984,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u29 (R u15 Z1556 15) 29),Z2789,(R Z5316 u84 84)⟩,⟨⟨(R u8 Z356 8),(R (R Z7282 u64 64) u128 128),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u108 Z1853 108),Z3049,Z5496⟩,⟨⟨(R Z932 u84 84),(R (R Z7611 u64 64) u128 128),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u108 Z2269 108),Z3617,(R (R Z5765 u39 39) u103 103)⟩,⟨(R u8 Z1215 8),(R u113 Z2554 113),(R Z4274 u84 84),(R (R Z6805 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7062,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u49 (R u1 Z1669 1) 49),Z2846,(R Z5349 u84 84)⟩,⟨⟨(R u12 Z472 12),Z7348,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1936,Z3158,(R (R Z5600 u39 39) u103 103)⟩,⟨⟨Z997,(R (R Z7677 u64 64) u128 128),Z997,Z997⟩,(R u45 Z2332 45),Z3710,(R (R Z5824 u39 39) u103 103)⟩,⟨Z1307,(R u113 Z2603 113),Z4466,Z6831⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z7122,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,Z1756,Z2958,(R Z5383 u84 84)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z7495,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R u8 Z2046 8),Z3337,(R (R Z5655 u39 39) u103 103)⟩,⟨⟨Z1108,(R (R Z7740 u64 64) u128 128),Z1108,Z1108⟩,Z2435,Z3823,Z6723⟩,⟨(R (R Z1412 u89 89) u95 95),Z2651,(R (R Z4639 u39 39) u103 103),Z6857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6931 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u94 (R u93 Z1527 93) 94),Z2749,(R (R Z5157 u39 39) u103 103)⟩,⟨⟨(R Z297 u72 72),Z7232,(R Z297 u72 72),(R Z297 u72 72)⟩,Z1824,Z3029,Z5459⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z7545 u64 64) u128 128),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,(R u108 Z2177 108),Z3500,(R (R Z5731 u39 39) u103 103)⟩,⟨⟨Z1184,(R (R Z7848 u64 64) u128 128),Z1184,Z1184⟩,(R u49 Z2524 49),Z3885,Z6768⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7010,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u29 (R u15 Z1567 15) 29),Z2817,(R Z5323 u84 84)⟩,⟨⟨(R u8 Z363 8),Z7308,(R u8 Z363 8),(R u8 Z363 8)⟩,(R u108 Z1859 108),Z3056,Z5544⟩,⟨⟨Z960,Z7637,Z960,Z960⟩,(R u108 Z2280 108),Z3633,Z5784⟩,⟨Z1219,Z2574,(R Z4307 u84 84),Z6812⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7094 u64 64) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u113 (R u65 Z1695 65) 113),Z2870,(R Z5358 u84 84)⟩,⟨⟨(R Z507 u76 76),Z7356,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1960,(R (R Z3182 u30 30) u64 64),(R (R Z5609 u39 39) u103 103)⟩,⟨⟨Z1001,Z7689,Z1001,Z1001⟩,(R u45 Z2338 45),Z3719,(R (R Z5832 u39 39) u103 103)⟩,⟨Z1347,(R u113 Z2613 113),Z4526,(R (R Z6838 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z7144 u64 64) u128 128),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1762,Z2965,(R (R (R Z5396 u39 39) u84 84) u103 103)⟩,⟨⟨(R u12 Z579 12),Z7506,(R u12 Z579 12),(R u12 Z579 12)⟩,Z2068,Z3434,Z5662⟩,⟨⟨(R Z1121 u30 30),(R (R Z7758 u64 64) u128 128),(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R u108 (R u80 Z2479 80) 108),Z3854,Z6732⟩,⟨(R u12 Z1421 12),Z2662,(R (R Z4647 u39 39) u103 103),Z6869⟩⟩⟩,⟨⟨⟨⟨Z35,Z6953,Z35,Z35⟩,(R u94 (R u93 Z1531 93) 94),Z2770,(R (R Z5169 u39 39) u103 103)⟩,⟨⟨(R u8 Z303 8),Z7248,(R u8 Z303 8),(R u8 Z303 8)⟩,Z1831,Z3037,Z5469⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7560 u64 64) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2211 u44 44),Z3531,Z5740⟩,⟨(R (R Z1198 u85 85) u95 95),(R u49 Z2528 49),Z4138,Z6773⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7026 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1627 u16 16) u30 30),Z2828,(R Z5329 u84 84)⟩,⟨⟨(R u8 Z372 8),(R (R Z7319 u64 64) u128 128),(R u8 Z372 8),(R u8 Z372 8)⟩,Z1867,(R u108 Z3086 108),(R (R Z5562 u39 39) u103 103)⟩,⟨⟨(R Z986 u84 84),Z7646,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u45 Z2297 45),Z3645,(R (R Z5792 u39 39) u103 103)⟩,⟨Z1231,(R u49 Z2578 49),(R (R Z4338 u39 39) u103 103),Z6819⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7108,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1712,(R Z2887 u128 128),(R Z5368 u84 84)⟩,⟨⟨Z512,(R (R Z7376 u64 64) u128 128),Z512,Z512⟩,Z1969,(R (R Z3258 u125 125) u128 128),(R (R Z5625 u39 39) u103 103)⟩,⟨⟨Z1005,Z7706,Z1005,Z1005⟩,Z2382,Z3756,(R (R Z5837 u39 39) u103 103)⟩,⟨Z1374,(R u113 Z2617 113),(R (R Z4623 u39 39) u103 103),Z6843⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7158,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1789,Z2994,(R Z5401 u84 84)⟩,⟨⟨Z671,Z7516,Z671,Z671⟩,Z2083,Z3454,(R (R Z5684 u39 39) u103 103)⟩,⟨⟨(R u94 Z1136 94),Z7773,(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u113 Z2507 113),Z3861,(R (R Z6747 u64 64) u128 128)⟩,⟨(R u12 Z1427 12),(R Z2676 u84 84),(R Z5077 u84 84),(R (R Z6880 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13821 ok13821)
