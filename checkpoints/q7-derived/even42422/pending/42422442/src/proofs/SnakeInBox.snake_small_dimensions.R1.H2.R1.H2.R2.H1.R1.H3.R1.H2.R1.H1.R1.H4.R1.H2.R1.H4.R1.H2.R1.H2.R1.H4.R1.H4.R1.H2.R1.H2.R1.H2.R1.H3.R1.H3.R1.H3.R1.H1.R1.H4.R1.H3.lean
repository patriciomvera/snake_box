import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s40473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105589) (lf 9445777875628221857800) (lf 57349)) (node (lf 303139) (lf 14362001475) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 131953475846196) (lf 17114325151) (lf 17114325151)) (node (lf 15101304989) (lf 1130500273023090702) (lf 15101304989) (lf 15101304989))) (node (node (lf 13355835527) (lf 3227913) (lf 9002758786880050085908) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 878297595452440606) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416069) (lf 7896071238244798824472) (lf 5436416069) (lf 5436416069)) (node (lf 7852597349) (lf 1130500274499485732) (lf 7852597349) (lf 7852597349))) (node (node (lf 1204243) (lf 3522881) (lf 9445615761434799013924) (lf 1204243)) (node (lf 11216124835161333678124) (lf 900819985864613942) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040730823) (lf 7822239238048180518958) (lf 16040730823) (lf 16040730823)) (node (lf 7584194605) (lf 1044942876092203076) (lf 7584194605) (lf 7584194605))) (node (node (lf 6715326495144419672198) (lf 3228021) (lf 9445624786226239815748) (lf 6715326495144419672198)) (node (lf 1581237) (lf 95667712540696) (lf 1581237) (lf 1581237)) (node (lf 1098999269653250196) (lf 138002668584987) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132507192107185) (lf 5534653800828964536328) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1204359) (lf 69826975227967) (lf 7231862344203410636812) (lf 1204359)) (node (lf 1026919682631049378) (lf 783715955561054232) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 139650862661696) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 747682760227078164) (lf 17114587351) (lf 17114587351))) (node (node (lf 109961364447364) (lf 3326229) (lf 7674584207470803320854) (lf 109961364447364)) (node (lf 8707655931444491223180) (lf 1008913529518686238) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 8855446045267516456984) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 1130538757407031332) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840614172431630340) (lf 3490125) (lf 9445777891021384646692) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 1144019866924638272) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 7822338320538517733428) (lf 1712209) (lf 1712209)) (node (lf 1080994217999302828) (lf 1062958374113345606) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84122774184073) (lf 3441021) (lf 9076843028238220197958) (lf 84122774184073)) (node (lf 1564851) (lf 105563585773596) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 1130512367248523272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419117745) (lf 7231799291609604079624) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4630618117) (lf 70927023743041) (lf 6493992582353198022670) (lf 4630618117)) (node (lf 3288653861) (lf 1008895936929988632) (lf 3288653861) (lf 3288653861)) (node (lf 117111747289221) (lf 123159664394326) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958095056) (lf 1071941933398343700) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42334217805837) (lf 3162407) (lf 8560181045397803286550) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 954857684640227372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 7896161312436369653788) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 1071947981182058534) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136348821) (lf 3359067) (lf 8560226090190170095654) (lf 117110136348821)) (node (lf 16443154597) (lf 1080973874818842696) (lf 16443154597) (lf 16443154597)) (node (lf 132505178579145) (lf 9371846814931498893376) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943791) (lf 1130538760359821392) (lf 16040943791) (lf 16040943791))) (node (node (lf 6241361941) (lf 10469531676) (lf 6241361941) (lf 6241361941)) (node (lf 4094074925) (lf 117658348077086) (lf 4094074925) (lf 4094074925)) (node (lf 761931) (lf 698139315498287116) (lf 761931) (lf 761931)) (node (lf 16443662549) (lf 8781397851398063046664) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1006706695) (lf 3162371) (lf 7231799298206673846292) (lf 1006706695)) (node (lf 11745452171) (lf 900805692213452828) (lf 11745452171) (lf 11745452171)) (node (lf 127007083520135) (lf 7379409281792660979736) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990885) (lf 1130517865746268182) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980775231620) (lf 3506485) (lf 9445480653445977653284) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 900827139535339566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 8855247897879028072492) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145189) (lf 1130531061630828592) (lf 16175145189) (lf 16175145189))) (node (node (lf 84023517438318590189256710) (lf 3309929) (lf 9076689893756261417008) (lf 84023517438318590189256710)) (node (lf 16577388723) (lf 1144030862041055299) (lf 16577388723) (lf 16577388723)) (node (lf 7852433477) (lf 9371900862525073948744) (lf 7852433477) (lf 7852433477)) (node (lf 70926084186217) (lf 1130537662727225452) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 999886538786652302) (lf 12885426211) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 100067235512366) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 1130531059214909452) (lf 1728667) (lf 1728667)) (node (lf 16577880247) (lf 9076680864566774104072) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 548871) (lf 2089211) (lf 9445795890026731372552) (lf 548871)) (node (lf 1351843) (lf 15033983072) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601584) (lf 112162400469046) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1008927826794610844) (lf 1130512367651176462) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 7305658333200028598407) (lf 3195149) (lf 7305793440084505690132) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 819741998096760862) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899512329) (lf 7822320290746845429784) (lf 4899512329) (lf 4899512329)) (node (lf 7315693637) (lf 1130512369127571492) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3227973) (lf 8781541981979301953572) (lf 12013707411)) (node (lf 132504104607917) (lf 1008913531129298998) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040681671) (lf 9371810776238875213870) (lf 16040681671) (lf 16040681671)) (node (lf 110016382146554406048989228) (lf 1071964473856475204) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551489900678) (lf 3162487) (lf 8707908145663846449220) (lf 7896026205551489900678)) (node (lf 499763) (lf 109961363914776) (lf 499763) (lf 499763)) (node (lf 7986667591) (lf 698139315229851656) (lf 7986667591) (lf 7986667591)) (node (lf 141303419363537) (lf 5534689829625983565832) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1335435) (lf 14093884494345342271550) (lf 8781388846397831544844) (lf 1335435)) (node (lf 1368103) (lf 819738699561877528) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 123158724870216) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1130500273425743892) (lf 17114587295) (lf 17114587295))) (node (node (lf 5033271307) (lf 3375389) (lf 9076536757075279380502) (lf 5033271307)) (node (lf 1433647) (lf 783720904101576748) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 6420178592157042720796) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1892455) (lf 792724804284579878) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235091) (lf 3260753) (lf 9076897052742051069988) (lf 117108257235091)) (node (lf 64324987412517) (lf 918844280247222339) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192777) (lf 9371900851529957670964) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584176538450182190) (lf 1098987171132375110) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 84122707067016) (lf 3359103) (lf 8707908152260916215888) (lf 84122707067016)) (node (lf 1466539) (lf 117658213859356) (lf 1466539) (lf 1466539)) (node (lf 6510272585) (lf 1130531058946473992) (lf 6510272585) (lf 6510272585)) (node (lf 9445818464107209818288) (lf 9445408580458776805384) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 9463472261) (lf 8657838145) (lf 8560027918612425900046) (lf 9463472261)) (node (lf 7046832167) (lf 1080947480969371672) (lf 7046832167) (lf 7046832167)) (node (lf 8412670170696942895236) (lf 139653010145376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589652176) (lf 1107970730417373204) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9887797121271134789636) (lf 3244331) (lf 8707908120375079010326) (lf 9887797121271134789636)) (node (lf 97318524510375) (lf 963877534184423468) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 8264961087021922041886) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 1107976778201088038) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957885309074) (lf 3490139) (lf 9445777892120896274470) (lf 7822230220957885309074)) (node (lf 1499191) (lf 954875276826345539) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 8855392024062220468288) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 1071984265065775208) (lf 17114718383) (lf 17114718383))) (node (node (lf 121506572181645) (lf 10603749406) (lf 121506572181645) (lf 121506572181645)) (node (lf 499757) (lf 95669054717996) (lf 499757) (lf 499757)) (node (lf 12765570287955020955674) (lf 738675560435449868) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 16443416757) (lf 7305703361494888349704) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1543626759) (lf 3227907) (lf 9445408587055846572052) (lf 1543626759)) (node (lf 26941055131685) (lf 963856087935901724) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 7527046284777389129752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 1130533258909286422) (lf 1990887) (lf 1990887))) (node (node (lf 1215988393071165446) (lf 3473719) (lf 8560081973902582349860) (lf 1215988393071165446)) (node (lf 8781505959233624260750) (lf 1144021519413788718) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 7527172396562072010796) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461640) (lf 1130534360165761072) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 87421443301511) (lf 3260781) (lf 9002947953457562779696) (lf 87421443301511)) (node (lf 12282290327) (lf 1080981565829988419) (lf 12282290327) (lf 12282290327)) (node (lf 64327135043605) (lf 8855392030659290234956) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186161) (lf 1153059509154873452) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 2080612377) (lf 13423108168) (lf 2080612377) (lf 2080612377)) (node (lf 4228243487) (lf 116559910174766) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 1130534357749841932) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 8707754990291166740488) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 548883) (lf 7852630077) (lf 5534689831825006821388) (lf 548883)) (node (lf 1351717) (lf 17046986878) (lf 1351717) (lf 1351717)) (node (lf 17248559293) (lf 131953610063926) (lf 17248559293) (lf 17248559293)) (node (lf 8523604055) (lf 1062934733740933134) (lf 8523604055) (lf 8523604055))) (node (node (lf 9740205143286557491204) (lf 3211535) (lf 9445777882225291624468) (lf 9740205143286557491204)) (node (lf 130304007577765) (lf 918823944785068062) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 8855355973274968883224) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 1130531060825522212) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3162439) (lf 8781587017975575740452) (lf 7748434236364146507923)) (node (lf 131954281685166) (lf 918839882200670272) (lf 131954281685166) (lf 131954281685166)) (node (lf 16040648847) (lf 7822338317239982850094) (lf 16040648847) (lf 16040648847)) (node (lf 132507057823949) (lf 1107993270875504708) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1677910037) (lf 3309943) (lf 9076861041537218084932) (lf 1677910037)) (node (lf 516139) (lf 123155503644696) (lf 516139) (lf 516139)) (node (lf 103367511432038389123694614) (lf 1130493675550572552) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856721) (lf 7305577260705321746440) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099733975230) (lf 8707655913298387664908) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 900803493190197272) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 117661435084876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8657838175) (lf 891797948303196180) (lf 8657838175) (lf 8657838175))) (node (node (lf 13624254603) (lf 3359007) (lf 9076545764274534137878) (lf 13624254603)) (node (lf 26941189316623) (lf 878300894926897196) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249747592) (lf 7527046286976412385308) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047274535) (lf 891803996086911014) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657349) (lf 3490133) (lf 9002803832771928522790) (lf 86321931657349)) (node (lf 11363716799950764785684) (lf 954873077803057219) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12396716473473078755400) (lf 7896107283534492270646) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735783) (lf 1044949473161969744) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 221203) (lf 3473791) (lf 9445795929609149972560) (lf 221203)) (node (lf 2056363) (lf 94568603549726) (lf 2056363) (lf 2056363)) (node (lf 6510256153) (lf 1130534357481406472) (lf 6510256153) (lf 6510256153)) (node (lf 16443662547) (lf 7674584199774221926408) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10000375941) (lf 141304358904033) (lf 9445480641351349747726) (lf 10000375941)) (node (lf 7046733833) (lf 774708756574732316) (lf 7046733833) (lf 7046733833)) (node (lf 12027736542807803314182) (lf 6641530511643681980440) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 827427) (lf 1130494776001740822) (lf 827427) (lf 827427))) (node (node (lf 95118293049477) (lf 3457325) (lf 6494001601647080685604) (lf 95118293049477)) (node (lf 105015240155279) (lf 1080971124496269356) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947140) (lf 8265042151815214858270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 1153059504457252902) (lf 15503777959) (lf 15503777959))) (node (node (lf 17044108140563) (lf 3195235) (lf 9445804913718660546598) (lf 17044108140563)) (node (lf 65424633159703) (lf 1144026463994478659) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 9372026958916594040896) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 1108013062084804712) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 990895282651873420) (lf 13087637548) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 109962706092076) (lf 12953559197) (lf 12953559197)) (node (lf 2056413) (lf 1130500272888872972) (lf 2056413) (lf 2056413)) (node (lf 69826975162423) (lf 9002803816279254106120) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 7305649324896429572116) (lf 4764917767)) (node (lf 26941055082509) (lf 1080949679992627228) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 7822203197156533583896) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 1107970730551590934) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911371) (lf 3440955) (lf 9445525689442251440164) (lf 96217938911371)) (node (lf 62125695688749) (lf 954862087988478004) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 8265060173910305767468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 1130538758212337712) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782161559) (lf 3244399) (lf 9445777897618454413360) (lf 118209782161559)) (node (lf 135801968320663) (lf 1080987068958376032) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 9372026965513663807564) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129454063665) (lf 1130538762373087342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6509813785) (lf 13691543628) (lf 6509813785) (lf 6509813785)) (node (lf 12953575599) (lf 139649654702126) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 1153006726154289164) (lf 6241820749) (lf 6241820749)) (node (lf 9372058511608756486326) (lf 9445624753240890982408) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1204357) (lf 1711431637323710524) (lf 6051207673089068548108) (lf 1204357)) (node (lf 99517413499013) (lf 702645109250031640) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 116561118134336) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 1098963530759962638) (lf 1843423) (lf 1843423))) (node (node (lf 900803497552822404) (lf 3358995) (lf 6125057705276382412822) (lf 900803497552822404)) (node (lf 103915460010125) (lf 954870333990141982) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 8855392002071987912728) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 1098968479434702884) (lf 15638241445) (lf 15638241445))) (node (node (lf 46731190542357) (lf 3293511) (lf 8707908128071660404772) (lf 46731190542357)) (node (lf 12282405043) (lf 963877535526600768) (lf 12282405043) (lf 12282405043)) (node (lf 1071971074081079438) (lf 9371900848231422787630) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1080994218402152620) (lf 1153059506470518852) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1677893641) (lf 3219847) (lf 8707800060372300988486) (lf 1677893641)) (node (lf 1548467) (lf 94568469331996) (lf 1548467) (lf 1548467)) (node (lf 999917328870719638) (lf 1130500272620437512) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 132507057660081) (lf 9002677715489687502856) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483101701) (lf 8658083953) (lf 9445795892225754628108) (lf 2483101701)) (node (lf 1035927981531652258) (lf 954846689523949592) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 117661971955796) (lf 112713432342661) (lf 112713432342661)) (node (lf 8657838161) (lf 1044920335634071572) (lf 8657838161) (lf 8657838161))) (node (node (lf 1155085) (lf 3178789) (lf 9445525681745670045718) (lf 1155085)) (node (lf 61026049810471) (lf 878307491996762156) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679563) (lf 7527172387765978988572) (lf 1679563) (lf 1679563)) (node (lf 7986798663) (lf 1044926383417786406) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108257235077) (lf 3211609) (lf 9002893904764476096550) (lf 117108257235077)) (node (lf 12685058213) (lf 963880284506996808) (lf 12685058213) (lf 12685058213)) (node (lf 15101206729) (lf 8855401025763917086774) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735727) (lf 1130534362313244752) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269899) (lf 10939990040) (lf 9445840978799563292776) (lf 1269899)) (node (lf 4362575925) (lf 105563719991326) (lf 4362575925) (lf 4362575925)) (node (lf 1549291054145634328) (lf 1130538755527983112) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9224480056519836713138) (lf 6494001586253917896712) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221666949) (lf 17248952513) (lf 8707908115977032499214) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 878297595318222876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503794375) (lf 8855139800492854706200) (lf 15503794375) (lf 15503794375)) (node (lf 942147) (lf 1130511268676403222) (lf 942147) (lf 942147))) (node (node (lf 774704907278172292) (lf 3162419) (lf 8560036937906308562980) (lf 774704907278172292)) (node (lf 131403384971407) (lf 810743601377476654) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 7084360466799689891884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960349040712) (lf 1130512369932877872) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 30238650327059) (lf 3178857) (lf 8560172052492199690288) (lf 30238650327059)) (node (lf 11437512780695877238806) (lf 963886881576763476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8929188018558074372242) (lf 9371864833728054919240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913457) (lf 1071986461069115419) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 34636696838159) (lf 12080144436) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 123156845821996) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1130512367516958732) (lf 2056415) (lf 2056415)) (node (lf 13798700558169410289718) (lf 8560172030501967134728) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 9002749779680795328532) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 774708756708950046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 7896026202248525037592) (lf 44535120453641) (lf 44535120453641)) (node (lf 1597603) (lf 747687708499165220) (lf 1597603) (lf 1597603))) (node (node (lf 10671480967) (lf 3350935) (lf 8707745998485074772004) (lf 10671480967)) (node (lf 4362477613) (lf 1080962874132160564) (lf 4362477613) (lf 4362477613)) (node (lf 14027415751) (lf 8855392013067104190508) (lf 14027415751) (lf 14027415751)) (node (lf 1941613) (lf 891820488761327684) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488007) (lf 3457393) (lf 9445840948013237714992) (lf 100615985488007)) (node (lf 12953510041) (lf 1144046259834699888) (lf 12953510041) (lf 12953510041)) (node (lf 990909030104334484) (lf 9372026969911710318676) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 111225898279994892218925104) (lf 1153055655428358260) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6510092317) (lf 14227767363) (lf 6510092317) (lf 6510092317)) (node (lf 12819292319) (lf 112162266251316) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 738675560569667598) (lf 6241755165) (lf 6241755165)) (node (lf 17249001705) (lf 9445669789237164769288) (lf 17249001705) (lf 17249001705)))))) (node (node (node (node (node (lf 90117) (lf 2007273) (lf 8781713103371979554824) (lf 90117)) (node (lf 319523) (lf 14362894422) (lf 319523) (lf 319523)) (node (lf 9371810785588483047582) (lf 139650057355316) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832804045) (lf 882790748645785614) (lf 14832804045) (lf 14832804045))) (node (node (lf 11208417415) (lf 3260681) (lf 8560081965106489327636) (lf 11208417415)) (node (lf 90673421238059478307602444) (lf 810737553727979550) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 8265006119719660945432) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 882795697320525860) (lf 7047258181) (lf 7047258181))) (node (node (lf 1543675923) (lf 3547567) (lf 7674737337554715590692) (lf 1543675923)) (node (lf 106114751783085) (lf 963870386754863158) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027382927) (lf 7896026214343152943150) (lf 14027382927) (lf 14027382927)) (node (lf 62129722466349) (lf 1130531062973005892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7895918115861830975622) (lf 3277173) (lf 8560226106682844512324) (lf 7895918115861830975622)) (node (lf 1482905) (lf 98966247473176) (lf 1482905) (lf 1482905)) (node (lf 1761367) (lf 698134917183275016) (lf 1761367) (lf 1761367)) (node (lf 141303419363561) (lf 9445363544462503018504) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1335431) (lf 14093889002893308969022) (lf 7305649320498383061004) (lf 1335431)) (node (lf 1026915284114751620) (lf 810737553325326360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 112163608428616) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 1130494775867523092) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3162391) (lf 8560027923010472411158) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1080953531370700830) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455598217) (lf 9371954879332323426328) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 1153011673150554139) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840616371656237060) (lf 3178833) (lf 9003074047650059616292) (lf 83418980840616371656237060)) (node (lf 8929043885775664726162) (lf 1144021520621748288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 8855355988668131672116) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 1130533262130511942) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 3473789) (lf 9445777909713082318918) (lf 10268893333)) (node (lf 1564843) (lf 109961632350236) (lf 1564843) (lf 1564843)) (node (lf 6510272597) (lf 936833943771676680) (lf 6510272597) (lf 6510272597)) (node (lf 9445818464107210014928) (lf 7305586267904576503816) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 2483200005) (lf 70927023611969) (lf 7231862345302922264590) (lf 2483200005)) (node (lf 2617548809) (lf 1008889885857701912) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172896167502018) (lf 131955757547606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140752589668572) (lf 1130534358286712852) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9887652997285959254020) (lf 3260711) (lf 8707754997987748134934) (lf 9887652997285959254020)) (node (lf 91277957880799342247591950) (lf 963864884028997667) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388921925) (lf 6420241643651337650206) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257863) (lf 1130534359494672422) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136283269) (lf 3391835) (lf 9445669805729839185958) (lf 117110136283269)) (node (lf 16443154581) (lf 1144024264971190339) (lf 16443154581) (lf 16443154581)) (node (lf 132506252353741) (lf 7822338327135587500096) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 1153059507275825232) (lf 17114718439) (lf 17114718439))) (node (node (lf 33537050976269) (lf 13087506460) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 123155906297886) (lf 4094074909) (lf 4094074909)) (node (lf 761883) (lf 1130484879725854732) (lf 761883) (lf 761883)) (node (lf 16443662517) (lf 9002758780282980319240) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 7674521155976508391444) (lf 1543577607)) (node (lf 15772016811) (lf 918820090991370268) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 7895918115857467949080) (lf 15503909063) (lf 15503909063)) (node (lf 1876163) (lf 1044920335768289302) (lf 1876163) (lf 1876163))) (node (node (lf 918828892453707908) (lf 3359031) (lf 7231916400593078714404) (lf 918828892453707908)) (node (lf 8781442908838841073806) (lf 954870335063883822) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 7822284272944942678060) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 1062946279485440048) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 84023517546404981246148614) (lf 3178861) (lf 9445624775231123537968) (lf 84023517546404981246148614)) (node (lf 12819292327) (lf 1144030866671910996) (lf 12819292327) (lf 12819292327)) (node (lf 5704818709) (lf 8265105225299742343240) (lf 5704818709) (lf 5704818709)) (node (lf 62129722695761) (lf 1108015261108060268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999903581552459926) (lf 12886237248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 105564793733166) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 1062934733606715404) (lf 2056395) (lf 2056395)) (node (lf 17114783975) (lf 9445615746041636225032) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 155659) (lf 2056435) (lf 9445831918823750402056) (lf 155659)) (node (lf 1368227) (lf 16107462768) (lf 1368227) (lf 1368227)) (node (lf 12953575601) (lf 116560447045686) (lf 12953575601) (lf 12953575601)) (node (lf 6510338135) (lf 1130517865209397262) (lf 6510338135) (lf 6510338135))) (node (node (lf 1122313) (lf 3244301) (lf 9002893894868871446548) (lf 1122313)) (node (lf 130303739125925) (lf 864780749256523806) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 7896107267041817853976) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 936838887815544859) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161191059) (lf 3260741) (lf 9076689887159191650340) (lf 14161191059)) (node (lf 105564995961004) (lf 1144014371850010678) (lf 105564995961004) (lf 105564995961004)) (node (lf 13624729743) (lf 7822320302841473335342) (lf 13624729743) (lf 13624729743)) (node (lf 132507057873101) (lf 1130534361507938372) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7896026205551422750854) (lf 3211639) (lf 9076843027138708570180) (lf 7896026205551422750854)) (node (lf 499755) (lf 112160387203096) (lf 499755) (lf 499755)) (node (lf 5839052823) (lf 1130484879457419272) (lf 5839052823) (lf 5839052823)) (node (lf 141303419363505) (lf 6051198663690790535176) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1597579) (lf 141304358953199) (lf 6494001588452941152268) (lf 1597579)) (node (lf 3691372583) (lf 864780748853870616) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115943860034904130) (lf 131954818023496) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 882786895388696596) (lf 1843297) (lf 1843297))) (node (node (lf 2885804043) (lf 3440925) (lf 9445471638550141501462) (lf 2885804043)) (node (lf 26941189349415) (lf 878297596391964716) (lf 26941189349415) (lf 26941189349415)) (node (lf 936859236700815496) (lf 7379409283991684235292) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449944167) (lf 1130500274633703462) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626131) (lf 3342673) (lf 9445831934216913190948) (lf 99516339626131)) (node (lf 64324987297813) (lf 918844288233209928) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791060552) (lf 7379562420672666271798) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203907735787) (lf 1130537660177088582) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 3383707) (lf 9445777915210640457808) (lf 1269787)) (node (lf 1466523) (lf 123155772080156) (lf 1466523) (lf 1466523)) (node (lf 6510272537) (lf 1062934733338279944) (lf 6510272537) (lf 6510272537)) (node (lf 9445818464106941382832) (lf 6125057697579801018376) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 10000343173) (lf 17249067249) (lf 8781388847497343172622) (lf 10000343173)) (node (lf 7046750217) (lf 1144003925751349272) (lf 7046750217) (lf 7046750217)) (node (lf 8412670172895966150788) (lf 139654083887216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 1153059503249293332) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3375405) (lf 9076843001849941131286) (lf 95118293049483)) (node (lf 105015240155303) (lf 1008900885470511148) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162573) (lf 9371765731446508404766) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 1130538757541249062) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 9003074048749571244070) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 963882476215304259) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933395) (lf 9371900858127027437632) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762366017710) (lf 1130534363923857512) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 846763051944411276) (lf 13087522846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499741) (lf 98967589650476) (lf 499741) (lf 499741)) (node (lf 1827037) (lf 747682759690207244) (lf 1827037) (lf 1827037)) (node (lf 1103514964915290292) (lf 7674638242969750470664) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617368583) (lf 3260675) (lf 6125057704176870785044) (lf 2617368583)) (node (lf 26941055131661) (lf 963877533110681628) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 7895981166252251250712) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 1071941933532561430) (lf 1892547) (lf 1892547))) (node (node (lf 1215997189164187654) (lf 3506487) (lf 8707655926492527198244) (lf 1215997189164187654)) (node (lf 1450033) (lf 819754099167117364) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 7822320301741961707564) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 1098975076504469552) (lf 1925227) (lf 1925227))) (node (node (lf 100615985504407) (lf 3309933) (lf 9076734929752535203888) (lf 100615985504407)) (node (lf 16577388711) (lf 1144031961552699459) (lf 16577388711) (lf 16577388711)) (node (lf 102762974726246480931749908) (lf 9371900864724097204300) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722499121) (lf 1099009161364930670) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 4362330141) (lf 13422362691) (lf 4362330141) (lf 4362330141)) (node (lf 8523341871) (lf 117659421818926) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 1098963530625744908) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 8781541966586139164680) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1711438234930479164) (lf 6051198665889813790732) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 17046683715) (lf 3557138469) (lf 3557138469)) (node (lf 17248559281) (lf 139650191573046) (lf 17248559281) (lf 17248559281)) (node (lf 6376054815) (lf 1130533258372415502) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187370119) (lf 3244303) (lf 9076861015148939018260) (lf 110511187370119)) (node (lf 103915728511117) (lf 918821190502998046) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028745) (lf 9371864807339775852568) (lf 7047028745) (lf 7047028745)) (node (lf 15906709733) (lf 1062939682415673380) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3211591) (lf 9002947946860493013028) (lf 1220629)) (node (lf 131954281685164) (lf 954868685058244672) (lf 131954281685164) (lf 131954281685164)) (node (lf 16040845455) (lf 8855355985369596788782) (lf 16040845455) (lf 16040845455)) (node (lf 132507057823917) (lf 1130538759554515012) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1677910025) (lf 3342711) (lf 9445795923012080205892) (lf 1677910025)) (node (lf 417835) (lf 131951596797976) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 747682759421771784) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856689) (lf 7674512142180183867400) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1089541) (lf 9445881521099197104318) (lf 8707908114877520871436) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 918823944382414872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 123158993305676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8657838161) (lf 1130512368053829652) (lf 8657838161) (lf 8657838161))) (node (node (lf 11476787339) (lf 3490079) (lf 9445480645749396258838) (lf 11476787339)) (node (lf 61026184060967) (lf 819749701120606252) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249731208) (lf 7895981168451274506268) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986864231) (lf 1130512369261789222) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339658901) (lf 3408215) (lf 9445525690541763067942) (lf 99516339658901)) (node (lf 12148170917) (lf 954873085252239432) (lf 12148170917) (lf 12148170917)) (node (lf 14027432137) (lf 9371846809433940754486) (lf 14027432137) (lf 14027432137)) (node (lf 16175194343) (lf 1130531063778312272) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286299) (lf 3506559) (lf 9003074085033454960744) (lf 1286299)) (node (lf 2056347) (lf 95668115193886) (lf 2056347) (lf 2056347)) (node (lf 5704851481) (lf 1098963530357309448) (lf 5704851481) (lf 5704851481)) (node (lf 16577880275) (lf 8707601867903835865096) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074117765) (lf 141304358904001) (lf 8707655914397899292686) (lf 11074117765)) (node (lf 7046832137) (lf 774704902311346204) (lf 7046832137) (lf 7046832137)) (node (lf 98531217821732469624815622) (lf 6715317487938654404632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876647) (lf 792718756635082774) (lf 876647) (lf 876647))) (node (node (lf 112710479093893) (lf 3359023) (lf 7231871364596804927524) (lf 112710479093893)) (node (lf 131403519221903) (lf 1144008874291871788) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 7896161313535881281566) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 882802294390292528) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238650343447) (lf 3228003) (lf 9445831935316424818726) (lf 30238650343447)) (node (lf 11437260579116744491030) (lf 1144026468625399884) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16309215443) (lf 7822338331533634011208) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 1130538761970434152) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8117414155484147122316) (lf 11678277678) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 112161729380396) (lf 12685058221) (lf 12685058221)) (node (lf 1810587) (lf 882790748511567884) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 9445525674049088651272) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4765048839) (lf 3326211) (lf 7674584206371291693076) (lf 4765048839)) (node (lf 59926672416805) (lf 1144003926019784732) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 8264925054926368129048) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 1130538756467507222) (lf 1925283) (lf 1925283))) (node (node (lf 10671480971) (lf 3473723) (lf 7305793448880598712356) (lf 10671480971)) (node (lf 4362477615) (lf 963869287243235380) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 8855355984270085161004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 1153018270220419099) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488019) (lf 3285391) (lf 9076861030542101807152) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 1144037461594194016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 8265105231896812109908) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926083956785) (lf 1153059509289091182) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 6510092319) (lf 13690830915) (lf 6510092319) (lf 6510092319)) (node (lf 12953575583) (lf 100067638165556) (lf 12953575583) (lf 12953575583)) (node (lf 761941) (lf 1153059502712422412) (lf 761941) (lf 761941)) (node (lf 17249001717) (lf 8560226073697495678984) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 6493929530858903093260) (lf 1335429)) (node (lf 125906229502117) (lf 711652308504789016) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 117660629778496) (lf 614467) (lf 614467)) (node (lf 17114603743) (lf 698140415546802196) (lf 17114603743) (lf 17114603743))) (node (node (lf 109960357789828) (lf 3178773) (lf 6493992586751244533782) (lf 109960357789828)) (node (lf 130303739076749) (lf 963857187447529502) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 9371900836136794882072) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 1130537657895387172) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801155093) (lf 3342663) (lf 8781695104366632828964) (lf 46732801155093)) (node (lf 12148170899) (lf 1008911880586788928) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159822) (lf 7527136372163099492404) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8855504637150434525356) (lf 1130517868967493702) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 204821) (lf 3375485) (lf 9445669823322025230406) (lf 204821)) (node (lf 1548459) (lf 95667980976156) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951382) (lf 882790748243132424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419314385) (lf 9445399573259522048008) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 4630585349) (lf 8658083937) (lf 6051198666989325418510) (lf 4630585349)) (node (lf 1035923583015338118) (lf 954870333587488792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377215173) (lf 123159530176596) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345490641) (lf 1130531059751780372) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 24740957888523) (lf 3195173) (lf 8560172038198548529174) (lf 24740957888523)) (node (lf 61026049810447) (lf 900827139401121836) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 7822320292945868685340) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 1130531060959739942) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136316053) (lf 3277145) (lf 9445615762534310641702) (lf 117110136316053)) (node (lf 12685058197) (lf 1008916278633300040) (lf 12685058197) (lf 12685058197)) (node (lf 16174948553) (lf 9371909859828724056118) (lf 16174948553) (lf 16174948553)) (node (lf 16175194287) (lf 1098992668690514000) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286173) (lf 10201096216) (lf 9076870070726705397868) (lf 1286173)) (node (lf 4362575917) (lf 109961766567966) (lf 4362575917) (lf 4362575917)) (node (lf 1549285556453179416) (lf 1153006725885853704) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 2007157) (lf 7674593206973476683784) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221798021) (lf 17248821441) (lf 9076861011850404134926) (lf 13221798021)) (node (lf 11745468587) (lf 810737553593761820) (lf 11745468587) (lf 11745468587)) (node (lf 13490512007) (lf 6346391613663047041048) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 891797948437413910) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918820095354028164) (lf 3375413) (lf 8707610890496253411364) (lf 918820095354028164)) (node (lf 131404458746023) (lf 819750800632234030) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 7527082324569524437036) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 936845489918836784) (lf 16175145191) (lf 16175145191))) (node (node (lf 30238650327047) (lf 3211625) (lf 9002893910262034235440) (lf 30238650327047)) (node (lf 11437512784544503480342) (lf 1008922875703066708) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1744981) (lf 7896161336625625464904) (lf 1744981) (lf 1744981)) (node (lf 70926084202577) (lf 1071986464089030764) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 86441664369572064459407374) (lf 12215148598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 131952938975276) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 936833944040112140) (lf 1826971) (lf 1826971)) (node (lf 113039213249465437307715638) (lf 8707745983091911983112) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 9076536755975767752724) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 774706001822973982) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 7379562404179991855128) (lf 7047028807) (lf 7047028807)) (node (lf 8929278100447367282850) (lf 1130494776941264932) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222791) (lf 3375425) (lf 8781532974780047196196) (lf 11745222791)) (node (lf 7583703085) (lf 1144013272338382900) (lf 7583703085) (lf 7583703085)) (node (lf 16040730827) (lf 8855446056262632734764) (lf 16040730827) (lf 16040730827)) (node (lf 7584194667) (lf 1130512371275055172) (lf 7584194667) (lf 7584194667))) (node (node (lf 118208171532423) (lf 3482023) (lf 7674737355146901635140) (lf 118208171532423)) (node (lf 1581239) (lf 85772107743256) (lf 1581239) (lf 1581239)) (node (lf 1098999269653364884) (lf 8855446079352376918102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192107241) (lf 1153059509691744372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6510092313) (lf 14228676692) (lf 6510092313) (lf 6510092313)) (node (lf 17114325175) (lf 116560312827956) (lf 17114325175) (lf 17114325175)) (node (lf 761885) (lf 747682759824424974) (lf 761885) (lf 761885)) (node (lf 2105591) (lf 8707908112678497615880) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 155653) (lf 2105577) (lf 9003074032256896827400) (lf 155653)) (node (lf 352291) (lf 15033720928) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 1130511268139532302) (lf 14832803997) (lf 14832803997))) (node (node (lf 13355901063) (lf 3326217) (lf 8707655917696434176020) (lf 13355901063)) (node (lf 97318390292645) (lf 810734798842003486) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 8855301930079440338968) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 1130511269615927332) (lf 7047258149) (lf 7047258149))) (node (node (lf 82814444134824463330082835) (lf 3178821) (lf 8560181053094384680996) (lf 82814444134824463330082835)) (node (lf 132503030849709) (lf 963877534855512118) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966988943) (lf 7527136368864564609070) (lf 14966988943) (lf 14966988943)) (node (lf 7315693645) (lf 1062957274601717828) (lf 7315693645) (lf 7315693645))) (node (node (lf 7896026205551489900690) (lf 3309941) (lf 8707800059272789360708) (lf 7896026205551489900690)) (node (lf 1581209) (lf 100065759117336) (lf 1581209) (lf 1581209)) (node (lf 5839151127) (lf 1130480481410842632) (lf 5839151127) (lf 5839151127)) (node (lf 132507192074449) (lf 6051171642093026263048) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597575) (lf 14093889002893308837950) (lf 7674584201973245181964) (lf 1597575)) (node (lf 1026919682161262724) (lf 810731500307120152) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 116561655005256) (lf 1728707) (lf 1728707)) (node (lf 2089183) (lf 792714901499109396) (lf 2089183) (lf 2089183))) (node (node (lf 1006739467) (lf 3277079) (lf 8707601875600417259542) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1144003926154002462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 9372026936926361485336) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 1153011674963247140) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321931657363) (lf 3211601) (lf 9076861023945032040484) (lf 86321931657363)) (node (lf 1482805) (lf 918844280247222307) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 7896161325630509187124) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 1071965573368102982) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893321) (lf 3506557) (lf 9076861042636729712710) (lf 10268893321)) (node (lf 1564827) (lf 112160655638556) (lf 1564827) (lf 1564827)) (node (lf 5839167561) (lf 1130517864806744072) (lf 5839167561) (lf 5839167561)) (node (lf 9445818464107210014896) (lf 7674521149379438624776) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 4630683653) (lf 8657969249) (lf 7305649321597894688782) (lf 4630683653)) (node (lf 7046750245) (lf 1008913529116033048) (lf 7046750245) (lf 7046750245)) (node (lf 7822338331541218279556) (lf 139652339056726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942032) (lf 1098963531162615828) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9887797112474035109892) (lf 3309863) (lf 9445624760937472376854) (lf 9887797112474035109892)) (node (lf 91277957943850287122169870) (lf 963864889196724268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 6715398556030482104350) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 1098969578946330662) (lf 15638257831) (lf 15638257831))) (node (node (lf 6641530511650192507012) (lf 3440987) (lf 8707908129171172032550) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 1144024269602144328) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 9371864829330008408128) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452463) (lf 1062977065811017832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85837127663780156267462668) (lf 10603487262) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499765) (lf 131951999451166) (lf 499765) (lf 499765)) (node (lf 778267) (lf 698140415009931276) (lf 778267) (lf 778267)) (node (lf 16443547861) (lf 9445480638052814864392) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2617319431) (lf 3195139) (lf 8707538824106122330132) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 954852741669879836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 8264852997332330070040) (lf 14430036103) (lf 14430036103)) (node (lf 1876131) (lf 1130531059885998102) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3408183) (lf 7305703376888051138596) (lf 1171471)) (node (lf 8781505959783715651726) (lf 1008901984982138926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 8855301941074556616748) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241481) (lf 1130533260654116912) (lf 15638241481) (lf 15638241481))) (node (node (lf 87421443301523) (lf 3195245) (lf 8560226095687728234544) (lf 87421443301523)) (node (lf 12819292311) (lf 1008923977362178134) (lf 12819292311) (lf 12819292311)) (node (lf 7852433429) (lf 9372026963314640552008) (lf 7852433429) (lf 7852433429)) (node (lf 62129722695729) (lf 1130538762238869612) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 999903581552459918) (lf 12885450816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 109962840309806) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1130533258238197772) (lf 1663131) (lf 1663131)) (node (lf 17114783959) (lf 7674737322161552801800) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 548875) (lf 2056427) (lf 9445840926023005159432) (lf 548875)) (node (lf 1400995) (lf 16107044931) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 117659958689846) (lf 17248559295) (lf 17248559295)) (node (lf 8523620447) (lf 1044920335231418382) (lf 8523620447) (lf 8523620447))) (node (node (lf 4899020807) (lf 3326221) (lf 9076680871163843870740) (lf 4899020807)) (node (lf 103915728511141) (lf 864777994370547742) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047094345) (lf 7822338305145354944536) (lf 7047094345) (lf 7047094345)) (node (lf 7852564549) (lf 936838892849070116) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3293509) (lf 8560226089090658467876) (lf 12013723795)) (node (lf 131953275027628) (lf 900825483422752832) (lf 131953275027628) (lf 131953275027628)) (node (lf 16040681615) (lf 8855337970971087274030) (lf 16040681615) (lf 16040681615)) (node (lf 132507057873069) (lf 1098986071620747332) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253401) (lf 3252619) (lf 9445777908613570691140) (lf 1253401)) (node (lf 499739) (lf 116558433779736) (lf 499739) (lf 499739)) (node (lf 7986667543) (lf 698140414741495816) (lf 7986667543) (lf 7986667543)) (node (lf 132507191877809) (lf 6124985639985762959368) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335443) (lf 9445881521099734106334) (lf 7674638245168773726220) (lf 1335443)) (node (lf 3691307015) (lf 864774695835664408) (lf 3691307015) (lf 3691307015)) (node (lf 97926090784102505085681668) (lf 139651399532616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 794719) (lf 882790749048438804) (lf 794719) (lf 794719))) (node (node (lf 5033287691) (lf 3490077) (lf 7305658333195195957270) (lf 5033287691)) (node (lf 26941189349391) (lf 810742501865848876) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560226109437932765320) (lf 8855148809891132719132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986815079) (lf 882796796832153638) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108525670547) (lf 3375445) (lf 7674638259462424887334) (lf 117108525670547)) (node (lf 11363464594523139899412) (lf 954873077803057187) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1513271052884082760) (lf 7527136373262611120182) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175194347) (lf 1130538759688732742) (lf 16175194347) (lf 16175194347))) (node (node (lf 237595) (lf 3408255) (lf 8781713142954398154832) (lf 237595)) (node (lf 2056371) (lf 131951865233436) (lf 2056371) (lf 2056371)) (node (lf 5839069209) (lf 1130533257969762312) (lf 5839069209) (lf 5839069209)) (node (lf 9445818463007429755056) (lf 6493992579054663139336) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 11074084997) (lf 17249067233) (lf 9076536752677232869390) (lf 11074084997)) (node (lf 3288637449) (lf 1143997876692082712) (lf 3288637449) (lf 3288637449)) (node (lf 1630279) (lf 6346382606463792283672) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 738675561106538518) (lf 876645) (lf 876645))) (node (node (lf 112710479093899) (lf 3391789) (lf 9445777883324803252246) (lf 112710479093899)) (node (lf 97318524477583) (lf 1080958479508570156) (lf 97318524477583) (lf 97318524477583)) (node (lf 59929625468997) (lf 7379562407478526738462) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781959) (lf 1153012772662198299) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 9076861025044543668262) (lf 7822230220957885309060)) (node (lf 65424633258023) (lf 1080976071694614604) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430150867) (lf 8855446067257749012544) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 1099005862830047336) (lf 1974385) (lf 1974385))) (node (node (lf 990878240020267148) (lf 11544059948) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 100067101294636) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 1130494775330652172) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 8560081958509419560968) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 6493992585651732906004) (lf 4764852231)) (node (lf 59926403964965) (lf 1008895937198424092) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 7084333434206809341976) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 1098963531296833558) (lf 1892515) (lf 1892515))) (node (node (lf 1215997190170861578) (lf 3359035) (lf 9002803831672416895012) (lf 1215997190170861578)) (node (lf 3288719405) (lf 864790095440904244) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 7822338316140471222316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 1130537658700693552) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171548823) (lf 3342701) (lf 9445669811227397324848) (lf 118208171548823)) (node (lf 16577388695) (lf 1144031966183538774) (lf 16577388695) (lf 16577388695)) (node (lf 134704470319301) (lf 8265105227498765598796) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926084153425) (lf 1130537662861443182) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 6509813789) (lf 13423370312) (lf 6509813789) (lf 6509813789)) (node (lf 8523341855) (lf 123156980039726) (lf 8523341855) (lf 8523341855)) (node (lf 794717) (lf 1130537656284774412) (lf 794717) (lf 794717)) (node (lf 16577650871) (lf 9002902895471056437256) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1106053) (lf 1711438234930348092) (lf 7231790286609372577804) (lf 1106053)) (node (lf 3557072901) (lf 17047249022) (lf 3557072901) (lf 3557072901)) (node (lf 1153027620231151792) (lf 109964048269376) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8523603999) (lf 1071941932995690510) (lf 8523603999) (lf 8523603999))) (node (node (lf 110511187370117) (lf 3260687) (lf 9445795896623801139220) (lf 110511187370117)) (node (lf 130304812916909) (lf 954852741804097566) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614661) (lf 7896161310237346398232) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 1130533259848810532) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190509587) (lf 3227975) (lf 9076734923155465437220) (lf 46731190509587)) (node (lf 3691421747) (lf 954868679756505152) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159878) (lf 7896161322331974303790) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507057627309) (lf 1153029265336860699) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 204823) (lf 3449251) (lf 9445840959008353992772) (lf 204823)) (node (lf 11584834534455200006170) (lf 139648178307096) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135804116066455) (lf 1130494775062216712) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419347153) (lf 8559955857719852957704) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 872488965) (lf 9408965512754617893054) (lf 9445777877827245113356) (lf 872488965)) (node (lf 127005875364007) (lf 918817891968114712) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 131955086458956) (lf 117111747322053) (lf 117111747322053)) (node (lf 794705) (lf 936833944576983060) (lf 794705) (lf 794705))) (node (node (lf 13624270987) (lf 3178785) (lf 8707655918795945803798) (lf 13624270987)) (node (lf 61026184060943) (lf 864785697394393132) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 7379508363183486566428) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 936839992360697894) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108525703317) (lf 3424599) (lf 7305793449980110340134) (lf 117108525703317)) (node (lf 12148170901) (lf 963880282359513160) (lf 12148170901) (lf 12148170901)) (node (lf 15101206733) (lf 7896161326730020814902) (lf 15101206733) (lf 15101206733)) (node (lf 132507192058031) (lf 1062963871671484496) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302683) (lf 3539327) (lf 9076861061328427384936) (lf 1302683)) (node (lf 9224227824150015983770) (lf 98966650126366) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510157849) (lf 1130537656016338952) (lf 6510157849) (lf 6510157849)) (node (lf 16577880243) (lf 9002749773083725561864) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221601413) (lf 141304358772929) (lf 9445525677347623534606) (lf 13221601413)) (node (lf 1400875) (lf 878296495806578716) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 7379400274593406222360) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 942183) (lf 1130500273559961622) (lf 942183) (lf 942183))) (node (node (lf 112711552835717) (lf 3457327) (lf 7305658340891777351716) (lf 112711552835717)) (node (lf 96218744414351) (lf 1144008871808360492) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 8265105202209998159902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 1130511270421233712) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 3260771) (lf 7305793455477668479024) (lf 47830836387863)) (node (lf 11437512784544503578662) (lf 963886874261880867) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134419) (lf 8265060189303468556360) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202601) (lf 1153049058358591592) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1302559) (lf 13087653934) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 116559775957036) (lf 12685058205) (lf 12685058205)) (node (lf 1827027) (lf 1130511268005314572) (lf 1827027) (lf 1827027)) (node (lf 13798732086116386390102) (lf 7305793433487435923464) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 8560027921910960783380) (lf 9597689991)) (node (lf 59926672416781) (lf 1144000075715338268) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416071) (lf 7379508360984463310872) (lf 5436416071) (lf 5436416071)) (node (lf 1990851) (lf 1153006726825377814) (lf 1990851) (lf 1990851))) (node (node (lf 11745222795) (lf 3506491) (lf 7674728330355460833316) (lf 11745222795)) (node (lf 7583703087) (lf 963869282075697204) (lf 7583703087) (lf 7583703087)) (node (lf 8707854107422429315212) (lf 9371864818334892130348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1153018272033013808) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532435) (lf 3375473) (lf 9445804919216218685488) (lf 118208171532435)) (node (lf 12282405017) (lf 1144037463741677664) (lf 12282405017) (lf 12282405017)) (node (lf 134704470204565) (lf 8855401042256591503444) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225898279995991999184944) (lf 1108019659154571380) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 4362313753) (lf 13691805772) (lf 4362313753) (lf 4362313753)) (node (lf 17114341567) (lf 105565196386356) (lf 17114341567) (lf 17114341567)) (node (lf 6241820701) (lf 698139315632504846) (lf 6241820701) (lf 6241820701)) (node (lf 16577896681) (lf 8707800026287440527368) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1597573) (lf 70927023792239) (lf 6125057699778824273932) (lf 1597573)) (node (lf 125905692565637) (lf 774708756306296856) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 123158187999296) (lf 680003) (lf 680003)) (node (lf 15101321375) (lf 1130485979774369812) (lf 15101321375) (lf 15101321375))) (node (node (lf 900803497552822404) (lf 3195157) (lf 7231862349700968775702) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 963857187447791646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 8855401009271242670104) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 1107975676205760539) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801187861) (lf 3375437) (lf 9003056033251550101540) (lf 46732801187861)) (node (lf 16308936883) (lf 1080969474624847936) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065127054) (lf 7527172400960118521908) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1080994218401956012) (lf 1044943975603830854) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1677893641) (lf 3391869) (lf 8707908146763358076998) (lf 1677893641)) (node (lf 1548443) (lf 98966515908636) (lf 1548443) (lf 1548443)) (node (lf 1108003719927611542) (lf 1130511267736879112) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419314353) (lf 6124994647185017716744) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1409392645) (lf 8658083905) (lf 6051207674188580175886) (lf 1409392645)) (node (lf 1035927981061849222) (lf 963853888912908312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 131955623329876) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345474257) (lf 1062934734143586324) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42333143932939) (lf 3227941) (lf 8707745990788493377558) (lf 42333143932939)) (node (lf 61026049777679) (lf 918828892922937388) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925323) (lf 7896107269240841109532) (lf 1925323) (lf 1925323)) (node (lf 6912794663) (lf 1062940781927301158) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626117) (lf 3293529) (lf 8560181054193896308774) (lf 99516339626117)) (node (lf 16443220149) (lf 1080973869248479267) (lf 16443220149) (lf 16443220149)) (node (lf 16175079633) (lf 7822320312737077985344) (lf 16175079633) (lf 16175079633)) (node (lf 17114718443) (lf 1130537660848177232) (lf 17114718443) (lf 17114718443))) (node (node (lf 1946329101) (lf 13087473688) (lf 9076897092324469669996) (lf 1946329101)) (node (lf 4362575901) (lf 112160789856286) (lf 4362575901) (lf 4362575901)) (node (lf 1549291054145536024) (lf 1153059502443986952) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 7852433461) (lf 8560036922513145774088) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 7231862348606289805445) (lf 141303419248833) (lf 9445804900524521013262) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 864780749122306076) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 6420178589958019465240) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 1130512368188047382) (lf 1892581) (lf 1892581))) (node (node (lf 918828891447050372) (lf 3391797) (lf 9002758795676143108132) (lf 918828891447050372)) (node (lf 131403384938639) (lf 864786796906020910) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 7822230229749414133804) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 1130517867491098672) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 47832447049751) (lf 3228009) (lf 9445615768031868780592) (lf 47832447049751)) (node (lf 12282388647) (lf 1008922877850550356) (lf 12282388647) (lf 12282388647)) (node (lf 5704933445) (lf 8265096218100487585864) (lf 5704933445) (lf 5704933445)) (node (lf 70926084202545) (lf 1130534364192292972) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 105014031999119) (lf 12214362166) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 139649520484396) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 1130517865075179532) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 8781532959386884407304) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10134610055) (lf 3178761) (lf 9445471637450629873684) (lf 10134610055)) (node (lf 90673421184014633310388236) (lf 878296495940796446) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4899528713) (lf 7527136356769936703512) (lf 4899528713) (lf 4899528713)) (node (lf 1876069) (lf 792723697592205339) (lf 1876069) (lf 1876069))) (node (node (lf 11745353871) (lf 3408193) (lf 9002893903664964468772) (lf 11745353871)) (node (lf 62126769446957) (lf 1144013269854871604) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027415695) (lf 9372026947921477763116) (lf 14027415695) (lf 14027415695)) (node (lf 7315742797) (lf 936856485035114564) (lf 7315742797) (lf 7315742797))) (node (node (lf 118209782210711) (lf 3178869) (lf 8560181070686570725444) (lf 118209782210711)) (node (lf 1499289) (lf 86871619387416) (lf 1499289) (lf 1499289)) (node (lf 1098995421161226388) (lf 9371954913417183887446) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419363565) (lf 1153059509825962102) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1297089471254331416) (lf 14362001443) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819226783) (lf 117659824472116) (lf 12819226783) (lf 12819226783)) (node (lf 15101305045) (lf 1130494775464869902) (lf 15101305045) (lf 15101305045)) (node (lf 2023657) (lf 8781695088973470040072) (lf 2023657) (lf 2023657)))))) (node (node (node (node (node (lf 286725) (lf 140753999134952) (lf 9076861008551869251592) (lf 286725)) (node (lf 417827) (lf 15033172035) (lf 417827) (lf 417827)) (node (lf 8657575985) (lf 109963377180726) (lf 8657575985) (lf 8657575985)) (node (lf 14832738461) (lf 891797947900542990) (lf 14832738461) (lf 14832738461))) (node (node (lf 13356032135) (lf 3178765) (lf 9445525680646158417940) (lf 13356032135)) (node (lf 97318390292621) (lf 819744752982736926) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 9371810764144247308312) (lf 7047028805) (lf 7047028805)) (node (lf 7852630117) (lf 891802896575283236) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 3195205) (lf 8707755005684329529380) (lf 10134659219)) (node (lf 132504104607919) (lf 1008906383028650038) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040730767) (lf 8855301942174068244526) (lf 16040730767) (lf 16040730767)) (node (lf 7315497005) (lf 1130533261996294212) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026202252887867526) (lf 3342709) (lf 9445669822222513602628) (lf 7896026202252887867526)) (node (lf 105565331554456) (lf 105563317338136) (lf 105565331554456) (lf 105565331554456)) (node (lf 6376054807) (lf 698136016694919176) (lf 6376054807) (lf 6376054807)) (node (lf 132507192074417) (lf 6124958618387998687240) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1204363) (lf 14093889002892771967038) (lf 8560027917512914272268) (lf 1204363)) (node (lf 8412526040113556504708) (lf 819744752580083736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 117661166649416) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 792718756500865044) (lf 1826975) (lf 1826975))) (node (node (lf 2885787659) (lf 3326231) (lf 9002749780780306956310) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 1144001175226966046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 6346391615862070296604) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 1153059504323035172) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516071190675) (lf 3244369) (lf 9445795905419894161444) (lf 99516071190675)) (node (lf 29140480991253) (lf 918844286085726280) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 8855392017465150701620) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995246) (lf 1130534361642156102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10268876937) (lf 3539325) (lf 9445840960107865620550) (lf 10268876937)) (node (lf 2056383) (lf 116558702215196) (lf 2056383) (lf 2056383)) (node (lf 5839167513) (lf 1044920334828765192) (lf 5839167513) (lf 5839167513)) (node (lf 8892402629997261095088) (lf 8559964864919107715080) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4630814725) (lf 8657969217) (lf 7674584203072756809742) (lf 4630814725)) (node (lf 3288653833) (lf 1080953530968047640) (lf 3288653833) (lf 3288653833)) (node (lf 8412634141899923931268) (lf 131956428636256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589668560) (lf 1130537656821645332) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9887797121270128132100) (lf 3326247) (lf 9445669796933746163734) (lf 9887797121270128132100)) (node (lf 91277957943850287122137102) (lf 963864884029186092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928820162629) (lf 9371729702649489375262) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 1130537658029604902) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822122132367603810436) (lf 3473755) (lf 9076843010646034153510) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 954875276826345507) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898653896) (lf 7896161332227578953792) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040911023) (lf 1130533264412213352) (lf 16040911023) (lf 16040911023))) (node (node (lf 103914386137229) (lf 10940039198) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 139648580960286) (lf 4094009373) (lf 4094009373)) (node (lf 680011) (lf 738667307118845964) (lf 680011) (lf 680011)) (node (lf 16443547829) (lf 7231916385199915925512) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 9002686729286012026900) (lf 4764803079)) (node (lf 1417261) (lf 954870333855924252) (lf 1417261) (lf 1417261)) (node (lf 15503777927) (lf 8855148807692109463576) (lf 15503777927) (lf 15503777927)) (node (lf 1925351) (lf 1062934734277804054) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879698046982) (lf 3424567) (lf 7674638258362913259556) (lf 9961448981879698046982)) (node (lf 8781505959783715618958) (lf 1144009973803499566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 9371810775139363586092) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145161) (lf 1071953478740197424) (lf 16175145161) (lf 16175145161))) (node (node (lf 118207768879251) (lf 3244397) (lf 8707800048277673082928) (lf 118207768879251)) (node (lf 16577454263) (lf 1080981569252753494) (lf 16577454263) (lf 16577454263)) (node (lf 51132995510293) (lf 8265096220299510841420) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926084186193) (lf 1153051257381847148) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 8191210140077751713934) (lf 13087801408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 112161863598126) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956932425629850) (lf 1071941932861472780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783927) (lf 8560181037701221892104) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 286739) (lf 8658002029) (lf 6051171644292049518604) (lf 286739)) (node (lf 1466531) (lf 16107724912) (lf 1466531) (lf 1466531)) (node (lf 12953559217) (lf 123157516910646) (lf 12953559217) (lf 12953559217)) (node (lf 6510338079) (lf 1130531059349127182) (lf 6510338079) (lf 6510338079))) (node (node (lf 4899151881) (lf 3162383) (lf 8707908119275567382548) (lf 4899151881)) (node (lf 97318390243469) (lf 900806791725080606) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416009) (lf 8265060162915189489688) (lf 5436416009) (lf 5436416009)) (node (lf 7852564517) (lf 1044925283906158628) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161207443) (lf 3342661) (lf 8707800041680603316260) (lf 14161207443)) (node (lf 1080969475564880044) (lf 918839888039215168) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14966907023) (lf 9371846805035894243374) (lf 14966907023) (lf 14966907023)) (node (lf 130307900154029) (lf 1130537660042870852) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13745439023113) (lf 3277175) (lf 8781713136357328388164) (lf 13745439023113)) (node (lf 516147) (lf 117657945423896) (lf 516147) (lf 516147)) (node (lf 65426780905495) (lf 738675560167014408) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347177) (lf 6493920521460625080328) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1597587) (lf 9445881521099734106302) (lf 8560081960708442816524) (lf 1597587)) (node (lf 30239724199943) (lf 900809545872900120) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338129) (lf 1130511268542185492) (lf 6510338129) (lf 6510338129))) (node (node (lf 9597722763) (lf 3522845) (lf 8560036930209727168534) (lf 9597722763)) (node (lf 61026184060971) (lf 810742495423397932) (lf 61026184060971) (lf 61026184060971)) (node (lf 1044945627757707400) (lf 9371657643955939688476) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047274567) (lf 1130511269750145062) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136283283) (lf 3424597) (lf 8560081975002093977638) (lf 117110136283283)) (node (lf 11363716799950764785700) (lf 954873083104755784) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1513271053890756680) (lf 7822284278442500816950) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192090799) (lf 1153059506604736582) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253979) (lf 3441023) (lf 9076861048134287851600) (lf 253979)) (node (lf 1400987) (lf 139648446742556) (lf 1400987) (lf 1400987)) (node (lf 6510256201) (lf 1071941932593037320) (lf 6510256201) (lf 6510256201)) (node (lf 7986913395) (lf 7305649318299359805448) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221568645) (lf 17249067201) (lf 9445471634152094990350) (lf 13221568645)) (node (lf 7046832165) (lf 878288799225069596) (lf 7046832165) (lf 7046832165)) (node (lf 12027664485213765386246) (lf 6420169582758764707864) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 942181) (lf 747682760361295894) (lf 942181) (lf 942181))) (node (node (lf 112711552835723) (lf 3440941) (lf 9076861016248450646038) (lf 112711552835723)) (node (lf 131403519221927) (lf 1080958476085649452) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 7896107270340352737310) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1153012774474874918) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3162467) (lf 9445795906519405789222) (lf 1237015)) (node (lf 34638307581975) (lf 1080976073842098252) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309199059) (lf 9371954901322555981888) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 1130537662458789992) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 990895282651873428) (lf 11543273516) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 792718755963994124) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 8707655911099364409352) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2617434119) (lf 3293443) (lf 7231862348601457147924) (lf 2617434119)) (node (lf 59926403964941) (lf 1080953531236483100) (lf 59926403964941) (lf 59926403964941)) (node (lf 4899528773) (lf 7527055291976643887128) (lf 4899528773) (lf 4899528773)) (node (lf 1990891) (lf 1130537656955863062) (lf 1990891) (lf 1990891))) (node (node (lf 1215997190170861574) (lf 3391803) (lf 9076590807967389319204) (lf 1215997190170861574)) (node (lf 35737416622125) (lf 864790088998453300) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117504253868195217548) (lf 7896125292435443646508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 1107982275759226928) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879239) (lf 3162479) (lf 9003056039848619868208) (lf 118207768879239)) (node (lf 135801968418967) (lf 1080987066810892384) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 8855446073854818779212) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084153393) (lf 1108016360619688046) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 4362330137) (lf 13690830883) (lf 4362330137) (lf 4362330137)) (node (lf 12953575607) (lf 131953073193006) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 1107970729880502284) (lf 6510321693) (lf 6510321693)) (node (lf 140204310192311) (lf 9076689871766028861448) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1138821) (lf 1711438234393477180) (lf 8707529812508821061644) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 734172511369134104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 112163071557696) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 1130534357884059662) (lf 15101321431) (lf 15101321431))) (node (node (lf 83572078723204) (lf 3326223) (lf 9445804903823055896596) (lf 83572078723204)) (node (lf 130304007577741) (lf 954849988058832926) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 8265096191712208519192) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 1071946881670430756) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004497941) (lf 3260743) (lf 9445669804630327558180) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 963875879145463872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999913480043151502) (lf 8855392014166615818286) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1080994218402152652) (lf 1153029267149291588) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1677910025) (lf 3187075) (lf 8560226107782356140102) (lf 1677910025)) (node (lf 1564861) (lf 86871887822876) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951430) (lf 792718755695558664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419347121) (lf 8707529810309797806088) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1409359877) (lf 2105473) (lf 9076861010750892507148) (lf 1409359877)) (node (lf 819750800901554310) (lf 954852741401444376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840344261) (lf 139651667968076) (lf 125907840344261) (lf 125907840344261)) (node (lf 1056865) (lf 1130517865612050452) (lf 1056865) (lf 1056865))) (node (node (lf 7453250302387237781643) (lf 3277089) (lf 9002803823975835500566) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 864785690951942188) (lf 25841409253391) (lf 25841409253391)) (node (lf 7181279307) (lf 7379562406379015110684) (lf 7181279307) (lf 7181279307)) (node (lf 7449927719) (lf 1130517866820010022) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190661) (lf 3178841) (lf 8560172046994641551398) (lf 99516071190661)) (node (lf 16443154611) (lf 963880277192015939) (lf 16443154611) (lf 16443154611)) (node (lf 16174948557) (lf 8265096208204882935862) (lf 16174948557) (lf 16174948557)) (node (lf 17114734831) (lf 1130533262801600592) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269907) (lf 10200834072) (lf 9445831971600308535400) (lf 1269907)) (node (lf 1548349) (lf 100066161770526) (lf 1548349) (lf 1548349)) (node (lf 1549291054145634376) (lf 1107970729612066824) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16309182643) (lf 9445471630853560107016) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11074183301) (lf 17248952545) (lf 8707745986390446866446) (lf 11074183301)) (node (lf 3154485291) (lf 783715955829489692) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 7526974227183351070744) (lf 14430052551) (lf 14430052551)) (node (lf 843811) (lf 882790749182656534) (lf 843811) (lf 843811))) (node (node (lf 112711552966797) (lf 3244337) (lf 7674593222366639472676) (lf 112711552966797)) (node (lf 131403384971431) (lf 1144021519279570988) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 9372026940224896368670) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584161865) (lf 891809493645049904) (lf 7584161865) (lf 7584161865))) (node (node (lf 47832447000599) (lf 3309923) (lf 7674728336952530599984) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 963886874261880899) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16309182611) (lf 8855355999663247949896) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 1153059508886437992) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563215) (lf 12080930868) (lf 2080563215) (lf 2080563215)) (node (lf 12684992669) (lf 117659287601196) (lf 12684992669) (lf 12684992669)) (node (lf 1827019) (lf 891797947766325260) (lf 1827019) (lf 1827019)) (node (lf 13798732086116386390070) (lf 7674728314962298044424) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 8707601874500905631764) (lf 10134560903)) (node (lf 59926403915789) (lf 1144021518205829148) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 7527082313574408159256) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 1153059503383511062) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911367) (lf 3522875) (lf 8560172045895129923620) (lf 96217938911367)) (node (lf 62126769446959) (lf 1008905283517022260) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898083468) (lf 7896161321232462676012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 1153059505128341552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782145171) (lf 3408241) (lf 9445831940813982957616) (lf 118209782145171)) (node (lf 1499317) (lf 1144046257687216240) (lf 1499317) (lf 1499317)) (node (lf 1098999269653364932) (lf 9371909876321398472788) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111225898279995991998988336) (lf 1153055653616320539) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 6509797401) (lf 14228414548) (lf 6509797401) (lf 6509797401)) (node (lf 12819292335) (lf 109963242962996) (lf 12819292335) (lf 12819292335)) (node (lf 761933) (lf 698140415144149006) (lf 761933) (lf 761933)) (node (lf 2023669) (lf 8781587002582412951560) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 1138823) (lf 69826975227999) (lf 6493992581253686394892) (lf 1138823)) (node (lf 810742502000967812) (lf 774702703288090648) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 131954281152576) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 738675560972320788) (lf 1827031) (lf 1827031))) (node (node (lf 109961364447366) (lf 3277077) (lf 7305649325995941199894) (lf 109961364447366)) (node (lf 8707709976289488486564) (lf 1008895937332641822) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 9371909843336049639448) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 1107975678689460260) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980732527781374738436) (lf 3457357) (lf 9076843009546522525732) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 1144019869408149568) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 7822320306140008218676) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1067481769849749676) (lf 1130531063107223622) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 204809) (lf 3416479) (lf 8781695123058330501190) (lf 204809)) (node (lf 2056381) (lf 100066027552796) (lf 2056381) (lf 2056381)) (node (lf 1108007568553853078) (lf 891797947497889800) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132506789224625) (lf 6493929528659879837704) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2483134469) (lf 70927023743073) (lf 6125057700878335901710) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 963877532842246168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 139652204838996) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942032) (lf 1130533258775068692) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143932933) (lf 3326245) (lf 9445615753738217619478) (lf 42333143932933)) (node (lf 91276186993368266130636814) (lf 918841537910636588) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663115) (lf 8265042150715703230492) (lf 1663115) (lf 1663115)) (node (lf 16040927463) (lf 1130533259983028262) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670533) (lf 3342681) (lf 8707755006783841157158) (lf 117108525670533)) (node (lf 12148056213) (lf 1080973869248479299) (lf 12148056213) (lf 12148056213)) (node (lf 123709085556937) (lf 8855337980866691924032) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773485231) (lf 1107999867945271376) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4093878293) (lf 10940022812) (lf 9445840980998586548332) (lf 4093878293)) (node (lf 532541) (lf 116558836432926) (lf 532541) (lf 532541)) (node (lf 1549291054011318296) (lf 1130481581190922252) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 13724904574675183108148) (lf 8707610875103090622472) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1105927) (lf 1157564758318907584) (lf 6051207677487115059220) (lf 1105927)) (node (lf 15772000427) (lf 900809546141335580) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 6641539518842936737816) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 936833944711200790) (lf 1925349) (lf 1925349))) (node (node (lf 918828892453707914) (lf 3424565) (lf 9076545771971115532324) (lf 918828892453707914)) (node (lf 7010555477762724118670) (lf 878307492130979886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 7896017206044386557996) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 1044931880975925296) (lf 15638257865) (lf 15638257865))) (node (node (lf 84022336846697872777953286) (lf 3260777) (lf 8560181059691454447664) (lf 84022336846697872777953286)) (node (lf 12282388631) (lf 1080980466318344259) (lf 12282388631) (lf 12282388631)) (node (lf 46734814781461) (lf 8855392028460266979400) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856716849) (lf 1099008061853302892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 855771350710796430) (lf 13087719478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 98967723868206) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 1044920335097200652) (lf 2056403) (lf 2056403)) (node (lf 16577880279) (lf 9002893888271801679880) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208351879) (lf 3211529) (lf 6494001592850987663380) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 783715955963707422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 7822284261949826400280) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 792723704772952100) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 3473729) (lf 9076680879959936892964) (lf 783713206178758790)) (node (lf 7583834161) (lf 864791194952532022) (lf 7583834161) (lf 7583834161)) (node (lf 14966988999) (lf 7084369475098456277038) (lf 14966988999) (lf 14966988999)) (node (lf 7584194637) (lf 1130517868833275972) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782145159) (lf 3195253) (lf 8707755023276515573828) (lf 118209782145159)) (node (lf 12953493657) (lf 94568200896536) (lf 12953493657) (lf 12953493657)) (node (lf 9003002017000365523092) (lf 9372026976508780085344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 5460866824533992112136) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1297089473536049176) (lf 14362632278) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17114325167) (lf 123157382692916) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 792718756098211854) (lf 15101305037) (lf 15101305037)) (node (lf 17248985321) (lf 9076842994153359736840) (lf 17248985321) (lf 17248985321)))))))
set_option maxRecDepth 524288 in
private def p40473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cd6027809aa667002c07453318ac610c28ebc41f23ad4cbe20c845302c24cb698f89169917065c2c58c8aa6571ae42c78452a6531b3403d8468a64f0124972532580d2075c0b05323931a224a990c019002a060298fc97311494c763f287e703094c6e30f84570b2d4c662fe93178c2e190290cc08724314c560b686230b354c4e09a86050af54c4629e86190c894c3e32d87d512a226644c5530d8c4a1cdc416522987fe48a266cc3bf079233620c4c049012e007c06e4185831200840c245718fce15c23ebc6ad0d021ebc36c8959132e26243eb530b8412014c10f53098972145a983c10702894c162a288570c8d4c0e2fe86408e43009c06691e08e3b1c8432f871ca60309fc97fc9a311a325ec46842278d4a089a97ec56f0bcd4bee377874aa5f302bc06c41e5873a0e5c30e81e486cf03cc018436186ce0d841da52f78e46145297ac70112ed4bce0838182a5e3197432f874aa5df216c32352ed8bb2145a8ead1d505894b8e0da928703c5233697188cca5d7041c0a552e9815e03fa973c61f0bcd4b9605780dca5c7267c4d651f7836a47dc2f352d5825a4b52970c20b047f1b3c11f46498b96192296fc6190c8219262e7851483c7189c0f146478c92172c32352dd8c024a2a96dc9b511ef0e5448188f6a5b30d5c96bc9af11cf265447352d58c0a470a969c29f054e097406d52d190ae21343a5922b87fa48aa0e8c1b303a14b3e30e8640a59b02bc06d52cb837206cc06d52c98a9e1ee24bfc913133225fa963c20d04ba00c2962cb7d16f607b45c8486390c6244422852c3804619ea960c6bd08a3106422852bf883201cc229498392e6260a95ec20b0d9619ea95dc6190a2d4ae6365807904754ade03a9288a56b266443f48d7931a235a959d2a112454ac6488899710f94abe12d82dea55b2684497c995125d4aae0278448a553307c5d681eb17891ece33d880b0f66179a953c05908914a961ee8408a5470efc409442f882e10ba950c997122131760f68c5ca53f174c2f284ee996f32dc65581ef18a94a765be81eb170d4a6e03a929980f6145a94bcb8f170a05745be529580fe4a42949c3c510254a4604385168f63202c3d8528f882e1a0c241842e992f066c2b18c96a51b12e4277528b8c3219023d8c7b10bcd4a2612d80b301fd4a1e083814681c718a4200883281bf037c00b80e2a3b30fe48ec52858c0610d42774d7f901218843f788309a9b0f2438388168b8306d40f144d98c36353226ac4d50b8213626a7c5f70dfe25da6a6c80910aa328e1fa88329943328441c8ca29907320c6a788391a99320e423883d1afd05366508847190505260a4801902994a0e104804d0d460d0411240a18142005404f528180ee027a93fc0590889219e281859890cb004c4338864a49300240009248a4fb0ffc41a527b8d2e110a93cc6990dd149de9238882a4eb082c11d526f841649ba939c2cd24e3082c368823aa4df0da411e457187f620ba2b6c56d0ae2179a936c6c5047949ae10586c504750c8619083b4a4d3108424d86c308d1499e02c814a90db21b449d85baa4cb041c0c34835901220d2931c20b046d497620f925ca4c3107c104805b0061497e2a685e6a4bb112c2998448a4b7156c2dd44e58d3a139422152598d3a13942254e178c06179a44ec999113925be4cb896e90e321c44c244ff89f213fc2c985e69c2b385c70a85e6a4af1a9402d8446a4ab252c48652538f3e0c4245dc939133222ea928c5830b75493e2b18c88917f04241da487590ea22fa926c93f023e228643a88a0a49700c405bc1b9016d0b2616582c9076949262dd920d0861491e4b9893aa48b1b2436882e0a48717fc25c853509dd4906281850105c948fe367823ca47b082c11f523b820e060291cc53f0c8122b630088aca46f03f4172523587ae073a919c13f025a00c2918c129027200c2917cedb0a063b5a0e7c605039d48b63018578a457189c0da80fd03c9484e0d99212a453202431287491065489e10586d1047d4896484888b931a222a911c605026a1602908c1b324214886485921f92e6227a4b3c98d12cd48763ca87970f1e459290dc999120d4866368823ca42f259c4c68908a42b267c46652138c0e48461e881d0a41f0f3c8fe520d920e266449c51c58c0e4712905c8df132a22aa8e3c65b238e2412417c809105d4826483899912b5481e17b8be492eb25d43bb520591be26544d049a984b60b824bac9a9135625d24bcc1430882160243bc87712f147be1e391eea40747244cd520181a607428ffc20d041e0ed28fec25b054547a68f48c2aa3bb0f6c8ee51fba3ce10228fcc0f703c947de08781e291bb267c46e51f5884610942f351f381aa086415251f18e0209fa8f7c5fb0e02205a8f6c31923d7096c1e983b4a3d30bf45e851e7933a23f28f2c3d50266470a8f1cb8903ea2e8a8f0c1d1039a0f540a551df858a0e4c1ab51dd862a0d5a8edc5fb102947660da816b03c5475e35084489183265c4604901936a102443dc87b1201253e431894f0cb5475641391d3936223564bd88d491a726ac46951d1820e00c28e7c1b503c947362a6857a92ef1ddc40b8977133b267c4ce48b1935622c28e5c9b31167253445951c9935626a28e3c997129d47160d980d7115b0f5c0e8487990f222b20e7c1b3026a073a8e1c1b3039d470637b83af0bcd) (ReplayFast.packedGroup 6 0x447d8807b273d004628e90e7221a1ff488a809f06a21aec037880322261ebc2c687d9132623e445393c30d8616042358489032e43d40b1869700221ba43c387932222443c343800e9187040c0c881628a3b027c037910d0ffa445435d820306a2200c88987af0b1a1f644c78973118608cc9ac93c288931084042859508d1027e88693c30d86160423590d70416021c11e84491f620df404f4449a21a4f0c3618087041608f41b5858108d61084234861f24de166c24485cd0bba15342a990f50d2e112493d867b0dd2015428e53cd8c0615ea9e5c00b01d5262e02c8449088e15cc9e449518fda4eba007c6b30dda1f644c58993133223e44a888a70cb6003c0b153c3a21a440c20c93cb00be4f347d8807700f2428486b86bd0ffa200c88a91130b160d449e153cf8f0e1ba29e1c7af0fb24f0c4c753cda20611f42c04965933225929e5d1030b0211bc87a846b08fa4cd47d853c98972179a28ec70b09e5146628c85d70a394f1e34685690f7d4f160ea8182a78725cc48b8454a78303ac447c997111d25c64c68970a6ef09d434484cf26fd4d6e0eb80ee91db26ac47683948b0344342c0805f26ee021c042807b21ae42847d887fd10064454889819706a21aec2c687af0fb2263c4c9897311f2220c453935a800b001404853bf901e443a9bbc58100be4434881937700ee01e485090d70d7a1ff440191152226162c9a487af06a24daa9cac19527294ef61fa885308294eee08181910ac601140905377a21a440c7d888050ffa445c88a935f0b1224444cb893726ed4ee60ce85650b754ede1e98346a76b4e349a552a7a54e02429d9c69327631bbc3bd871aa667192c22852a7910a23e448d844f8832113a936d33302bd357691093968b034a9c7d8910d0b021084361849f08d2160c30f88050ffa200c88b911522261ebc6ae81a5269e027486b804f009649b435d90f520e624344838563129626644c8893927561f526aed1172142166c2e6854d0c7e357404e804f009643d48398563032232226aec1a720e6159431b8d5ca75f082c90c53ad834202722c0d2a71f62443488188050ffa200c88b911522261ae42c487af0b0242840d2934f21ae01cc9a48913123224444cc894b132e241c4c889370faa49b404e84a521ea15849d5c83b0b6d49b6019804f255643d22c0c6b9083201c49958919129626443ec834906a2435c105926c8afb15f42e68580927b158c02285bb127224f44cc894b120e2644218864f0fb124fe49f90732753012c04b53a783be075c63153a5879e0a729d1c1d7178124fe081856302c616ec45388f9127d4e86025809ca73f012c04d4ccfa1423a3482381df03ae333a9cec7ed0b394e6e0cd9072a7274e4c48a5399a6824aaa9cbc0410206158c0de811ea72b01b420c858b03ae114c997891500164e4e4c6889301cd4e4620f8448a71f11449c6c0eb264624529c5c60503994e262ee85d70b2d4d76483899900e64d729c3c0450ac6040c2188163120a4e164cb88a2a6d724649b587d886770aa4393433586760cd41da53838972146a9c0c9070ac6266449c85bea6ff1bb438451c78dda471a0f1c1e325d14df6166926aa6f719ac3368030a6f310843498055092e13a4223537389ce13742f3534da2224d2e35a8450a54f44349a6864b0c9e19f43fe911526f2443c4028803254e445c88990d70d1a019487a934b0d861afc88191112692162440e9372a697091c873879300ca1ba424b91032692162448c8911122a252c4cb898d132221f444987d90faa0d2411583511036207485091110dde4d2a9bcc6871006444a9bbc19f26eb18dc2de537392324dac3ea53638fba19ea9afc06726914d36886934d0d261ff44019113254e435c032824721ce1e4c9b190f526be440c3619371892e1ba29afd34d0ffa445434992a721ae1aec032880322261ebc4029117269216249af89190d7e252c888899126cf20743ea536380764d9c955535fa69a1a4c3fe92a721ae091c8738793222a1aec03282031006444c3d78805222e10649a485891226246448889151332252c4cb898d12a2264443e88930cb61f543ec86eb103620741a4822b06a24444850934b8e960b4c82380ef01d607540018091031a06749a552a79006444c88a820b0d8a08f4937834906fa42840cb935f220610849b190f5092e11a4953861f266e32229b1c19700c64d8a9afc1970d724d7a9b7c8f913254db64cc89510cb51f6e35c84192656163c48c87db26d7252c4c85369841608f2438c871121926264cb8988a6cf241c4cc887f26cb067c048536380764aac9b0d2b501214d369a6910ea6bf019c20c858b08a6244448b899712e621f4452935aa6bb244c960535b812200140b152a78ab64a9a9acc2b3056244442889046a6af1bbc38d535586d608f29a9c417007610c2932c1a324c94d36402880326994a9e2b0856521ea4a9c83952b5a56a241a9a8c03b25554d3e362926ea69b445c4079112a69748ec839534988321ae42c48452a68f0b3c93553438ec24d0c2099116a68b100431485c0a687080c3a687610622445c154823306a21fec88a428785260a1c1da5341a436244a99ec919267a1b62431c86312094cfe337874aa67b252c4b0533ba5422562955c4170d1a1584218459f88421264955459d8b3a17542cf533989324cd299bc54d0b35)) (q (ReplayFast.packedGroup 6 0x227c119806b208e025c1a7801901fa060a44fc46b0022001424c90f50d061ac48399343121a252c4b086d90e9a09248738457054e002403b82a90eaa00642c281868eab00149e88008869f11ac0088005093243d434186b120e64d0c486894b12c21b643a6824921ce0d3c2c2c37b06210d3e1538011000a002403b85632686241c4cc8939012e16ec00c93a68697115c1a48005001201dc9a682a78012069400242a180f2082c166823a83830a841cd82a68157173c28d4009a142065400890a1038201a482380ab000a082c03c807122061b4411d82cd21ce0b748888759122244542c686ad00120284235849921ea1a0c92486d90ac2257c88989731276445a004c0ab000a082c85081c100e2440c90c834900f2002448891150b1a069c8398d5d01360044356800508d6126449e90f4838342840ca90a1000a02ac48891150b1a082c3aa9219069201e40e093d508d6126449f90f4838302ac002820b0eaa48641a4807912224454850858d0022069c83993e3267243d2055d0a1032a001485080ab21ad06fe955920d0b7d02ae0df9073009602ac037875500f6025a0dfc06f0eaa0014055807b000a357404b40ab802201bc3aa800527ca126487a841708d6080c74581a7012a41cc08185632686011448689051216252c4cb897312c22184451889f00264e5c08f80a3204a06ec0e081bf01b202ac823834b221e0a5c12490e6869701bc3aa80110d620044002849921ea1a0c2358511222202b63a786d8815701bc0eb9325015a02ac0af85870b0a0d2c1a788f58b920e5447a8948a7cb00149f281a720e63574037875527cf01ec04d4d5d800a013c02493e721ea357481253e7800a0044019804f21ea4cc62439330a7cb028400253d58eaa4f54002807b00224e7c04e9073009e43d49f1c4170d06121c9c353d5884200142c1858d265244529a1c04526611d563aa939b27aa4284002804b00ee4d0a9f0c5cb27b3173c28b53d5832a1d528f6c3f723d923d64a688f4a6eb075c074423d80f2082c95c86cb05ae0b6c11e53438eaa47860c680969d1b1d6436c491180f2264a463c8f9118d1d563aa8005034e4dd4008910308f600143aa804b0d5e106436a8e8d27aa42842c58453123224444a58997118a258449b85bb0ab64f6487380a1012e12a401280210296051c1a1838122261a0436c874d26860c4c887829724b247829ecc24900214f56002875500964f4603b8096a78717342cb53a78b06061a9bad0d7000a01e49d48754847b08f49aac35d0769224e4c6889301d14cb607f830b25d20c440598797054922960de80c48eab1d5486b90732206001445290a1034a4cb2452c01108f61abc20c858b08a6244448b899712e624dc45285bb118615941a893d8a65b0044881847b20e6001436a8077265a44543fb91130aca4d549b7c04f012d4d56254857d19114cb6008847b0b124d244888997126e16ec2b29113222f20049ba9116932312e427948a786a2229a3eac1d508a24cb40af4755a0e6004488186af000a01e44c9911508f616249a489191222245c4a5899712e625844c88937114a16ec2b291130eaa0d241b488c321411d560028079132644541058011047a1b2c88893c30eaa207436c864f0fa94d360c38019012d48fe03c809a914f058c3ec936f114d0dc61058371247d3ec64328912800b3ec4002806726aa440a002c0111f62092c86b820b27a2439c7468005221a021c3689219214208ec1b182cd208e124c0cb934d274e077c0eb845718c14e9e9a68fb10022092c86b8005010e264c88a910d2142065c2c693d121ce082c368823b059a411c90c83631d1a4e9a9a6cfb10022092c86b8005046f082c1be9218800b3ec40cf801122061abc20c8fb108fe00142c18453122a26344498911132e21f412590d7046e020c03f859d208e0244667800319170aa4075423780223ec412590d704164f4487389930b3a0da49ea400580223ec4881847f0496435c10593d121ce00141b4808324ca08dc839934d006e244448a8997131a21f44498c8b031a0242645d3d121ce00447d8824b21ae020c1058369046e0b3482382a9030a0754077400580223ec4881847f0d5e106412590d72142322c03f9047032e162c2298911132e075c43e8005265d333e105836b0d9e08e2645d0a100223ec4881847f0496435c10593d121ce1b544c991150b1e12c4645837d046e0b2c1668ccea7bf189c9eec4b90a294f6e105823d04760d7416447218c0e1c824c9c20b13254cc620b868326614f6688a87f722254d6620c9358a5fb1ec42f3810f0ab115ce2b992fca7af15a4218c41708614f5693782370d960b3428c423f8106082c1b8823ea69b0b3c9a653d38d5e11429e8c01104a63ec2886c20b22194f0e4009116a78303d401853bfa78221f29acc58b08a54d5603293550416435a4a2c20b06d6486249ac5c9126a26544a2535580ca018c86b90a1221b0da490c4c978162179a4c9c6cf26a9160637885e68a3b1bbc38b409f8e9249f2008d10d0b0211ac9e188051006445c00890a1010a027c7d8939f034a41cc04e804f21ea15f43238637192d027e9e1858108d6443436188032226027c4029117091243d434b86e9048e439c3c993be8023443440191130ffa44543d7809f0d764f0c2c0846b00de16341a887d9132623e445388c320e6) (q (ReplayFast.packedGroup 6 0x2df2a02c6b10d7a441244bc8971255500e1fe81de8de71bcc050540183be0fe41fe9262a7ff0f448e153fd87e6077a9fac04525554fa640290aaa7b31624854537d88a6266648b92470b791bce379899927d200129a5c3f903bd4d0628d84b9265302c406d4cd586360442379c6f300f632ae024809a93330014655800513324f6403d8995265126660d38cd50de6012400289990d2e4e442238603258243d6401857a99ab1bcc024934b000a01ec87a8995265e11a49c3865d088e137428d861926fa075c246911f0c6a163466a4d318c0e0732668c64b085d1bce379934b000a32ac668900f208640f4698904500e2162c9a09049000a32ac9fa534180821abc986934108a54fee2bc85dd09dd4fbe2b18d5299a3001466886f319564fba431c6af10c533460028cd10de632ac9f453f980d243cc811907121aa105c02080a5020625cc1019112a7ef162c2c6910aa1af0b3c86b53f38c6a4f96264933980824c3429591f9924e2422668c0050de632ac9a5807b265e001492b9387034e47e40eb863519a147e680c90a320be4f9484e80a5120600f42649225018932ae8fc807b132a4ce2379d34b19561bcc00293f320924fd69a5903d279e41142c580050c6a263c6b153f3a07a0634698904500e2162c3578453122e491c9f8c6350b7934c681e807b21ea265c826903f06a216341be8d30a7df00149e793e9931e4caa655ccab131e4fa29f6c61d03c14fae81181bd20e14fa600286f326554f9680c81bd20bd4f8e4ac86d8a3b71a744c851d78aea475a655c00526961bcc03d932f08d2197402784470972146c2ea86250c4e18640279391088e180c260939f222215ec2ad818d070a20048ed8cd1195607e466651dba3b61d342968929248e075c85586330b7d476e0eb91db21554f6623a9044a79f01ec4ca46f3a66a01ec011804f279e1a5c9c884470c06107c28c86bf0dd21dec27985dd0de619ec3e081a70af54f5631481e6a79f001499a807b13314e9e25d80b6a7373a1c74485e6a72f4c7c009538b83ae428a9c3c62703c14df624690a2a6ef075c84c534da66610ba9a5d37700ee4d2c4ca88a30096013c9a6537780ee4d2c4ca88a3009e47e4002536f803226aa9afc34f01d14d3e88290d5049243929a5d34b000a228c027933900964d3661393e12582263c2bc8c290b4630929a5c077265e0014451804f2672495c9955343a03a13248695339891a120487b52b3a566411a997c6c908d14ace959852ea65718d46145329891a412288dc7710ebe446a986c4c9251d4bf634e8446a593041c4d552c18baa177428b52b9935a26748f75281820e4bcc0c383f924ff18748e7527b909a191a93cc601039949be2c490eea4b317542bd5257a516186405552278a32486616792018d9649d28fcc48108ea43ca8f8d06b037a40728edc6391905470630c9308a22f0d240c251158c4e10048e75113a43e004a4d5c183030e0fe44cfc627239d266624684752209265e3688468932b1b0c234498fa51618649ec498d83224e1a4c5d1f525f925ee20f898a92f301c4997497383364e5a3edc0710fb5255e40691c092ab0f248f84011883e00424a9c049012d253635f93ce92971d4c9bb494988324caa4a3c60312f1250e3039200842f080410b41c5835a0712215c417085510b620b842c8867105c21941db835e076a119c2030465114e20c845292630ff48fc445588321152481c487268522be48188ae91b3253446c4921929a24c247cc94d124121ce47c8872912f23e444b488d91f22232442c8f9110921be4a5886e9233252c48c491f92f6247a46fc99511bd23264cf88c890d7267c43548ef935623ba082c9ab0209238e4d588e2928325cc4c748b792e622da12cc98d04b1249e4c68926911326644444317932e0c5a430c99710c1196e4ab865a91e7255432d48f192a6196a2e4c9470b9123be4a085c891b325242e448c9928617221cac8f107292266479839490d723bc1ca431791b20c5a12cc8c904b1041644c8104802721ac009486990d2004a430c861002521be437801290e721cc009511183664e2a887c06d2695440e30092cea1eb108499450e788fa4d7a113c209044d435e10592b8a143202c964507390124c32823c0732581409620f927e9947202465144e5883e1392745c41f24b135fe20f927a9abb020c937493f8d8a49e2456c1b3115904460db81108f73202c3dc4265841a0992416c809105920c64048830906720244194239841608e20e5c1b3039507360d981cc83a706cc0e9422584120892110c2090441088e1048222888b107c222444b883e112a37bc80d0ded11a621084688647083c1914559884a156210fc209043d07860da81e083cf06d40f341df836a077a49ec3cb23b5111e20f84468887107c221437181060dc204fc625013d112636684489277020c9a7490d80fe4df244fc3fb1afd038e40480e28697021c91342a7883e495a11dc06d00e640fa008c4e1088d0026018866b0475001644f82a706960014004807700221b549b784a8920f15342cb48c582ca00c21a7c88f12090d2e1a5818d27360d3c00248a380ee069404e434b8696227e00280090eab0694940434b8696435c886800886970014153834b069f012c3aa434b88ae11ac002849921ea0a9c00886b104060d2c004807720e64d0c486894b118a) (ReplayFast.packedGroup 6 0x41c487993f90206158c0228417249a40842df81bb098224e406d80a310c9290e062934f1486506a4c7c98f188141be84e906f0b1641ee0819324a087075c81dd387131e2f0a80cc4c7251d403e9478d6da3f214b2522d2571785130e9c38c628477428c9c590750b16040c4bc40c58de6130c24f80c5207e411411d86bd1489323e2b181910b752916379849f208a11ac0028a45207a162c495936f08a5291600286f30c6a1294821849f208a11ac03b901912a6403c02084c9148a066c81d926506ca4bcc940836d239e41342e585d70b1213bc6b64a4580ee37e4810855b0ac640ec0259281020e051c5208a45191e1c8401850218b7e48342165019831a06842ae903a818b1bcc261849f018a4354036800508d6406484c858b089e40769b7892aa0331bcc06284c3093e435425290d3000a18d480c846b00ee254c80e9343014a010496491f111194066036846b031a157483581a121324ddc2c593871781157602285630b7e24e449b921b25424ccc21840c58986157406250138ac610b2495c635032a16f22aec0050de611ac8238915124e245c923892b20f6404c29584c1098e408437984a5093e15740c4829724da42922aec46b000a40640ca855ca0f711ac83d48a5808a029426488a4a0f7411c48b9247031a41ec0d093390b164fc299cc6350b7e16f42b093d90fea429a2aec46b000a40642c585bd27c21b9c946855ca033406431a84c90a5541ee31a85bf0b7a15842b1858920f21fd483d492b894a11ac31a892b20424274936c1950b162e3a810c077204124ae0c685bf0b7a162c2c4909d21fe068483785650fea43f2062c6f30986127c25290f308d6001449580c4a04717fc31f492b8c6a408c4958952a04706340d3902283fb075c0fe888f270a49b2811d071008a158c2df8939243610c421686890982441c3c9941e818b1bcc261849f094a43cc2358005204613240528635018a4ce40258097125701dc84f819503ae24aa99cd023099201040359338818b408c020907127d6158c062922508594ce681180a5111a14ac9f589230342223c9ba909e912f02949af930c8987130c37984a9112e40fc822940504761bcc23580050c6a4ce481e81950b164df29b7d247122d4ce6027911d80ee43e60d2809693334d242c48998912f1bcc26184a908d600143b690d921aa01b43578451122a245c9508927248e256444390db0d3a013c31a852b0982112c2ad85bf0b6e06540cd8589213241ac86f807706da49923b6c6f3098612a42358005040601ac3b69105208e245448b891b2646249c92384190c6a225c88e90f92145447603b8953204e029407481d503064bcc0809075007a21ca83bc69d0e2d24ae5c893ed16f91db600286f308d622d4495804f2026417c8238915122e249c923852f0a561db43b184c120ee43e60ca858b0b7941de85590a50d3a112c2ad85b70ff64f6282fd09f03ae06549c3898f18c9404e31a80049257013c03b89531256411c48a8917124e491c31a852f0a561db43b184c12592404c2df85b70336162483e87fb20f5404e2ad844b0d3a1a8483b8565224524ae9649023014a18d4035820327d641c40cd803d125622349e284c1099624dc88385bf0d3a156c22548b58de606940d388b49b8f1a0436c48b5831a11ac0028a19213e417c8238635122a245c49392470a5e16f42df876d27b21594a0a4897831a013c31a852b0b7a16fc260858b0ab6428c22581a10d4241d42b2911c910f19fc3b186d88abb310c2938c3089871bcc235800500f61264261903f21b215742c3c1a5143242622aec9530c6a434c80e93432671130e379849900f611ac00284c32092410c2ae895327e6403a2aec1a7220240ea261c06b0de601ec2358005110e290c4a990f92026044c261902727160294264863501d2225c29544c380d64fcc80c8dc7032a075c0fe888f270a03a4077800b0456057a0fec635032a22d4491893703fe07f429585bf0b7a0ef42fc81c5098615742c39420a50f242449386350a55404e03d895300d6080c80990a320ea50748135013a2024fcc80950f980f64b2487c5129868615da87cc07b12a601ac101912912a643e2894d287204d43e687c9013220318d40cd9380a1f3105c052930d00824f144825021a6de025a521c6f3034a069c5218a192145290e0c6846b000a18d450c938120bd286600281d70c6a4e1c5e08bc307061634323861926062ed43fd8801177e1ef4894488780d61bcc24c807b08d6001487b941b12a640840528887213a075c0ca863501d222544479247124616f4297858d0eda43fc3fd9100910f01ec964807b12a64084837803d014a01ac1018635033606f444684c1099643e449593c5110e248c061852f04ce1d3438e492b943249e4521488d8a560314446892aa49b49342df541b8de612640d2909d03ae001431a909d270e2f045e1858d0c8e1fec87f528789920104052841728364f142ad8563110e41d4062804b03764a1aa0dc417014a13249e2941aa83b011405284c92839508647788a8a83f0a5c38e5381a702240aa0ec4170206158c430941b920a10b29e2c88f10c203a408093c4a83315942df54178c56217aa0ad0a70fe642aaa09c895248e16fa1a7c0eb069e10b2986c041261950463468430a81f163488f540d8b1a43baa05c04f28131a5c2235407a70e)))) (q (q (ReplayFast.packedGroup 6 0x46d424f91a50d7a07f2824c075209a025c0d390930ac60114822846b120610c48da86912092449281ec075209a025c0d290cf034e424c822846b2436227481e8973206d41364c6914d208a11ac019804d009644948498691048a46d424f91a50ac64d74218498da08a11ac03a890d05420b348da86d124c61a0c8d2834906d20d8c867898d012e005c07f904b8c4e17024c6c071082e069c849858b1319412603a804d012e41142358427093e129c34c91a5235e088c112828f064a40dc27884c92092424c0d090cf0b3a162c6185049808206342b18c630247048c485504580ea026c019804d009601248929093206e1a4473e90438eaa433c2b18973244210c273ec48108de39f48d74123a43e06f40915041809e129404d503d808a158c216843109821a44993828f224940a635486b105424532813c49d01351bce057804900ea1bcc04b9125051e4c2c06e80d9202704cc1ea8e9d8c0e470a379c0750092025c7b18245229a069416686f29cfb140c8d24c9da35e46441229125009a4404639d09318cb069c04b44f791ca0d5a278c4f10b9e13da631c0452025263e38a87a685bb0b7490048c78b164f62379d26325d20fe40f144c3806205cc07f41fd80e24d62076c7af25561f644a0890a818b03b4062903d0986411400286350b16263a062c0ed09864114062800506e207f482644c38986031403c86d101da1bcc24f904908d60014886903d032a49d415488c721ae1cec8208771193a16344c9904c918f001431a88c720950d3e05284c9069d290e02084c9143314b4492892324364a849a6492b80da443c15a938c84c7098c33d49298baa177428d48c1822200c245ac95b0db1225e2ed85e50a2d193603c92268aeb15d422540ed818a03b422686f30c9a109c254893b122201e400286c524ea0aa4036846b0c6a225c85493d92692245c92385b70ac2200c85348978b16225c2ae464d800a1bcc3268635018a03b4036807908d6244445a86c5094a24ec93a90ff213a0aa435c9394916b447c4cc81950336428c83a836924c9225e44a924712551936076806d0de611ac3578451122a245c4939247000a1bcc23588c1018a2444379807908d600143b8864d0d9648649b4926f06d224ac84d464d889a14622c3c757118114be333871683fb162431a898e81db031407681fd220a24ec2c341fd818a1bcc24f84c300f21b4493a922b221a2444851938b281e065463140ed912e1bcc062800501da1dc40fe807908d6244488586ad000a18d4297905f1246249c1b4896f12ba4da493186d90d960aa432687272211225e0fe80050c6a03144c78911034a1db69fb909e83fb00140768771018a01e4379846b09321b449d7927506920aa431a852f124a248c493921b111e25743b68683261a240c36c86ad221a24448548e9d00d206540fe476d8aba443484e455d80d24d6a076c0050de6031403c846b01da439424f8499275e0d2445a93a9031a438c87486351cfa22d49c081a1213601a40eb889703f903b600286f3018a01e42ae89530eda18d407691051276417a076c07908d6127c24c86d1204e43dc93a80a500821324154922b0a56223449181bd111e41d407692f327151db6062807912a6486428c80050de6031403c92190c6a11ac24c86d124ea0aa43b688c78d561d5c2978923124e25bc4ae87270c9a1b623b6d0fb27ca40a2325d30d099235b22aec0c500f2486428c84c3846e031211dc9030467482436c40e987e61052062c0050de611ac074903f018a41041199045047618d4959423b8ee21dcc8248805209d08ce820849f049241220ffc23312b903be3e4857681d307fc036800504760314379846b01de434426190d9094a434c31a855d0a5e2494491921b111e4a84228844f2692192c86f858b213201dc036876d03aa03a400184310ac64b24835476d86da06122aec0050ee6201487044c380da11ac357877108a22454119c927118103be00280c503fe08ec379846b0eda1294261806d0d7a411c48a93231236231c158823301de249c2ae88c18c6a14ba2aec77303ae4fa2261d0e30c6a157484d858b032a075c261455d80da01dc964906d03361572119c23301dd22de34480a5008209d40639225085d07fe11d80c50de611ac00288c121a2435431a849f00f6126486c90d30ee214bc49289231252486c44788b7120641ac964909926ee01a40ca80ef05e607fa460c6f3018a08ec50c849f21ca0ac400286351182427c0ca81d7148620143234a4398ca500c63948c18de6031411d8a19093e439415880050c6a01dc24f84a521e611ac460819b148540862bb814a91832304521d2c920e1230603588c0933f0fcc4cf4a1984760314379846b269e01ec24c8a19000a4ea431a806b116a0ac412490a3271643dc83a819501de158ca094a19800a0314379846b047601dc24c92c90c6a01ac45a82b1049243dc83a819b1183158c02285bf127224dc90d888f118210c4077864b0467075488b8232916b438c874910120d9161e002909f0c6a410a11dc58714861bcc2359047122e4c7c92381a5034e08ec2528005031a11ac8378a19267108ee0d381a50d7a11340c686f308d622d411d4a438de60014521818d08d6435424f84990c6a43648699381034e41aa521c6f3012a06342358005040601ac0d281a71486127c2528635213e) (q (ReplayFast.packedGroup 6 0x449411e837502c30a6410f411f81ce46940059173023e11ac24c849d232246bc34187710db2002c8b9877103fd047e07391a500f6004c655903681cf433c073905b002640dc0248161023e48fc8a6411f8b1601a4024800b22e61af412491b5023e245c98f80a1031a069c83d9092823f162c229811f08de0b568d791910d2e00420b0c00b22e605848da82d50492453216ac46b219e162c82d806902c246d435784531226486c03c82d5235e128c8c8890318e50b56867897320b50586867905b094e25cc8d740e7802640dc02490cf001645cc03a809b012e11ac0b0914d00de0b548d2858b0d7a114c4898919243625840d390930482039c89291b5250612948de93f523210b560059173093e09248da416180ea004c81b8049012e026c057800b22e6082c16e91bb02c246942108499093e12749d78031232246d43d3831f0eb2069c84981110ac6154461e416180ea0b748dd8013206e012404d846b015e433c0058f651ec601c42c586b508a6244c48c921b12c2039c8da84a50de61b148c8912524ea1a44023842f05aa130406e92cd07ae0a7a0a8c507235d047e2c5847508a5004e009905b023e01d405c800b22e6026c027804d232244940e082711cfa2f4208fc01320b601d405c800b22e6047c8d28499093e12748c891b5235e13c43b884c9186a1e9c12482dd2299047e867801320b611ac22680710b16167408f91b50d5e039c99d8452823f02e425284a7232246bc27884c91861039e03a800b22e60924127914d224a0b7494191bb237a1d646e34013a19e029408f846b02a2075400980e700963192073c069001645cc03d8079234a45342c586bd05624e4c229401383aa002c8b980a5219e424c0818191007a271403489b71376004c434931f2646057c0b080e70692162c15482b1234a0d2c8a649c5a126002c8b980e50172024ca0081df037a45341cb83fd0562072c5cd4151a19e05440d39093020600f40c680a500d202e40d3909303ae06f44e289c9172e004c93c9111263e2f0c5df85a326491bce362869926d249d411291ed0445054608f80a5219e01a40a891a50b3a49b2326c6a50449054605c8499093e12748c891b5235e13c420b804109924c344f78bbd171624140a88860823f047c050445585de2dfa08fc11f034e424a11dc3a30545047e0c6800b22e6029486780690172040c01e81bd023e44940e0820104e2273c0618237911621a208fd0cf02060134941809b237a01ec2b291a50b3a047c20c858b13fa444a005c455229a01e4005846b04763274050919108de08dc8d2423b847646ba2c3c1d7177908ee80e800b88aa453486b91bb00f21bcc82d823b234a01b488789152646249c3269037014a002c8d780eb055249ac2c391b4801711548a68079193a464400590930c9a40dc01e86f320b6435c8dd823b234a443c489921b0ac64cc421891b50cfa1b142538cbf8f3e1ba264ec04f0946026a326c6f320b611548a690d7237608ec8d2910f1226486c03c800b2126012404d864d094e128c8da89032321223635282228c9b08ec37984550c9a453211dc455229a435c8dd80790016424c44690370092026c24c849f093a46448da91af0d561d5c341823a911b11548a693af069201e400590930de6416c052803d111a12744cb809b0142160c027804d031a05c48c89125219e105c100806902064e5c0b1488da35e18d40059093037a1bcc82d91af08aa453401e80a5017201e444684c1099246440278499088a265c8889319197d115622a800b212632748da904300ee41048c880450ac64124253849f235e46948238913243610c4216867d0d2213248929037009a41361478222a0931d54821cc9d236a11540059093219e41248d2807b093e410404d9191006601340249125206e1a4482150498016424c0c8810308aa1bcc82d86bd208b162c0eb8978993b115400590930d6209148929283009a46f42b28c9d234a44748678191207b07f42c5903b90da245a7d8c103014a00f47d84c9d80f6026c24c849d19393ec620c8fb103f911562358455236a11ec24391a5232240a603d933488ab40748d7846b0de6416c03582030016424c3cf8455232211bc8d2807b0d86026c374804d00921a548929037237a0cac05290270eaa433a813c045082e040c88993ba88ab40748d7879f08d61bcc82d806b0406002c849804f0d2e410400886e900f601dc81b86a9234a433c052803d0832040c2c588731236115280ec46b0de614842468475090246d48d2919100f6265434b940b129a187c9c1400b8096002c867898d80ee068404b400b931a46bc00591b5094e224e0d380a0801740748d2858b0de6416c0eb819500d211ec35781fd12f224540058892a03b26348d7804b00f6409a4c6c04b0de6416c4c691b512e6469403d8a45893e026a4c6c48d0c6a1bcc82d852103ae053c0258973234a01ec379809b093232748a690d7280229124b9c6350a42075c0a7844d20751bce03a89732322013c820809b012e46d423584a3093240a48d791a50de6424c0d090cf0b1640740fe46f380ea25cc8c89041236a1bcc81b804f013612648d284a3235e2634867859d0b16044c31a81bd188249e45d4498d80ea25cc8c8804f21f125ce03a904508d626348a6904d012e069c0d29093219e40f448990491216487c4b990370de6) (ReplayFast.packedGroup 6 0x41248da87850f0646bc8df889d24ea1ce416b82db849a449216bcf651ec60234365936906ba49d416d82d7076a46bc34c86f320860ce4029919109e2088481b83cf099230dc41e8c16913b24ec86787d50016401c0308015010e469423c824d224a322c34c86b7044a02448498325068221fc4408103237a227449381210a5a156c2b484c108964642824c00b04a6401a2c2c08d0d96002c8038f651ec60b3c93a8239003e00542c28787236a0944892836306ba41241da82850deb1bd41324585811a0b3c365858504714276083833f029541ee1a08224a0e3016c9c8506f85120ed282fc4950021413e34b84a10021410e02d86f2a03b01648eb401180aa0042631c91f0b91225649388808fab002c8038033007200dc89290930d6f1a6432fc33f044915763cf82c989421ba2149c6c30dd1058604393da811b46ec0059007011a00cc0b091b505920a4c81b805500a601448c891252126090c1268691229a45cc486893b20b6433c030865f012221fc90d823c85930b248b986b70aba464235bc697020115760058489200d0b260059007049a449402d848923210a4e0b091b5006600540059007052645cc123824d229a4494362893b00b6015c9b490cf2322424c1a48063031e040c048887d11024e1449381630b060b248d792690b164692164c75f099214b2149c161236a00cc00a800b200e0b248a68243224a016c02b919121260b248a6855d234a1adc005900700ca0674149455d8faa002c80380650aba02423eac00b033a401a2aec87f10fa486c447855d20b6140c8d784c918c51576005900700ca029415e80ea8593002c803890d24d6416c1548061014a0b249df80908593002c80e900682c300cc00a80170016401c12586ab04a609448a69173224a016c02b80532322424c81b848b02c2469403382c9219e0da493182a9059a416c05293b48593002c8038067031e040c16a905b059a498c07f83490fa90586341800b200e122c128912504a645cc125914d1eca3d8c821910d0da2416c86793db00c2063c14683390122088443f86a324364f5c8de408da376002c8038f651ec6058481b82c9011a44942ae91b50496094c23f914d22e6413c8d2455d811a449434c82250446002c803810122e62714123914d0d8a0ddc11c410188d6002c803847d091e46948d786c3197d02360059007011a023c23590371eca3d8c1288243049a46d48a6917304161b14486893b20b6433c052855d234a108404393af27b649d44ca834907360aa42c1861f01d6225498f81630b3604042ee924a8abb002c23e90068593002c803855d059246d464591250486453480ec93b0326433a645c699044a002c803833f033a424a164c00b200e15740c680351eca3d8c125825304a245348b9912505920084043808300fe4694867905b031e0294887909312260cfc444821f028a099c0dd80c2859341249ed865d044a088c199828505920ed41b192628abb002c80380351eca3d8c80e91a50aba416c030809110fe21f4444888f191646d4125825304a245348b99125209f021c36893db20930a3419c821e9917002c80380a500c241248928243229a021c645926aa0931b0c0059007006a3d947b186990446099c06384c12092464426491af09361ba43cf9173048e453404386f2a093125c223455d8016401c01a9043236a15743719173235e24348a6824300ca4494048869911060894923833f0682424c8de8805237e18cca0c50438102002c803824b04a645349399172a03b002c16590069cfb0a141da46e38016401c7b28f630aba45cc486914d0486449434c822504460a341428333076a0b4420592528abb002c8038f651ec6091c126914d224a01fc37942d5806a1572165c6b500ce00d4149cdc708a105868dd800b200e3d947b18161224a0944121824d007246d48a69173121a24ec362905b219e0b2c14993db010e469416a865f0ab90b56005900708d611e423982d48abb018473e42cb8016401c0b0912504864534126917304a246d4486905b1276433c2ae819303ae407416581df0016401c12891b50d2e46441269173048645345be8bb104262ed41bf837506264ebc37191a508e62eea2aed043072e002c803890d20b624ec86786c503be064c0eb901d0aba4da41be8b7ca03b24ec867800b200e064c48686c5203a08e2821c93b219e24343628f651ec64f6c2ae82390cbe407682d90cf03ae0c2c1bc94068cbf002c0c990068abb46ec486905b010e469435a800b200e24ec86786c50552197c8d78479221e2454991855c8cbf1e7c374846b27290586005900702c24534125824722e646d4147897282c3002c8038f651ec6058432f917304a646d434c86f312761b141128223010e433c19f83330512424c1da818f06c608e41fe8383219e167494b465f82c20a3c111930b0cba197c19993db0592007c11c826506c60ed273ed10f1b8f4ac4048416186720582639c9270a5927f6351822493df172c2cd49c587a647f24dbc167022125ce34c8222863f153497340138baa1902005c00b00250a660de8b98847b158c21840e78f9215f2005c00b22e6039c892811f809a4472073c24f048246d449d914c8027004c81b804901ce469403d811f148a46d208fc0e7234a004c81b811f0d621aac8a691bb00f6012400591731eca3d8c1278097275e))) (q (ReplayFast.packedGroup 6 0x190c611942d23d220dc2fb934ea86b053c07281daa86704d42bc543187fe20caa17c60123c950b66158703184550ae5d181eb182950a63678238a84f1ef419854258aaa0442467c385119d508e42d90faa843030481c53eb8c024faaa0fc07f24c550769d78518a8371c94a0cc3ed0c2a209aa0ac8df065d504e25f80b6a7af04cc0e549758dfe149c4ba50f98d3e088a3bac5fb0e0220e43ba8816915f0f1c87c87bd115e269c9eb533f8cd24cfaa07c5f7102d500e1b48083247550061789200a397472c0ed48cf9776233c42d8b8903e230a2465c8ed119609ea467c3892802500c5e883d1119e0bac17682fb082a0fc468648cfa80230ac5dd8b8928060deca078c0707a2074438091c3022602e4467838117ed50463128ca2a81f07c43008c28919f0f0418a8213065a233c14154078d3e0882a01d403177550163f38830a8072e240f48ba2a8032eeca0081f117115006614885917762e240f4931117450c9e19381c4a40b4814197537d90ba4df2988c60126214fe62fe9310a7ef17f487d53f3909e48a29f8c2fb042609ec1c9832ea7d721549f4c61b0c854f9608981ca8eeb095c4cd89a311a6234443b82c104f609143ba53db87e20c1c20a53d984ae0bc413f53d78e0e17dc40c53cf8c3621343214d4d8bee35329e2c60125e54efe25c84ec919f237c46753bd872609a419753a9862a4e5e3de9330a72b212c39c857090df10241c783308cb721bc32d53938e261c3433d493d8f7624f29c6c3e110494e2e42b937d8a7a191a9bbc07501394dd61e287bd10290e261c48bbaa6e31c946a7536f86124ef29afc2ff08114d6e3928826a6b31a749c848d991b226928ebd1fb102917c60f98c288713475c0f98c2923ae32dc8eb81eb071217c418a9359070632d29acc3d70c02470c0998bf68be30e0c2f8534f8812479c40b45f1a3ae07ac9a78ba317ee0f5c8e292350c02470c6118c25022617c49988837107a190c30d8c2ca69f2e8c5fb92350f7a30928ebd1d7182923e647c84d0a69b0d5c96b8824a673180499c53438dfe134299cc8ad23860144065812500614cce18a9331878a46d440a53258d42111a973c6cb047149be03f82e48713475c1c492e724dd4bce30c853d0c814b9e65b837d180d49be9378c7aa567472441352b18e760b82940c61b0c8149ce2a88110a25f090c897526f86fa34aa936c60123f1443e1e78303221d495e2a68598a4a7209496b8354a49b118c33d524b84560d528ddc5fb2375475e1c291d6a44f14d4611522580fe00c2900c72512e9434e33090d2a3fb180442d91f98c32190a8f8c8d511d1475e1c48b88999b180466651d1909e1052630c08524750e260f881e903de2e8c6148c15238a180430c8c2307120bac184830318562f946308c2d10aa190a630c3e90c021854392885b0c8a148441c86ff12eb25d4413438983d22e8c0f88c29031a318430081ef182a18648c88c2d199a30ac1c4872517ca0fc44d9c85b08290e268c88c2d0c024714611885b0c8a105429083f107de2f9460381530c2a0fb441c85f70dfe209c4d689af136226cc4ce88e710ee22cc40b877703b60e241588352999b21749884cb7977607bc5c44c61879e0f5c65b8ccd03ea07ac6304ccd98f607a466651bf8c3a47628ded2ff04f5226618a822b1132235416051178fa60c5488b51bb862a0f143de811d0662238446f88791342071440c80b90df20a8a8dad205066146be1a383a9053d46962a68576a3230fd442a8414a2e705048e1514d903a3c5a892c8d91365445e96d8828a21f0fc420a510b8c024ffa884c7d31049441642d90e2a2030ca447650ff862a23b287dc6170c85318e63184d0a1f30f042f880c121cb04740e250e38bfa190a86fc22905c123e647c89a4a1b315ec2bb90d580b24bf2869c66f0e2d433e02b821ea1531a6411050a78c024842852c60103a1424e1fb935505d141c69588452a0b7158c2df9247008a242c11e50078d321b8e026822285bb127c9e742db80fa474216bc10b006105462a488f48213042419141018c461702046c5692821002e16b808d0016401c0a6914d04860404892414d80fe0b72080c2d7011a002c803824b048e46d48b9909f0d321e1c8498101100a46fc0ce81510dc608948d78383070218cc323814c82a3200c8de909f212615940059007033a20148df82d7011a016c8c890711216491c2df863302a10b5e005900705ae453416d824320b6015c89250718016401c01d8803255646f282dc2db05ae453400590070486092c89286b72369410e3c286e8a06f00dc244823c91071a8c11047d58d7e1ba22c2c69726e10b6e84982db236a0b5c8a6800b0496401a2aec6a520e10b6e16b914d0016401c16d824322490b6e04686bf0016401c01b905b00c21a6416d91730202201440191bf237a06742b2809110fe220c90d9247255616fc8c886330aba46ba16dc2d7229a002c123900685af002c803905b00c216148b982d7206e46d43ea893b1006433c8de82db2126063c1269125127e11ac048887f1106159490d92470b764aac2c5904285b740dc8da858522e6002c80382db213f015c35b50498c46473a821d191092e469281bc00b200e161412991729ecb015c35183450449322e61584571885227602a844486bb1a9402d844a85af1d34005900720b616148b9808d0d96) (q (ReplayFast.packedGroup 6 0x4da245bc433059225b4670946f116e094c2838e0c916f094c45b8f0100b651de1268e8e916f11cc45b546f8a02094c78e4ce18bca174c279896d04ea0e741d782a317a6132c1298f3092db09344b64cdd8dfe33824b6c96d0116518413a82c9073a0ebc15185e5036e174c2f081b924c2015c34c84f528ae15fc1238ead1c423b14267856919d925b621986bf04ea0e741d782a326d225b44e8c377215122de26788b692db1afc9b4839d075e0a8c2ed85e11276264c7268e9f0b3616340cb837d18d5255e1d585e1132651da219c2c9003600741ce83af054617942ed83a50ba60eac2f0895713a20b84219824d04a651bc4b68e9719ba3d22a37c3ab0bc237246ef8cdd8d321b144c9947892db174c2f282c90bb617844ab83af074a27441708433049a094c4b684f505ca00cc00d801d073a0a8c66e947b099e51baa3dc27517a5337666e8f010d12252c267847312d725ac92a842e99bb09d436283ab0bc224ec4c98cdd0d3251e633d9477a8ae1ee266ec5db089a17842d08e831c9a3a7c267858f19dd25b600d801d0756178402d8cdd1d1d10ce1d783a513a20b842e985db0bca17844ab82c9003600741d5843312da109ca3a824f1b4e33763628697132619ec40187b892db10cc6c18275073a0ebc15185e50ba613d45558d9a88670b24026945b009e0e741d782a3074a274417094770bb617842199475049e3c04488893b1e22395c2cd858d17ad10ce1d783a513a20b24026945b0ba6179402784f500960b841548033073a0a8c2198aab1b9110ce3a9839d0ba60eac2f0824f0866133c6ef8dc1100637ac2bd834712c715a41958cdc88671a2437681b319621c244b1896b12da25bc92a88750e4e10cc10b86a90d6604749b4836b1c9151de2f281b30ba6379c6d78275009e012c27a8f091c82133ca2c5475a8ea016c0278d8ea8eb366c0268e82a8e30da4990546f9df2140ca325467836e06d40c6818f1c9a0da40c049d193a2519ca379470a8e7016470f54719b1e518412992750d8a3a3aa37d46713a25184126824f24ea1b146d3546793a2519c6e4824f0482377c9358dcaa8cf174c2f282c9009e13d41ce83af05462744a2d804f28ce2aac7415467809e093c1208bd3099e3c049358eaca8b306f465849d18ba617940dc81b724c213d4164804d073a0ebc15189d11b06091c6e592750d8a094c6ef49d184ea2744555c4cf17a527466cd82471d5a49d436282531e010b261ce83af054651a4164839d075e0a8c0db83a50372516455582e1041600c4a2d89d09557516c555400984160022555caab28ba17940db85db0372519c105803128db108428f545ba8da516c6f1546d84e209d47495467a8ce0ad41588ec0a8cf17942ed85d30bc237ec1598e14a8bb06e40da80fea8b30b241ce83af054617940db83a50ba606e40da8ee31b9e3b9c73f946704ee13d420f803104160b847548aab057a03fc6ff42c9873a0ebc15185e5036e174c0dc94591dc6373ca2e8e7f28ce13cc27a841f0062082c754866d0cca091476f87850591519e73f8277036e06e4a3384cb099e3b6c769841f0062082c3328ea9088e128ca35c2431b2d51761ce83af054651a2a2cc39d075e0a8ca2c946f074a517416f945d0bca06dc2e981b928da09d455582f528d2517ca388031159a1e14279946aa8e317942ed842115a21e1428b5469836e06e4a34546fa8b20e741d782a328ba17942e9850709e651aca36cdcb048209246e489731bbd51ae0db81b904ea519ca3284cb24c23ad41208004a8d3088c10486630061519e0db81b9157a2afc0185465a8ca132c2638dd2a8cb376c2678efca8c35184120824d1b25518673c82471b1d517ea2f824f049239e2a2fce8f04823ae2a2cc39d075e0a8ca2e81b703723af4a2c80310412517aa2cc39d075e0a8ca2e8ebd28b2517e1208e92a8bb17940db85d30372082c018841f0cc613d4a2e8de328be088c749545f883e3c1433186cb04e22afc2648f35049e3d143c2824d0dd2129c6d5545d8ba6179420f84f528ba09cc55f946128be518e1278ddea8bf174c2f2841f09ea09cc55f94611ba6131ca2f8ddaa8c309cc20f84cf09963bf41278f0128bf1e1437f8ad0a8bb198c20f945d04ea2afc26782231d0551761118dc8955706dc0dc8aab155200c2a2dc2731b9151663318222a077162481d9348a8af0d04110470b8e161c4433d5455884a10842cc54538d3a1a6c2bb5451841a082c16f40b58c0a02d405785e7073e0742073c14301cd513e2a08439096551360fc81fb16f5512e0ba817b0061512620f842309d9511e1fc862302fa1702a22c62302da0782a21c62302da17029c1c3f902f2077a22ec6dd08ba12a21c5c0d303a50a0e2ee85d70b3509f6141838b04f94d5e29b9382a3972e840f68bb8996f460c7f98473232d233e3bf935687130e2465b88ce91b3211c46c48cf919e30522f8c3ed23950e264678bbb071217c460a54418fce0feca1fc625106109fe1dd82ef04fd436e7d991190496436aa1ec66f0f9550ee1ff82e78fca188441842e385ce0e8c17154398c3e059c2cd5437826a44429ebc3d527ad50c642587e520e5027e3f2809ea85b0bb413fc25704fd0e264678389182950ae39c943087132eec46783892855236646c881687132eec1ef942f0c020e245fb8bd107724b7430c85350a7a) (ReplayFast.packedGroup 6 0x17840dc8e530b36163459c8cb3225300c4104820b1db739fc1228ea89967063420f84211da63b5c25780712076069c2b18e26967306dc0dc8b35167200c2658c86d007e3b7c2ed85e119663aa44c98eef1db6394c2cd8cb108d611ec4cb8ed6996316340da8cb11b2e02541c44cb1996206dc0dc82511cfe498402b8ed31c4e40dc9068c8e9db706dc2ed85e1036a35561b4818b221a165a436c03f1dbe030c0db81b510da060c0c0836906da3aa465985e1036a338498d838890db06dc0dc8e5310da3b6c20f8d550062082c7544edb836e174c2f081b91da6356471385790ac6064451d8a37006135660db81b30ba617840a391290289355601f8edf036e06e49308cf7848a39fa670c46b090e12347698edb19bf1a74164486d807e3b7c4368ea9196709141258e7f009a365a436ce531dbe337c027804b122232cc7698e271dde242c2438563032216344364cdf9ca6176c2f08d97032e264c777859b0b1a2e3a659c04f00963b4c4818e2699631a0c3428ed300b639fa634c06700ca018c76b8ea9221a394a45ec2510cbe39fa164c4df088d00fe0dc81b7059200fc1ba80308eb7158481d437588423b5c20f8ed30bb6174c2f088030ffa3bac2bb8eef0b2e15842c48b58807f0b2421980c30d260e740d985db074a174c0da875b1b2e00fc76b849f0dd21e3c3c88ef50c7e3b6c3198a6d082a2a7c0f58b1a807f0b2421980c30d2600fc235847506e900fe3ad8d971b9e082473f803f0592030c34988bd120a31a476992ab10063baa634c5d30bc212944019391273e15ea45ec20b1d5201cc35e81b7036a4a840fe934908a6394c777858306da062a3adc2091cfe082c1218ea8886706dc0dc937a8593030c3498dcf075e0e7401982c91da610cc6cb84890eb61e4445e8c690cce1b1436186c10e363aa476b8eef053a019487380571236389c4428c6b833a0242634cd971da612243c886930dd2126c76b806726ca122443f887d24364a849a890e71dd61fd477748bd8f221a4c45e8b478a661ba245ec3af074a1afc36286c31dce3aa41708ed700ca51746ff80a5057a4ed23adc2c91da610cc6cb84890066006c00e80c30d26373c76d929f099222f43ad87ff8ef614723adcc691da6105c34985d30756178477386e70eb61ffc3fc8eeb0aee1ee4777868d0ac24aac3d7867b0d662d1c48286eb129d1d6e76d85db0ba63bd431f86330eb635ba634cedb0d26176c2e986e90f1e3bd431f86331aa925b640e8d58917b17942ed86bf0d861452219c2c901863b4c0258e271b9e174c2f085630af210cc76d929f099230ba219c6930bb617843c884a70dd21b0c3608ed71dde165c23785891ab50dd676d87910dd10b260618dcf075e0e7402d829d00b2389c0278d97033a0b240278d970d2611ac21c84971dae0b2c9d88ee68593013c6cb82c90f22137c38e42c99db6123c45c40c3875e0e7415182c901863b8c6e784331da6013c6cb80591c4e067402d8e7f04ee06cc2ed85e104a2090c45e8edf1d52264c49d86c51dde166c72993690b1a32cc6358cf7023a0dd466f48bd809e365c02d8e7f00b2174c2f0857b04a2200c76f44338186373c77182c90bca174c2f08427099e13d421982771cfe015c7138579116f158c61744338ba6179421384f50186373c77184cf05920e741d782a30866015c713842712d91da635194568867174c2f2842709ea030c6e78ee3099e0b24019839d075e0a8c73f84331b2e017426786890ed206340d18e530912018c9b0842e8ed3133c0da8c6904863aa4a0181971ca510ce0d98cb1009606f471340c385920e741d782a30bca174c0618de3086613d478287691b560134a2d8e93116e22f45558f35094e093c7a24aab89922f4a45ecf2108de2f4245cc1b5071122de06182c90ed236ac0268e930bb61784120824f1d7a3d1488689110b360b723b4c0c3073a0ebc151876904a63d123b4c24d1d261a6412382211d7a1b14345c37726d110ce02d804f1d2609346d540c385920e741d782a30bca174c21988b70ed209d4670804f09ea030c45c94750d16129c1278f00917309d455540c38ba6013c02585e509ea1da413a80c3099e33a44b1947b090238c42808e34818717842e9804f009615e413a803328ea38b4061868ba8ca2f4a061c68b040209d42808ef9049e3c0406182170656200c78640c3883222e445e888b0a0e380c052806d01862f5408a886099c30e741d782a3059210cc45b876928de338426794751b360164a3c84c10ba6178487a8d7e99c322dc21982c9073a0ebc151876928b251bc2808d9f04ea00cca3d94751b3601646c48ce1117a222ca3e85071b0d51f605280c6a8f717942e9842708de13d4674546f859210cc45b839d075e0a8c3b494590bca174ca3d8427099e13d4a37547ba8ea366c2509479849e369aa37c2c9086622dc1ce83af054651ec3b4545984ea0e741d782a30bca174c2798da309962f4a670c68b04ea085c127832b1b4e27464018db292c706cca2c47698bca174c6c1804f009a012c27a945b1b92093c6ef89630ed251946e08dd312db174c2f085790ac633b23b4cdc11ba6174c2f084a70f0a14046eb87ff1be215e43b4846f0ac6357a4b1cdc11b92374c1ce85d3075617846f583470afe258a45bc8b70866094c6ef86bf1bbe0e741d782a3048e09346e58dc913a2))))) (q (q (q (ReplayFast.packedGroup 6 0x934747820924c213bc2568f01197233a4595803100ae086471c8d1d022e047404892b50859057e0db81b90992345478040a9892200fc0db81b912ae369c68a803f09221f544ab8f31046e3d243af8da71bbe06e40db8421116e082c01880331e021214264824d1d1e015c71c910d1cc6018c0c78894814f018c081818f012221fc43e8881243622249c288d7085e10b406380c902c6057c180864f0ca2159c2af811d0152029c0e1861307be0c5c47a4237807e1f5424889571b4e3cc46ef81b9036e108445b820b006217940d985d3046e13bc78084c9049a3a3c02b8e39037a2e9211bc0c30dde12444ab8ddf037206dc21088b7041600c401f83af073a1a74930829d1d1e0804138871f00b238e46d38ddf006606cc26084410a2238345ea8b99139e0184052947d022a08da4abc8b70faa030c4ab8de78d261bbc3bd86d10bca174c2c284ef0e2d322e10593b492af030c0dc81b7084222dc105803100661f5401f85e50bb6174c2f0895709de44349d789930b362654a2c8c8b1cbe3cfc688c58d032e0df45c74c8b88d6176c2f0859b074a20d46888f091e22395c3af858d191631143c7914c9a23176c2f0859b08d60e942ed88351a2237bc7b78e7109921d7c0318197112b14b444a80909a2311ac68884c91bce37143af858d191631143c7881d1be13446618858d1cd61d7c68854598bb617842cd85e50ba613bc6c18da31b3636346db84c90b1a30c2688c6e71869255e4ab8d10a8071ff42cd4d11892e22e24abc03f0faa030c45b839d075e06e40db9261053a255c0dc81b724c2123c126800492af125c4cb81b9036e10841058031084e1b446c18daf28ea09c49d785850f1e50c43f68dbb17ba20746db48b7916e364c3ea8da31b06255c36180c3084200fc2f283af036e0e942e985e1037251841049261213e13bc6cd8d890af213242b193b505c236bc1598d10a76b1a4c1d585e10dde19ec40187fd0f7122de4ab87d5007e17940db85d30bc206e412394611b963ad4930909f09de3ab42bc8e21099222da9c7c0ff0a353ca63bd871692af124401f8da7048e3ae23eac03f0922255c6d38f29075e1f541d2850305ca091c9388eb89e5312444ab8da7007e377c3ea83af036e0e940dc8f1d1e520b8468a8f491e3a1ad46d380351e0211cc03381b508a2246c4428091031a06640c98e392806398a9b2d4711cc53ca624889571b4e1f547a48ddf007e3ca47808473125651747064f29807e06dc0dc8d15a4c251da4abc7d5007e030c1d7839d0d261e444ab829d1e52360c68a93651b3e36bc35a81b9036e49846cd8041075e0e94374846b1256361ca2e82e126d20d249c787fd1b6d4e3e374846b0b12274607689d09a2b36bc0dc81b724c20ebc1d286c50d861b042198d9305c2015c1598d891b6e367c6cd85db0ba617842cb85790ac6162468a4f299e521f542f285db271e1b0c28f538f9e521f5406187910d264e3c9b2c49b0dd13ca61ce83af12ae0a7406187910faa0e94794846b127e0b84a2e4f758d2614bc3744f298a0606e40db839d075e255c14e926127621f541d2945d05c21b144018f2900ce018c6ae8e5a9e534d9443e92a11e523c2477c86b5269207f478883711cad3ca69b2887d254221fc90d93511e524d449a48f6b1eea1ad41b881fd1cd94ec601a803b1ba54e3e2f285db0a3d2d1e5a3938f179e0bc460f538f85de0bdc5ed4b4797922fbc17e8be292af030c34987910e3a1c643338b468fab030c377877f0faa255c3498718a6f711f42448ef8a6c300e401a8dc892af030c3ea8491007e369c3778247049a3ae4747820b0d961a7ca34895714d7007433d47d5818612441d7839d053a29ac3bf869f0faa06e40db9261036a1404983c4af07113386052938e93f7280c2d189fa9967141c16f4a6b8d7e030c377877f073a0ebc14e869f168e1c5a3eac1b9036e49842358501119e1f546d348cf88d6233c23987d51e39233e23587d51e01124606183af036e0e740dc8a6b19c212446599261053a233a659c501260e122c23f8cb2a60f367c2388d9a892329ac01f81b7037212449308cf7092629aa670ca6b036e06e4670930724c212469b0848b09223bf29b0cda30906366a983ca6b007e124c67b4ce194d6124c6708cf7007d3386535803f075e06dc1d281b924c233846cd84711b3e140c172824924e2364a467c69d119d44a62f285db0a2924ae052892a94d700fc0db81b914d633846cd926119ef093c6c74ce184a600fa659c5011df132c602c9306919f137c4674a6b807e094c5354b39836e06cc02b814694d71a0c6c18041049e09246c78d9314d6240c9558d891eca36ca535c9931b6e1ab4482921b2542256c36c87590ee236bc6d186cb1aba36340fe85011b3d21b637792bc807f00fc76f8dcf018606dc0d981b910da32c46708b391dde32cc729912926c224440d38ea91c4e06f467b8031084229ac2c58ed699ef082467b5361818600fc76f8cb119c206d41c48dcf10da2ce47778cb3036e06e46cb81a9241a00c433288bca41b107c21084aea253373c01f8edf10da030c6588ce116723bbc65985db0bc216640da907188ae0e22659c18d036e06d40d2836d1b2e062c01a85830b2a3b5c357806720e2024259ccedf036e176c2f081b9036a1f3459c837d0316165c210912896731f3476f81b70bb6) (q (ReplayFast.packedGroup 6 0x517a11bc237038600fc242c2090416517a18bc0a7007e0ebc0db839d036606e45d689c305f600c45cc804d053908de05480a7036e06cc0dc81b5046e00c404d85390533270c4e581ed141108de05381c31bbe00fc1d7839d009a012c14e8e8f1c7209c40d98298838702a405380c30bca0ebc2ed83a50d261e4425386e90d7e1b1436182e128ba147a054c0c3038602a411b8317090a3cc218bc0a7038602a436580c326d20c5c34f804d08ef0ddc1124317846e113c01f4237814e070c10587ff0ca21f5411b847709063be211bc7d50ca2070c05486cb24ea0aa411b8723014e082c3ff8229062e3be42b386af095b01b46704317837206dc0e1820b095a00c411b85e50ba6029c3ff84ef062d12b601f86510ee2030c0e180a704161ffc0548485046e192c25647d5807e194406181c3014e082c3ff80a9090a053411b81b703721084018804d009612b498689091116093c6fc88a51c3d12b602684ac8ca3030c0e185e50ba6029c10587ff09de02a4242814d007e08dc1d781b7073a06e478084c9112e1084018804d00960a747478e3904e2258a242c14d0bca176c2424237838602a406185e50bb6053411b8ddf090b379c28b4237807e070c054814d014e082c2f281b70bb606e411b804d0062108428b4237849e3722054c237014e070c105803f036e06e40548f3122521084018804d089f093c00240a9814e070c10585e5036e176c0dc80a9009a113a054c03f014e070c11b80a90bca174c10587ff09de0ebc1ce829d090a2aac256cf01049e3a0a227c031085b108428a40a984ce02ec227820b0ffe10b405484831bbe09c474740a984161ffc21681b7037202a43ea8421006200cc242827109923a3c88d900e890b518c6e442378bca029c0e185db0d8a4da411b8514889f376c1388004885b12146e94237893e0df405041c3875e0e940dc81b5085a070c17080fe838710b4328839d075e113c14e81c3007e06e40da823701fe1f5439d8bdb095a1dc478e47d58bca176c2e985e11bae09c49cd442d807e0ebc1ce844f053a030c2f285db0faa1994339851b085a517a3eac0a70faa1ffe0db81b9083e013c01847d5807e0ebc1ce844f053a030c2f285db0ba613bca2f93b30a351ad615889d28ca31134227803f225212b4a2f464f98462e8c0608bd0895b030c377839d075e113c14e869308591246339871e890b09c4741444f814e030c026869f012e0e0c1124317899227d2180c209009a00c211bc3af074a06e40da80ff0a220b820e1ceb51bb6029c01f81b70366174c2f081b904920904798800504124984026909f250600c477e8e351e7615fc2b481bd14cd02ee02694688153113489440a78faa029c6d180a9007e17942ed85150a2e091c0a68eb4814f030c01f84910faa02a405d86930bca0ebc0db839d0bb606e405384c103860c0428a85170ef64ecc14e9261119e053411b84c9048e3ab211bcdd71b961af411b4301836e06e49b09261276108de0338451048e093448d8dcb1b92221484f893b012237040c78dc48387029c260803f09221f5405480bb018617941d781b7073a176c0dc8d830992366c930829d046d029e061803f09221f5405480bb0d2617940db85d30372029c0e18d8f24c213bc3ff9128838702a43ea85e50bb614541ce83af04220a7401f80c309221f5405480bb0d2612b2053c0c3007e12443ea80a901761a4c1d781b7073a06e40538479090a3be4930829d038612b479241c38bca176c97b40a7807e1f5424880a9017606dc0dc80a71bae019c123824d1b963724930844f2762374c3a68a18814f00fc12681c3006a00fc3ea8491015202ec2f283af036e0e742ed85d30bc206e4053829d2736019ca308317041624ec4c9891b1c9a168474f88850b1e02445648cef28ce00c4a39929e814f070c01f87d5092202a405d8301037206dc9308ef9006a06ac1238eb10d8a49d49b4893b213e113c15483491cb638c43a680a686031f5401f8491015202ec1808915124e091c32745679e12159c701464f8a5a1dcc2f285db0a2a145c0a688051d9d0c063ea803f092202a405d83010185159e0a68eac8603019c0dc81b724c200d41808567208e11446688eac8acf427c03381b9036e498449d844f0e9a1dec5218f091c5a395c0c782ca8603019c4878885012224244938300889f12ac49f43018a5616ac22741c3807e1f540618491015202ec13881c310fa4a8418083168abf3c240af808d28ae3daa18bc5e50bb6174c2f0939b00ce0c5c49d89931c9a252474f44ad8dde10b63bd8718862f411c73c430184ce17940db85db0ba606e493084ef046f4ecc28a41c3807e1f5424880a90176070c033806500c63ac449d8e5a838700fc13880350faa124405480bb0122091c0e18eb11d0e24ec84f8e5b031e38c20e1c03f05f6091c13887d5092202a405d80c3036e06e429689232542114435486b50386107c9308e7919163a5a0e1c03f04e2099c24887d5015202ec06185e50ba613bc9d9819d02bf3a5c84f8e40822b24ec73540bb8bca06dc0d985d3037206d46ef8da71e623c7401a84790832019c0af81c304e23a3c104926109de12b47808cb9164a2cac05d803100ae38e408a887f0122091c0c6818f26ca3ae208ad21b10ca045421641c39bbe369c7988f1d02be019c23c80350bca06dc0d985d30372) (ReplayFast.packedGroup 6 0x34762398450948b291479080c91e6a108468e8dab0d86030c3cf81b50b0a3c1424483889a3b030c3cf83af073a028418082a5070a0c4a522c1b507122914635c47d1b552916820846f1e0924362f285db121a4d1c28f494d88e60e22064c5e50bb6148468e85170192378c6358055083e29147498df11d7a25341208ee2929b390463580c91bc601546908499037206dc20f807b006219942908d1d0bb6179428d894d091a3d12720cc6b1a42126445c4de79ebe1fd47b14d219bce34846d54de79a3a379a6f8c1b70372082c04380309bcf176c2f285210a2d348668e8a451d2614842f285db049a090c7718ebd010e3482635c5210ba617942768d1d148a3a4c0648de3075e0e742ed8c6b25960a7c00a80491b56090c75e8d21a432146a68eca451d2603246f185210bca174c0dc81b51be23b8c68e80811a4203fc27682cd25963af40248de69a3b37c47718a451d26148471a80751b5601fc68e4e358bca176c0dc81b501fe0b4c28a4d218192378c02a85211be23b8c6358a451d2606e40da808101fe10cc16683051d7a16146904df1948a03246f18521075e0e74175829f18d717940d985d30372037c06c805509d929160648de30a4217940db85d30372014c52292611be1291663585210bca176c28b80c91bc6014c0d981b9148a3b8c14780d8948b01d46d58a45048e3af26f8c4ed2595376e072851698d701ec6d58a451d7a03246f1852118d60a3c68ac2471dc5291629085e50bb64a545224c6b80a617940d985d30372038444684ec948b03246f18053041214842f281b70bb606e401884210a2e03246f181b900a614842f281b7041200c421085db029a1452064c521017231ac7088ddb0192345475e40c9948a36ac03282291be200d46358e111bae427c71e80c9010201f47908e67031e024443e92a1129238c63fe8f62819337c484f8e3d0d3229146d58035036e06e49308f05099206f40cc809110fe486c444808d01923d7c13394569be329146d58e931be2381e1288f449a2b01fc06182cd00fe486468a4df198d6384405c8df11d7a243403f803e9be33a4c5228de7848636aa6edca45091e36aa68ec2431d7929166358e110a4217942e980b909e6176c03a8d1d01860b4c1668ebd0a2a10846f38f0509920c0474982451e8a12045228de71e0a174c2f0804b1c7a376c2bc93ee9bb7127c690c2451e890c060db81b9060131ae69085210bca174c05c84f318d636ac2ed80e50a2e379c78284c908d6127c7a292872619348629085e50ba602e42798c6b1b56176c07285171bce3c14264807b0186108428d8ddb1d7a06dc1ce83ab0bc206e46f880310096013471e8e93048a3d144a686951ebe0d1c2bf832b0ad234826f8c665164e25342418f449bcf01ec02787ff093219942234ddb98d636ac07285210bca02e42ed80790186435c28d4c6b81ca14842f280b90bb631ac6ed9291007d376e63580e50a4217942ed8ddb0a350da61b492629bb7039429085e50bb60b3c56485169a6f41ec112833f0af531ae75e803500c2029407285210bca176c6eb824704863b8c749909f0d3238f469b80eb2646220428d86bf0f0e1ba42358c6a9a6f38f429085db074a174c2f0822b057a3d6c3c388050ffa200c7b3863f10623d7c2bd86330aca320c1bd8d369baf3af41258f449a3b06e40da807501fd34562f285db159214524abc6d924124c3218bc3170f321e5c4ab4b25848a00124abc5d30bb61914164c1b3036a255c0d981b5059123d65e181e917550c5e18b88f5164933be2fd83cb102d338677a82471d9d334677382471d812c9601f80810bca176c28a803f00fe01d435b879111ad229676f847f1dad0c5e47a83af074a22943cc87910f2a0b9429d88b9164a00fc65c86b709263b7c7a483171ea932e6053807b03852c9601f8dff1c1a2c9412986b6964b029c03d8e0308e2381a564c08724e123fe46888fe9557264c2cd49639d2e09447a448a5914a23d647a877b0efe1e0401f85e50bb6258c35b929111ad258e2f285db2531255e4ab8b9703e62eaa4abc1f903d62f0a47ac7810ef600fc03f80750d6e235e46b8ea904a63ae246bc24704963b7a45bcd0f1a820bcc754822b1a6522962f285db0a351ade01f80151b2e1adc6c3807f116e0e741d788a5054625cca3048a5916e00fc35b8d87010201fc03e8d931b2e0ebc1d288cf1b5e0b8415987fd1149233e01180250d7e4ed245bc03f0d6e361c03f8d931b2e09246d348a59b1a364c6cf85db074a0eac2f08db706e616842c783511a05225688981208d6f00fc35b8d9f010a36346cb80871b260ac41d280e5075e0b7c0da81d717651ade0728d831b2e00fc00a83af03660e943ea80831b260b7c1588b9b28c209240de8da70d6e36223eac44d0bb617840da8d8d0b32075c2c58bc08ca31b2c645464b8d261ba2242c7e50b2d0dfe0d981b51386272c0f589e6862f101c15a8be28593472c60e42378712070e11b8487038508de77c847b1e01070e2378f1c8153198c3328030814f1a7402784a3059100fe0e1803f090a029c1bf804b009a08dc01f824f1b92387c1ce83af014e013414e81bd015200fc061839d03660e9418b8b990f2a0be420a8ba086ff070c053803f036e06e41bf80308acf162c5ac437f812e06d44e581b31386198c0f589e708660dfc1bc822526d2))) (q (ReplayFast.packedGroup 6 0x1a7402784990b3e10cc2bd84690fee166a053c235036e06e405d82a10152029c9308e3510fd02a611a805f01760a840e18095015234540dc81b501fe0ebc1d284a90a0e14cc29d853905c21c6c18182c8862f161475641c3836a026c1c4804f03850a8602f85db0ba620141c28643059102ee11a805f0bca176c05d85170d260ebc1d284a70f2232ac374803f0d7e0e14062c2e9062102ee11a805f034a069c0c680c508d6025444b80a70542068405d803e854317942ed85d30bc20a847268df91d1e4e6c70f8e790206075c2c586b112f10a862f085d30af2176c2cc8c9505423ae47278eb11c421abc0819044854306d434a8567048a1614731856303ae162c66940c580be06942ed85e10b3208d40db81b9036a0a841c481c3014e4984062869508ea2ce211ac05f036a024c1c4807500f608d465c8896854306d475c8eb108f60e2211ac5db0bca0a8202fc5e50bb6017c11a831700ea01e403d80771c9e394c12484ac862f08d44a9803e81770a6c05d423580be06dc0da8de7046a393403b818303020db44a983171b563a3c6f180051bf612348384dfb8bb617842cb4de38bb61784050849d0b2d0c5e1bd8316846b17941ce85db037206d46fd8953046a1e646f14dfb80be17942ed807500f201ec03b8e4f048a12b673182a1919e147a11ac05f1b5608d415084ad06da178498d80a0895b176c2f08e63048a2aac72742a1836e176c2f081b50302398c1228e4f13264ebc2d0423592a606dc0da81831cc637141228e4f0416435c4c987ff1cd639c472b86b30542396c11a847124c60aa416684ad1bed0a8686b85e50bb649c44cb82cd093a146a11ac20b0ffe395c86b8e5b08e208d415092751bee0aa425642358bca176c0dc81b5046a03fc28f4dab836e06d43fe8dab05ba060c72d8e710bb60e942e988051cea20c432186370b1235ec41c8d7c9bcf01340d04dab8bb617846d582930b2d36ae2ed85e1093e165a02fc05f002a012401f81b30bb6174c0da8dab0c8606542098dd69bc71e5c3c0831727b64e3a149c7930d260a4a6d5c1951b55375e94e8b7a9b5706d40d992c49a432ce400240a9836e06e40544d15836e06e433886730061325670682451bf52ce675a82451e61017e02f80970bca176c94d487fa8be3b6c76f40c38cce1c6202fc0a7029e176c2e985e10142025c23584a7093a017c03a80790b3235642bc80c910fe1a7c0d0822305362ce47808e3901863c7259cc2030d6209246ff8dcf1dae3ec4713487f8bc2174c2bc85db029e16642b3858501861a5678e82451d0d161674182451e01159e71c82451c3d068614890f8819317842e985790bb6053c2cc8eb11d5a3884061c58b0ac6064464a408d836a032479a858508d61a54782808d1d26011c34880c31b56129c24e8f451e421abc1228ebd0342399c0fe8913243608f471e804b034e35620d0c1a528e24472061c0c31e42019c34a8f05011a3a4c023858508d6068473381970122161404580c30d2a12bc7908f0508d621fc43e921b25424d448738de68343161404580c30d2a12bc0468e93048624ec75e40c3811a3a4c2c280c91e6a126c703408d8d2a3c142c2846b01923cd40d080150066014c0268057018636ac71e808d1e42126c7a2819d1206243c442824b01223af40309271059a3842046c1a1009a36ac03380571c7a00cc2c2846b033a02440d08585009a113434a84af1e0a015c71e85631b560674033803308d621fc90d808d16723d7a0d0c5671eca161423581a11e8a032479a849b1e42129c6d580670ace38f40ce86951e0a158c59cc7f52076002a2b3c0c91e6a16140d08f45094e36ac24d8f210d2a3c142358f5f26a2241495090e71c61068610486951e0a16140648f35036e176c2e985e1037234546d5849d1e4234847af85770ac2375c59c8093034200c473394550acd375e0648f350b0a34546d586951e0a127479086af0d06082423581b7037206d471e8045047a241495081fd1cce01dc0188663044a06941bb81809a4334549418daa9a2b1b5468a8f21084237c46eb4d158d2a022c36a8585089a12ba635c07f129b0b34a2e48b98d4641ea34ac0c91e6a34540648f350b0a125479084a31b56019c2508f450d5e11ac0db85db0ba617840dc86951d26498402d86a5117238f46eb807f01063844733859920f6162c7d88f5f0af615945aa48b98d2a3a4c352805b0cbd1a560648f350b0a128c6d584a11c0d161634a88b90b0a3844040807518d5161645c86950b0a399c03b808518d516162c28dab1a423c140648f35036606d44a680a11bc6075c5cb81bd034e38f268ac94d1bc51616720814f0d2a039404580891a423c140648f351a2a375c361879f0b0934567208d151d79390645c8695010e01e4635cc6b1e4134860da83891a4212246d54cbf8d3232fa690c69500f611bc79046958d2a3d146908f05090e22e2690c6951e8a06e40db92611d26107c69080310416091475e4d21837206dc9308e930d2a3d1402782511b5529165e580c117f1253602a84e125951a565228695195636aa34aca450d2a3af412382431dc63a4c029828f28d11a560648f35148a413c78283af073a0e942e983ab0bc21b1493a894d084249046f8879f00a601443748e931c7a1a547af83470afe0cac2b48bfa929b032479a8a45209e3c140da894d1e41) (q (ReplayFast.packedGroup 6 0x358a01cc24d017601a4402803880d30ebc1d28ccf24de264a01cc3a50bb602ec4198ef51dce24ec72982010d8a082c34983ab0bc23bbc01c88030d66207476b85a11dd61ee420c858f0f5e1a3c03440bb8d8a082c1ba93b480d34c3c5b686eb0cf500e677a83a50bb6200c777893b1ca61b141d785d30bc211342108087159237c4645803f05ca166c920805500a248bc0e1858d0c6618fc2bb8d72806f5184754946b1cfd00ce0468037007201a405d83a50bb61ff40198723106a1e4c40283010c6e174c18085db01860e14321819f1941030e2e983010bb6190c64140bb8d260a443c980c3052206840b180530f26192c38e8533253d00ce3c986930bca176c1d285d300661bbc35f864b100a20c43a587170e320b4c29982970a2e125c946403380d200e43498ec10ace3dbc12181a10522058c0af803304423c24a2b832509123dac1bf855e80d317942ed8c6b054208dc3fe8123017608dc792805f054201a42f28c6b0ba6176c2f08e1508d600e40d5936103b2065c08a4237a432009432841d980c23dbc6e3934883571a4c36281a10522005434582208177176c39182a118d6179405d81238936146a05dcc6b0bca176c391851e80d306cc14b823701be015427184aa80731a4c02f83ab0bc200e41058c6b05421b146c3846b0ffa24ec40188051b6e36343dc8dbb00d202ec1a493af26d208e46cf8025119e0aa435c89490cf636bc48a86eb103a25c439440bb80be1ff46db8039100636cc3d785db100a36ec49d8d8d0bc2166c150846b18d602ec04388cf1b3e36bc40e87da81774d1c48685e50bb649a428d403980be048c01c8d8d1b1206446c985db074a0eac2f087fd0b360dcc6db83510b1a06a463c403980be048c6c68d930f260ebc2ed83a5075617843fe859b06e636dc35d83510b1a34e401c80bb119e36bc41a8d3b0e4a340c07d82e88073017c3fe8db7006601646cd803913a1048e02f8d930246017c0db81b50ffa427c0d18db71b1e1aec0d5834903b2366c6ac8039008e00540c1858313a107660db81b300b20ddc0a241ab8bb617840da923b030a02142cb412380be1e4c1ce85db074a174c1d585e11b12048c0b18d8f0ffa200c1a38db30af615941958d27100a36ec41888391a51058e02d81a08247017c6cd88030072017c6c48045082e364c10187930d2636cc34692ab120a242c4c187fd1b6e1aec3d793c7129e0cac37583171b1d00e602f846b08de0a4c6cf4037811a017c0db81b5006e084434f81a10522015c0299457002a00cc02d8221064a00e409194751b4e36246d98683090e08f42b1890b243e491c4c193bb278e36343d78db706da06040c5818d24a1048e0b18e391bbe3d34780819d0ac61a34091903682c7092c2498dcb1c423b147569351033a161201cc08d006e1a7c1488221064a515c0d0805b00ae15f4019801500a60844175805f0bb6178416a8c6b1326166c01c81d902c638346fa8e191c06124c0d5935083b3398c72b8e1b1ce210cc736416382c616347a88f111c921a0c81b81aba4424eea0b1c1ab036606d40b18205040e2b0c5348a9b078e076446541638d2a39240b18dee8d2b01842be81b50d2a38e47228e2d1b82124c35693510ac203b420b80a5121e334c0ac88728d2b058c6ef8deb1ba610ce249935106ff1ebc2564163832e018405290271e023c3424993b924ee024201cc5db0bc2166c01994751b12360c6c68d871b6e105c9dd856302060294034858d11362d54430403780be0b2401b805f05aa31ac6c38039010e1f546cf403980be31ac6c382d51b1a176c2f081b5132636dc2cd858d274500de02f82c905aa0dfc01b8163010e3c742c5847d1d1e00e40cb8063254d058e02f82c905aa0dfc01b8e8f0072065c03185db0bc2264c7a8859b02c621f4048846b08fa265c78e41638b1a065c03192a1111e4e148738f1d15924ebc15482cd069210cc9e5816285ab06dc2ed85e1036a020c1b88d54806f094402f82c90d2a1ffc70f819d092617942ed85e1029e00dc00a8055132648646e4859b12c60b547438ac9132e0b3424a851a85ab0b544a68df8806f018c128805f05921a543ff8e1f033a00dc20f84930bca176c2e985e11be24e6c3578dc703f91ffe34e841f0926082c2f281b70bb6174c2f081b900b237c4018939b01061abc72681970b1607f448b924724b64d6422584df09611a5612884930592176c2f08695010e4ebc88689930b3639346888e9e8d2b06d498345858ac6048a11bc1b3037208da2b3cec104863a5a180cea504863b3a164c3010592369a256c871278d10ce70682511bf10dfe73182511c990c5e148871886030c0475c82431d1d0c0612582511cf10b266c982451b1d0a863c986c50c9508de14b80d8846b1a7c14d82228387389c2b18ed2817706dc0dc8b03160a00c2053c4a90135017e2ed85e1036a017c0d28235014e082c4c987ff0b3602ec0e18997046d070e10581b703720254219803126d20de41bf40bb8d8a02a61be9368814f017c0d285db0bc2029c054940305b902a611a80a708420c0402f81a7075e0e942e985e1036a02a42bc83170176127428183890a02121c1748f491d7238e470682bd0ac62fa205dc301036e176c2e981b9036a190405d8389012a00c450286351a4102ee24084871e6102a611a805f034a069c2ed85d30bc2) (ReplayFast.packedGroup 6 0xffc39c82d519ee1b3c4d44de382da1ada052c0a5058123160b488c49bbf01d404d4dd3906e1f9ca1f4dcf8e02095c13d4d2181ae34826e5c7e71585371e02980dc9b8b0c2c3d44dc182ca49ca1b3c0f906cd0afe47188d304560afa6dbc625106536ce3dd83938a9a4c4a15cc39305720d526d7c0fb278136ae0db831b23d5358e07b8d62871704f41c542bfa4960e4c15f4d9784324b326c9d2e9002a4b926c7c7af0959363615287970539362631491d88bcb06e42f285150a36116c07f4d87a42e1c226c1c12b027a00c20b5c16b0d6d35f63018b389af710d42784d7384aa0ed21d7c3a907360ebc1314d6381e200c26acc42328d935562e091f7030d34ee18e87b8895b12b49fa4b7196de2dc433d4cf18e0233c237bc4bd0ded34e618d803092f3180c21a89790aed34a637387a29a43181c0e94d1d825600c267bc2e119ee0b9268ac055096533868e18ce103a1098e8ff8263076933261ef83db1991344602989729a0702042574cf780fe4da2670c05101b9337e1ea8cd183a2470c02892e499730a6c1a34cab9096126a650c31d0769325620f84210951250e4a18346885b108c2164b0587a62c12645c3d3066639f263cc055089531ae013818698d301e49314b39886a13b2582c29f16070ccc1da4ac38c52100441a4a9b8282074a3a2c7450cf51f5630287d494d3212c9144a438a664a124e8c8d104fd265e029904c911b0f5444649798bba13b24b8c6ff281d258e0428030929b21c4111804d0965252621a857c92870ea415247eb83820a9412d83108fc31f843f5867a92631cb4399867a92370f548e149158a761eaa487c61f0a3524361e983050436096c14f472f8e5e1cd433d48d787d65002467c46d1485048602181208387124c0e148bd894e48fa05dc489017502d60d980b4916f0f049de41618da20582452c48727011c8600b872091370fac9ad46958c0a1a52328c4b90ca102b635580ac912f019c68e44798aaa50e2165c54d286508f623c82ca8363011411e41058362041212cc20504b11d6e30a875a8e530f9c394455f8c32157a1d5c62507550e3e2ff838e912b17cc9ba489189124d42446c60522e522260388948910b0fcc93f4881a3f64a4a43fc1b3128521f60da893090e70f440e746b78c4e1ada0d5c6a1035521c602d888c90cb1294a0547ff810e265a113c05b044d1f8e1f994428fb7187432147d5a386074405792328ee704fc0e9475b87da2092394c61122111c3e30d83fb10611c362ff85430c7d1ade1fe80fd03cd1a560a086578f9215ea328d1db09dd192e1eb93388c6717440e945858e7215d642580e28acf05f49a5455f8bfe0d3629a863e814b472441388230b8a0d34476403d814a00f444a44e38c3a217432244a18c521004418449b8e6e038a24bd1cf071110ce17082e5015e48921d5c7430fc620b21c7c4b90a6a13ca1bfc53d0c7d0dd63f2882c86b701fc97043018602146a1acc73d0cf50c5e29b899086034ba4040851485ab0ffc39c882e85431f8c9b14293880218a407188310e624d8a11bc12b258d08d620093d484430d6c1c7835883b30e342e441218aca0cac09041c38d0608cc9a841ab80b215d2056c67f0159068630184b9063d063e7c382411f09057e0f481f11755048e2999308822b1c5406d40c98f221c5a061c025258502ee0ce924e812302445c181191739024608e811b16f501a6341842e80bf125466f403f892a00e626f82a680670234019803900be235c0488063007e021c01c805f0122018c01f88d700fe01a2048c0911dbe094473f409184a651da034c05f0bca176c034851e80bf00e402f86b71b2e369c0318cf680d31bbc01c83ab0bc2235c3658d5d00d2094c1268f1d1c1a398c747841900ce1a7c031803f1bbe009400a8035014a4af41128223067e0d041338e390f72063c0818ccf055203ac44893231112219448a888128fa195c68e809109823c0423582a680d300e44528e531dae3b7c63482510d5e39fc228869f00c6246c01f8dcf110a005401a8091117a063c71340398ffa030c01c8063007e0054349822500be1adc05d8eef048e3b2446786c506ee01a2061c03900c600fc467803f010a17942ed807d0a3d02ee02f803900c61adc01f80bb1ca637141238e4f119e021c03f8e6b1cb637dc23e892a817702ec1d583a50d8a0dcc2ed86bf106a00e43498063007e0054112805f0d6e1b141a0909f0d7e33441d783a505c21b0c2e985e10dbe20141c0857b26b233849bd881d116d02ee01c8063007e00544b98693044a009402f86b70412176c1d285d3075617842cd8805213e233c1a088310af61ee433d870d0e1e192c1ae8377070601a46688ce1103a02ec04080c9048e0d4476b858f1a7502ee01f845b011101a61d783a500fe0b9411c406380a608d201cc05f006e1b1401c8d971b1e24ec02f88051b7636342ed83a50ba6178440187fd0b3636cc6db88310b1a018c3c8877b1b4618fc6d78633103a35f2031c05f0b1a20146dd85db0ba6192c03180bb1b45018e235849b0942367c6cd80711292011c9cc403980be00dc36285e50bb6174c2f080391cfe24ec7268063100a200c3fe859b1d323a7c0cb858d00d2192c23580c3093612849cd875b1d05030e75285db0ba6001405dc63f0ee618cc6bd40699d4a176c2e987910dce001431f848f0c66)))) (q (q (ReplayFast.packedGroup 6 0xfcc91f535191ce26bc97bc839113509ee90a827a9e1b0dec62392f7181e4c1c5ec821307a206cc95a831517b220e4380907b20823a9c8938c3b1e1a31029a5c3c525ad4d1e12b82c0a673084c17d906c8eeb1c941e38774a647084c17d90f0a5ef4bdc987cbc3175607a4983c38517214bde313922b188e31245ff83f317da0bd439283eb06f6303c18a822b247d02ce05980e8a5c3226c96bd20312e14b2e9018816a58b1a6ca1e8716a5870c5489752b5a616433c0e542cb8c0a0b2a953c60503a14a1e88492870cf54a7e08683b4a53b18142bc529981a204c40e5436f8802393c1738186821b0dbc08640b389420f4420086290b820db4747911501c606cc404810d076a02cc14381cb05ce4992110c22b058647c411052958f7a04747cc5293809a025a948c027004203fa943c0c3005603fa535c8b90d4629aa93bc20f005a008c0c18372821b0434939c7b5064549c604b8ec89e230f9c3e98f1125ae492a872c3c321c949be915830ea1cb17d4872525f823a425a92dc7bd02264cc22e2c60702621712928c9010e51493e1df8895249b479c952523f8b82473c0a780e506a647c416151d3a3a60b0a7dcc2571f7148ee0ae8fb0a46f0f5c690522fa4560c323b9c60507ae03443b9522d87e6412a912c2451fe548861f38f109ea3188c99b42279106501c9858227219e3d4290fc2bd2265485e1dc83308b8b034c0e642b9a392171415c408988ca0222904c3bf102d47ae02a92e4a36b46d46b751df8fbe154c2cb51db9f9a11ec7e451738fbe1fa49c9514d8c0a0c7a0b4c36702d200c23d9c6cd0f6544be12b83c110d503a61e880e89c7b0c5471e4d6f878a20622a3c61f0a8e243a194d21510d60ca413d4cfb8f621f2a678ccfb0dfe33c267dcd6f19f544a631381b323fe181c43f84b923ee380a88dc5071321445e2839114a2271a7c38b51098052008c07f4dd387f6374a26ec6030bce13742bf50ff87c643fa3dbc7b70aaa0c8a197c315065d02ae2e580aaa1d30fdc4d445578aae1ee286fc3fd01fa514286bc0270032036a83dc7bd0be6046c9984f118c223c42838c7ad0a0e1e92826c3c512e1411602480da819f033ca25504182ae3ec26b9cd7311d90e56a0a8394906b0fec41a50378d8619ea712ce2510d5409e1fd87e705bf213c41842d98452039416f40b385b202ca807c72321bd09a613488ec9f730f8c3928611222d3ec61f387d325b21ca2163c69904490b0e1638391058535ee2a08d7a9f5b3d142ee92849f0f0474a134f858f8a1f0439f4f6f8bf604749cb464d80b619327b5c0190042025a7b3c7c50cf527f602989fc9ec700a400d80da8e8b109420f85768e7f1cfc3a24e579ebe395c06e45478a3e115c2a346f18de2147a7afc01f002a03727adc049247d3d4630184f50bba15fa7a6cdb5101e36b26b7c7071add204e13080cd274d09b613688129c5b115c30f8e2c9e9350741714f45886a48b279fc69b0e313cee58d883d16e53cd6106820b05c13c9625e831e85034bfc1404f218d3e1c62788c7d310511d063a087470cf53c360d0871c82f305e40b980309943202c6504ed39da60b9237ac60324bd02ce05986f48717181c1ea838a9e1315542f34e038c4e47d47014d1d911a0f540d98607202621fc3908d1d12353c1628d8519097a493277ec3fb2809381e3138e068cb702140c342318bee1bfc40c40a587d6234c052422f846208bc32d42b987c6472447182b911d937e61fa8df89df3213c72742c587d61c941624ef587e6473a777c60309d91f0e3e387c312613bae31393569dcf189c8ec4dff8a7637fa771c5df0ba215e26fcc8531bf13b7e468827882d305a49c34ec99d9243a48978fcc9d933b24125825121a13b6e4b3895c9daf01d403c82de9da71d1c9b482de85370a6c0e94ecf9fa644cc12190f085170f4c199828a9d933eb41228fb89c83112c1ae8055053908661e982191c813b16365874a8baf175c760c0cb016d3af63e4925c9d730d9c9c34eb588b21462758c5370f513ab62a987df0f8634ea434d3930dee19ea12cc25910d13aa607187fb15853a7e2e8891a9d2f11c47f24e9383223e6a145c28b0769045608a829c9d1f170403e91ce9d0f0f4c09e80d103953a0e04b89530096072a73fc99b23921ca273ec1b503c6077a73cc5cb0b9e147a738c4571cdb187c28a4e6b80920262710ce211f8918ce1e98c8b051e0cfc3194e6780ea025c00b80fe9cc74c849e84e5f8ab2179a01ec56500790d6631283ab06b220ca72dc69120b51cae31385c10e56473a72bc019030d394e03c93689c9f1f9c2504e4d8c22226a724c25b1c1939161fe91ea921b1c4c4864e0d87fa3832720c0d1053938f60a98356922b1cdc48a4a9b8c0a2a6a3e8c7cf0fa2253c9f14e398a9a1a5271ac0d70c0e2642718c6230dce14ec22b84b10952013c04b807701f238b696085989c4f50a41a5926301061672710cfb7048a400270dc84716e138661d483469c2b18a407184a10b82473c39187cd029e03948ef48358fde20d2708c737106917162e288249c1b1cec91b4e0787420c6c701c367239d0ae615c88229bff1b9c258472b82ca0d9a149c0e30e560a4a6fdc3a3054937e639b8db69bef01542bc4df580ea01f40d44df182de117c2ce4def885213526f5c6270e7603f49ab4de7841e34e2367c30504b6) (q (ReplayFast.packedGroup 6 0x1e3c77a83770e3e3d249d7869f26b51ade973938324e90ea61a585670ffd05860b083330c4e3bd41c192d282c3189c0da833307aa216440087210f161e841858d5926ae146c28c86b707fa173c2f184bf02c2021417491ff1b060ea41a38dc703a51c861c187fb100a200442c83d50c4e06d4199874d270e48ac90e8789259245a425c93090e4202149d351699e1a250c31a916b22ca45a47e5915725f31ab40e152c98c4e473c1d09387096212cc718845b10e24b241a3521d8f4e14ec90e81fb171a16bc5c44027804e006406e52e3863a4282837d3611c310cce42c83328a1b082497143338a1a0ccc3c5872d0e661df41c187fb10024b4c98383d320de0e8c14f820904360cfc48d85cd1a7619ec88dc9bd03f6279a837ce8703660f4c837829f038246bc1d8820d025607247014d9787a60a7c6cb82a29c330f4c70c4513a396404c983450d90b20ccc3be87890a262234286878b0a221cec3c1814d1bfe4d849ad450d8a1a180c777844125f2446a289c513205b21641c193068a270ccc28985110a1a1e243be80f301f221641c187fb1bfe40b496993a787aa181c1c593a328924e44332932ca72f0bb45bf535b9e1a3b227b3cec906723b846cc8a9b84963aaa319c5d90bc61452278c3d51535139e104820d1b19057e315815e86670e0c199888d10b24b4a248c1f713850cce42c8383260e1244199880107061e8442c84e70c65035606a850f09e118ce313842d01f203cc31992d29cbf3d9c5c4463387a63a1c6f3863326b60d1a319c1b50c66077472f433387060cca37bc9f50a4627b2199c859260e201440087fb06ee216424884e70c4e03f407980f924c632e43ca850306664b4a369d0f9272d0cce0da83d31d0e0ccc19f812b03820a7c0e483a30762083470143338da6189c1e9891b039646bc2e682890412086c19987b90b2e1bdc33d85e526eb07ec4de4cb98f4e10b49698e871bce32e49adc50b1b0532e61e98cb90395397e104828f1cbd4d467b1829ca0df0f4c199833f1236072c2e8906ea65b360c8e14c818a463202971c20d053d27a634f871e89230e0c248450b93d216bc4fb449190b2142c42c8491260d43e62da85af1719124624884b90a6e189c28a80fd10b220147868ac90f4e4b4c1c590f91d9148765c385b5182914165c385b11831124642c84e70ff612442828503205b4b4c66f85cd1d17165c6a3c5e503f62e242d48b8e89232164983880506ee2164273862701fa03cc07c842d06163c34a0f87a71a8e12441ea8d830396018c7644e5f87aa360c6f393509c6b1be4019431b8aaa0c6a6a3cd470f4e4e648e58c8101fa148ca0f921d1cbe3f2a6a3c78f1afe037c9cc8c810a4640b48b34c81974a07e460b4c799a9a2ec24a1ce8b0889182634b93908bcb179463f85ab1a8d17962d885a31901139e2738dfe8a1f016c4a1450ba65a0c2a0afc15f16fa07dc5cb415f82be07b45bd44e9978e07c45ca44e789d24e9c63c8e350f3a1164040850f0a16108429d884b0c5612cc18283d310b214ec1c183770ff62004273910926ea4a242f2840304364d6a273c3d3036a03cc6f393b1068e4b8c0a3810b07460e9c2f38d8d09ce18229d8c20904360a14930855710d131e671a84e90f3a115c287850b0a7618ac9d383d3060a005c0da8c7909654e9e71a885909d20c2c07e91caa25b2df42d88bbe9c6b13a429d879d0842020489688590f2e0e0c40084b31c6a4cb607e93069c6b0f541858e3506ba112c996866501e6360c7038346a25b12cc745c3d5027a01540e544e9870613a272fc24b225913a642c84e925a531e600c86e7289e182463c805b00b220041a34c79875a0c7472f44e998f20f5429d86e70f4e12cc745869d089613a40e853a38c0e13b263cc38b027a0f5429d86e70f4e12cc63c81ca847f08fc2cb49b7888e006c33d44918cca1242371c69f0dc50c6e18d89b6a6c30cfc9b0539b97620be45dc434590e215e41a28576802f005c00a80fea73330540fc8ba2a72f30541798be4a35f0f4c8d7538f8d3a110a63cc69d18f14e160d381a511814e0603d804d01352c0e0268dde86730ce45815375a65a0f4c1854137826e049c1b352d3a89a2e840fb8b8692870f4c02a8059128519a623486690ab1386696981c1053e014470c536582da1662816d02d099e455a8e5d1cb03f207cc5cb53638a9a0c7c27c85989e1b48fc7865361854e0d042be51eba3d615e269cd1ff1a720ed2786cf0d17c54d6e6508868a61f26746a6524b87c6492a983d30f260d4d460e98031268f1734088530f83e207ec5dc530796fa07cc5c34cc385e60be4661529f8bba147a91fc2f305f22f227b3c5b1184931ae00f8c6a9e1b0bb45e74efd8c2605740ed4d218f823d9a3a0c51b0bce153c3a048cda7b2233444d4ca3872e20c2160cf0d2452189416047b585da4d1a160c3f510621f34651872310122ffc6238bed05ea0b040d983d101662f0c0d783e9078a3bf460783151132492c12a825711ca0ed45ec899d24e61ed40848d21186608c43de92d518750b066238bed05ea2ffc1fa88310f9a328c39188091dfa303c18a83e30456492c47488d505820b0c12a825701ca2f641e7930f1e2306d494f81e69e1b2ffc6248c4706f63c348878c0f062a0f9c5f6872505ea08ac7888c410c3e48fc5e1861526a20d4c0a99306a47f) (ReplayFast.packedGroup 6 0x3b8201ac5e30ba2058c65c84f2801b124c96d92e31e063d8c3648f4b0bb2108410485d1101a178c1d986a50f663d4c10d8ebb0d5221c4133846b0aba0a9c326803f00223d1c6f086ed06823d3c01a82030ab6130419287af0f7e25f44c0894f1116003406347c98dda1d3c3844659a5c64b6c2358da91b3a19342ae86590d021f246da4659a5b636a495f88b90cb24b8c6ce846b0aba156c326832526b625a44c187bf068236d245cc20925c63674352821b1b2a080c7b186c91b62176421085d1101a178c1d987b31b721aa4235805b25b636a42468da5007e4d6c6d689670dda23c43d788b91b694d6e7b186c91b620a9c260887104ce1a9496d8da907620e7c01f8011054636b48c0937ea6a71e846de533b9b2a09246cc52e3890e4b8a2c3c4cf0b0d4b9e7a68dbca5c74b6c2358489270236a296dc2090d3240da80cc03b2031086e406880b0842086a964c6fd000e4db284ec05721394b0623893f4a57f12346d2529f8d06122c9a952758d923c7a90ec80f1ead17c630a85f0a06f20344058421206d4836029828f25c93c863cc8f20a35f133c2174f21901a3c82837c6c91ec641ba8c0c80d0e9a1d3c6d68f2185223c828b5c5011b6145a68b48d9d08fa3bea8b4c46f0912368287cc487091a3bfa850d1cb178630740f58baaa0df140477f505f8fd2165a820c47b090e3bea816ceb700e63c6a7b1c80d1016082420f86a50cf53d263438561098e10aa782c6af0d623aca77ec6830d023c3a75ac6a111b13a7e421938c9d171c043838c349cbf0f440e54e498ac21a343df4e418b121ae43ec4e1988da131c3448451000210ba70bc6bf0f061ba26f3c33f2615371e1e78309082937062e0838885bf0fd416f4d598c3a0fcc2e04d478972385a10bc0430d1e085a4fec34113f934f603b804b275934ee69d8ff10912460269dc46f08fa3f8a688c7ed030132e6147887098f7065c2c585ba92d70a3c6884935926a164235ec6bd257d252e267804112d6252a50cc047042d26ae5c9808f185525ee1e892a692c733e43838d688a4730ac2918c3492a3377c28f49478c0615da294c5291845243e4a887fe837f15840df488187720bf4380888091b317f48e64581a8a61c5c406858091330c5482048698a724a2a3e3c3fd0c5244542e081651ac51f0e17e84088f2f189c8ec8b9e8f2b48ac8e5472d84ae4b6c44d428b87da076a0a0c1410a3108e60d9828b0ba208e2390c60528651c4e1f28efc825304a46e046d38bfa1f6a35bc3e3113110ce79a84328d2b0efc46c465b87824fc22abc46d1431130e03e84c2867306cc19f8e9f0671143e1ea8d831bce0d1a16bc2d71a7a16c463d42d78b6a16bc63f40ef8fda165a073c7c90e8a039c07782d70af9142e33186710e3d14261e48814863705c49ce4127824e0c6a278c60d0c1e2f1a22dcd4d179d0ea62ec85e30a350cce30f8598863b175494f4085810a11a211bc01f002a036210dc6d10cf5058602a84468283243c23440cf819e40b209dd0f91cbd04be1b8859681ab09441219140819f04bc0b083330276033c3e4878b07a61df428687890c4e1fec06a8947261210842848eef087e24c470390a081ab41bc9b08140819f0ccc0b0812f02761e2c1e9877d0a1a1cb439987890f06189c40087fb019e4c24960851709ce34ec211821b0cf5033e400833302c204bc09d878b07a61df428687890c4e108411b80d5239e4e1c1d180850546033c997423788420ccc09783830ff60ddc400816102761e2c1e9877d0a1a1e0c31384e7043624c418e8ead0aae196c0f0413b8f121e0c6ff84b308ae116c906878b07a61df428687c30ff60e0c11b813b08764b8c49842378a1e10dc49893871c0e155c4d5413b8a1e0f4c1ae8e19053e08dc8d7412f86660584313935702760ea43ce87a110b21e5c313851b0bba04bc6ac88010ff60e0c2738d3b0436351c2858f0488cf02b499d889684371f1c10d43a98666058409d862726ae20041d4812f26c21e5470c8141828246ba1d4c3830ff620040b0833302762164313935707521e5427384670a3e177474544e78a1e1112233c33302c204ec1e983a90f2a14341c18805100221643138d591a8e3ab4231825f0437086c353425f8cf6097c43443a9870620143fd880102c23924199813b10b2189c6ac851b0a321e9c2ee84bd097e0ea43898d3b09ce082433d84671971139e3698ec8853723f4204423987a60cfc14d413b8c4e4d5c6ac83d30a763ad43738dff0a3612cc22b845b0bba12fc09d835d04721e5c40083770a1e379c1a3926503c108e611c87a682771f2409d872084731c4c1e988010ff634ec9c98209041e083427383471c8205047b1416189e21e2c399873b0f121e0c3be816110b20ccc31386b706ee08e4786869526121cec78685091dde21c47644695a6c23b22278c16110b21adc313833326ae04bc313838309e2147c2ee869525a513c61c192d30f9205042788e390afa3d7c82f81438cba11a2097c6271ab21f240da851b0a3217742e785e3097e1c842bb8143025e25ec9c3866512c51ade0b08627066614ec42c87c90dce12c422b845b02761c8428d878b0a76189c3e486e70962115c22d813b0e42146c39d8459096610ec4a686b726b51c862ee85cf0af504ee09d812f13564e1a0b0c3330c4e05843be93570f2a146c25e85190f2e))) (q (ReplayFast.packedGroup 6 0x1bec48c896110da3b5414888871e0d0a46406869f05221c7a436c00d04a61dc46ce92831dfa1b62431c6d5000211343b78d9d04963abc0a686328edf0134053c075014d1bee03693d28db7053428b465f8d7e18ca27ad2bd0c65119e406880b04121a6433d86c10dba1c5c00543718d061a347a74189851e0622163c041235d07f638b877b0c65039e26384c91c7e018c6e140bb8dce3252000c80b023e039c05d8f03000236a40068f4f0ac22244482890b2542491c8738c7b1ea639941b88ebb048e3b843fd8f211ed63d5a05dc6af0002003405d8d9d0496094c7578ed51d8a3c847858f07015a256495090e703fa3c4c1b88e588177202c05d811f8d463d941a08ee30f9502ee0738001089a12bc3578683001a202c2e885df0aee047c37c869f1e42161c05d8db512d6362c2b0824927ea2ccc6ca921b10da256c7468db0817720241298eed1c5215840e180bb033a35843a68839070a2294a0b8ef6823f177c2e8857701ce000422684af0d5e1064006811f058e36d41298eec858f0b1c2b08b2d101e119c6de8d990ff61d945b18db888cf203c34182530386224477b86fb120a1fec4a787af1de10b1e6d682531dc9047e3578001023e3d8444b8dac823f177c2e8857701ce000422684af0d5e047c23382c71b69119e00685e30ba2158440784670e021bfc67584f51aa5119e2b081c326a6357a08fc5df0ba215dc073844d095e0034762811f1b6236d48c085611abe3d349a9411f8d5e003408f84671ed9047e35781c30e9a1d843a782cf1ee61fec36d4001a506039c2e885df0aee00047818f4f0d1a00346f48e3b0362242c923811f1cca162c64740018bbe17442bb804d001a1abc77e80011e1e197c0fe911d1cdd197e0068913243606c42dbcde91c8d000677e86af0bbe17442bb844d001a176472980010b6e053c2c581fd0b32245c48c924712c21b643fd865f10c609243b78ed090c7202476a8ef70ac24eac6bb465f801a3bf435781fd1232258436c8917248e244c90d858b0bbe17442bb8f211bd2197c3b08f07191e38fa2dbce530bbe17442bb804d001a16dc08f8e5100e637a470e88631205000672985df0ba215dc4a080010ac2159472c8e2f034a4272000ce53128201340738e41000216de88e8e588003162400685b7127224dc90d92a1255600049a445b7801a16dc6694e41a23a39ca69ac5891d95334e026800d23c216ea2dbc80900ee39cc72882490b1239542db88070c56104c3d0885e9283176422685df0b2e1abc2e88577009a00341d383ad0412053c2c581fd06e6245c4a08e410ac240f45ac929f1a6a054c0108eb919a539067898eaf0f5e0d447204e538d5e003403c8911208607f448b8941253e15842b28f131c5e1ebc72083491ca619742c3529f809a00348f0903ca0873bf44888079009a003488e8e731cb215848f0903b8b12492481d4f6b901e3d1a762c78d059d390e77e86af267937a6026833f034e343e7b5814a997f003436c4b638d061ebc36c895b24364a7c218842b259236b25a9c5d9074e3702501d33d111126ae4ad80ac89eb0a3c27a42cf901a20241678ec492d736b47908d988d1744746de465f9ef63c649608e4a8b0f015c32f4451a6d23b42163c24b1d8d039e22880e70d32203440582090dbe19ec2ec844d0bbe1f342cb85891405039e07384510b0e1a64406880b04121b7c33d80c3003a0b1c3fe868b1de2091c76548979122241495088968db700347858f5d1ee200ec34490e71226486c95581b11eda3d9472140e792d61e7c79084510d32203440585d104121b7c33d80c30056007416380e7141e1b6c4048b5316c61bfc78385630ac238fc7b28f608db720e436d89818dfe27d236dc8051ed111462c38699089a00342f185d91972114436d879f0a3e20244c080fd07112606188838513562f943928c2c8db71a6465c800d07620e9c36d893f05c22f944048c2d0e4a30aa36dc6db0d320034406880b041227b433d44518b0e1a6465c8f0b0076019c0068209071226047748f210f3e32fc7ae86a90d1248ac228830d12260a3c90d91af1bd12606406880b13da091c33d86c51d85161e4c086990b0e03243c88f210a66366434c800d07620e9c4048cb9127e36c46ca82e10566343c6868839100a36f22c3c58713031a6422685e30bb2129c65c8b030a3d161e40185871b721fe497345879b6a367434c844d001a203440585d90ba2177c10487cd0aee165c2b085891ab62d6436f867a81932034064400d801a2604326846b0aba427c2c34cb98d7e410a4b5c6570bc61744790896b09e9195e2f185d109de018c27645878ba2177c32b400d9972161c0068da908fa3c7a65cc00d0b0e124c23d8da09303161c006916891eb057c47a8b9092d34c1c5c88c1d03de2f0a45cd2d3172230740fa8baa8b0f00340268969058e19342c390411e3d161e4b4864d009a0b1c45c80790b0e11bc4788f028b0f00344b4864d009a0b1c112869f043e0e9c45c80750bb201dc0f385e30ba20a3c27a898108e23d1c7078e650b0e37824c0d0411e0525a62358383014123c675782491da922e6026846b0135196624684751e3d0036235800d27021962343c3b1073e087c112869f0545003697192db08d6124c781864d054e031c0b180351e8e003434383411e9d031e96d82090d4a086c01fcebb048e) (q (ReplayFast.packedGroup 6 0x99c77f86831b02003408f8eb7275e021c886834906d639847a087af0d5a001c79c92191dba1d940a8c6d912b226242c687d8800f1ab43d78683082e1bb43a780ad0fae256c4ac8821103e259490d936d13121f241028007040e1f6426284cd10220544218411f80023c6c0618f3d014e3bfc08f821d03fa4b6c799824b1b4a01ec63241fd823e087496d8f330d621a0c210800d0762178c1d685df041238dc9fa921b12b61b6405687651e72092c76e8da50a220a3c03d80b7223a230208fd2db1e661ac41018683082e1084006880d0bc6202c1d985d90ba208243d985870cf63d0471b86c90f5e4fd48e38f388187202c08f40a780023c6c96d8f330cae00340538ddd01d63cdc06187691e7903ae40689e881873bfc34182c72436256c26787bb0ba2177c4078f430ff63d042bb86ad0ac211da053c0011e364b6c7998eff001a018c029930b1e6e088c19286a31e7a0cfc71b84ad00061ebc3b08f410ff63d0a001c68327ea12b490d865511690006006844d0002195c0fe8003014e3ccc357868301863cf41b88f3701d6155c6ee930b067e38dc960921b12b614c476e87650db114c622685e30bb214c22abc0010cae07f400180a71e6611340618f3d06e203ac79b86af001a155c19f90ce8aaf1a0c163921b12b6133c79e85d10bbe38dc2bf856908ef33b438086d886e30034031869f05223b7412982491b4a3adc02689110b0e1a1c7a088631c6d03ae13381fd0002000c0538f330d06003479b80eb1e721bb43a783711bba133c233cd87058d0dc600180011e6e029c79980eb1e721d3c376844d0cae07f40618f3d0d061abc20c800d051e3b743d382530492369475b89111e821ebc056895b26da12a459e40eb8006000479b81fd014e3ccc34186af001a03ac6ee828f1dba094c12487651b4a3adc48886cb1e8235745018e6081d7000c0008f3704ce07f40538f330d06113400685e30bb2010426782c712121b6c4458eb7049636943b7947d1c15030e341800d0bc6176435180eb1dba0a444cb8f371bba133c163890912ce1da413387c91e721b6c75b824b018503ae12980c3a5063692053c8030002000c00686570d32029c0368f3905223b740318ddd1256382c406880b0412030c362807f26d219ec00e84768187000c0008f3d0cae1a64053806d1e72203438b878f1e860a4476e86f903fa00341d883a70ba220242ef8eb705c20acc84f8e370afe15a468c8d0b15c6207423340a780021134319800300023cdc34c844d101a0ec4405839f04121afc33d801d12e6089405387870f060a8c7a18003000227f44078f3c814f203440586bf0186178c2ec88090e96145c0a682d31d6e3b7412383391b49000e0fe80010cae1134006880d0bc6202c2ec88090412244c00186990d7e030c33d801d12e6089403680a70e96145c0a682d301d63b9475f82471b5a0ce61c1809681d7131c4fa40a787620e7c3c382a3014e131c4a040a78f0e00742e88ee5112e053475f82471b5a254c8f292cc80db2034794400383fa000c26384c900da3d1c0318de080db01b448981fd000613244ab406d922607f400184c7099201b43a680010cae00341488f471bca265c90686a31c26390c37d406d8002195c22685e30bb222947a38de50a62255a001c91303fa000432b844d001a000c452806d1e8e03ac770876b014d03ae4528f470d1200341678ebb112e48344678de080db000c0008657089a003403680a78952355a036c913000601b416780010cae229422685e30bb21d8c75f824b1b5a1dbc28b406d8002195c00188a5122607f4226800d10da0534053930d120a24249508927208e14b43b18ebe8007244c000865706e2000c03182911bc22ccc0538dbe80071d3448981fd0002113400683390f1631ec7a38ee10006383c0a68ebb048e1dbc6d440038d1201b42968557124a248c001896524364a844478e1901d6194c176870898f7244c19c878b06e2255e000844d0bc6176428b80a7800211340a6895700a631ec7558253014e365263dc053000211341258249014e36624abcdd10492373219cc3711226000432b844d0bc617643d686db12ae2ccc19c920d1b9a092c3b78d8486730ec41d38dbf051e4c2c19c80de966711342f185d91bb5255e22685e30bb23784298c053051e4b9428b43718e9a244c0fe8001089a00342f185d906e21b6c2988f471d761a24467d35d058d14c60fe800d12ad0dc60fe874d119e010448980010cae003434f82910efa255c7708f5706e2383c0a68eba86e307f40008657001a174440485df048e36a4941858706e23d3c2bf8e3b085e15a44848d6b124e20ec29849578d5e1a0c4ab48cf80da233a596ce0f1c0209246fe49618bc6176436d49418dce2caa49cc28f0312087c8f280de914b20348894863864a363a0fec0010cae113440688631e061a6445281fd1e0d22964318f0300023bfc226880d0bc6176440488a50e9a1d443b58f0b1daa246635f874b05a6145a452c8a5122711340008632914b229437c88631e061a640008eff0cae20341d8880b073e082435f867b003a088c4898dd50546132c3c38b4e9227218c78186990412202c40686bf0cf600741128223029a3abc06180010cae0ec42e889971daa091c6ce929323ca365a452c001112f1134436c5e325d9218e0008eff0cae003435788631c0a) (ReplayFast.packedGroup 6 0x3d3c2bb85610a4217642e88641014d03b60768f0b0412202c40684210d9219ec3518f0f000e1d8c33f800d0ba2177c2bb81511d5e1ac436c895f248e001c0068de91c5e18d42b2819b0b7d0546104880b101a1084364867b0d463c3c00387630cfe01ec00693af069244344c98e591e261ab43d7815084eb4864119c2cd07510876564873b1ad107f62ec85df221a2aaa0e1c21d1e9103b600384c7000e148432b85d90ba2190431a8c3281933b1c2e885df0aee15846b4878b101e3b42022c6b10412202c40684210d9219ec3518007001a0114119928e808b00340228233001a10ac2ad85610b6d01a6003800d1b5236743b184c700d2221c639895c80d336a435886ad1b2a25146dc400f800e00340078da91b3a1aac0348d990192361410e930c8193001c39185210cae48341d44069800e003c6ce84c7082e36a4355867f0ea21c8c37c84210a42195c00683b1074e0eb42ef82eb0192252c3d38d131b0a09d41708053010244344c98433018604446dc8db5067e2d8c3de8d22801f001c3a887230df210842908657001a0e7c2e88209009a01ec007867f00d20bac3d380ed098e252c13a81fd03861a8c19d8dec84eb0bac39183b1074e0b945648d13056a2cb2076c2eb00f61d44391842107620e7c1d385d101da07f41728ac904923aba0fec0af259a025c0188125238503b617586f907620e7c1518dd5099609d46794069801e1aac00387510dda148432b800d03fa1a8c03480ed015a25644ae896f124e0af4702920d1baa132c29642bd8e4e0aa415e8ac91d5d03b6006800703fa1a8c00786ab01da0034003833b0bbe17442bb921b120616da19dc4ad1e91087690d80ec80d31d4439186f90a4217442ef8ed50f4e3bb4263806883fb003c02680070ea21c8c37c84210a42195c006880d1016082433d822303860a3c76a87a7098e11646ab41c3809a088c133867f000e00340e18dd5099602b476d87c88387013411182670d5619fc003800d098e1f244b280ed92b6221a007c04d000e1d4437686f9001a3c0c34484c7001e3b840768223132e099c2338de081db1a8c7a780071e06131c3a887230df2148432b85d10bbe15dc2b08d690f46158442b80a78c6a359a007cf030e46001c29086570ba2177c17587a7001e1a8c7a780698aee15846b4400f801a001c29086571aae0bac39183a70412086c4a68ebb13520acc68940078002001c0078069014e03b478f40a78d324b6c6d084a7197210c47934069801e001c0348001014e3c7c0618f2b101e08720dfc6a90d7e1b043628f271e5a3acc37687af0406253a053c0a7000e01a496d800f1e0600340618f4f112215844859247243a20243d0841310be18ac0cf85be814f003c00392db1dc2091c08f8eba801f000400780a71df641bc78540a7801e001c0df81c300d2029c3b287610e9a19fc000800d0ba220242ef8da11e5e3b6402680c3082644742bb885f1cba37a4315819520b638ca053c0a7038707f48b540a780d219fc000800d1b42029c90d895b0db21ab478289111e5906fe00786d5000e01a4000800d011606fc79381c301863cac2e885df095e15dc2b08d5f101e1e2479741c380d200043b28ed91d8a092c75941bf8076003c0038069001a202406185011eda070c3a687610eca3dcc774841310be067c31581be83870cec76186b103850cee9d7836b25f23dc2007c007001e13141a286ab00d21d3c376867f001a13344ad8959243625bc29880c30676194c6ce8db5058e4fd46c285571b150cee19d8ac88ca7030c90d80690cfe00341258eaf1d8e0b1c9fa8dcd1c46155e1478de68a63366408f8a9a899b01a433f8cbe898b1aac034874f0cfe00040068efb1db208cc00682c71bb20a3c4fe930b1e560cfc9fa8e32868b01a43a7867f000200342e885df03fa3bec76c80ad12b6486c16389031bb238cc1478f6526160d14795856108561c1c4078cf90f423cba256d21b135510c602687230bc617644a8400f800e003c0fe843104a63672218c007001e01a43a7867f0df200344a582531b0a27f46da84170d5600342b08b631b7209244a28d9481930aa41598ac91b29029e0008efb001a17442ef92831e564fd471985771bd1003e0008069001a19fc77d894b1bb2014c20b874f0dda17642e888090bbe09241298eb31b422444941911d00f23cb47958e5d0b4215dc4a987af0b1a15840c68d7724922d543e8800e80d3000400680a71df63c8c34f8f211db2032478f84311b420134112832500d23c9c3ac9283067e3cac0018e3280d310c46d086e304ce018c6ec804101923c7c7908ed9001a1dfc45284c100d22424445947d1c12053423bc2491d6510c60648f1f1e420dc61298ed881933c8476c869f01921e441b88da1048e3acc299893e86e33b6400683b1074e013425388bd19723acc79382e1056634343ae821d900a3cba053c20925b6029c7a3869f1e42086c7708ebb048e03b60fe8da8814f14040538f211e0e3d743558f2103fa36b401d800d101a202c104824b1d7e1b449d78d5d14d60d241b58e691ec2002c2c680ec840f1b446ae8b52814f0ec41d380a7040e3aac12581fd12d5081e12482531b2a07f624e9380823f0ec41d380a7a4822b22003c0010412195c78d92db1e66001c79b869f0522086c76e82491d6d001e0008f1b25b63ccc0618f3d014e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aa4326832510e20034941803e80d30004003852106ba00d401d8565250601a2036ce290492388a034ceed04923b1a01fc0691ec23bb438a803e80d31a040348771007e1b6438a89591e463afc00592a100e64d22034ced91d563bc4022c07300831ebc9a4897f0f7d00fe3b88d75049234d4759403b800e000c0008f630c9a1a94438841f0bb20e9c2e885df011600ec2528f471e3e018c0b18de12506161c11c8f4f0af638ec1ae85650e2a00fc02086c71ea6165c2c481bd1981010675d8ee107620e9c1708f4b0ebe0acc68b403f8a42203440584f4807700042ae82a7000e1a942ef92830081001e0018001007e0114003803b25b6031c0b18f46807700047b18f231e3e058c3628ed9048e3aca003c045000200fc00180071e46058c1b840078a42000401d820900021a9410d86d5000e0116000803f00061a941048dad1b42058c96d80a6807f021c2268521101a000420f880b0d4a13d400180011ec600fc02280691dca3b8403186bf1ba23ba411e909f033a38a2034c0011ec600fc022806d0d7e01a2036c003048e3aec75f8ec300c6373411e909f033a388a022c44d0a42197c6d44007800e193201fc6d500021934003933a800714840008f630d4a178c2ec8209007e021c03680031b52366405385150d960112053cd991b52086c0224003800221c437c83b1073e021c15185210006022c0008f630c9a016c20f85e30bb20eb42ef82090a2e1d1c03a80af01fe025c9308137118a0442001c0030117000424c938080db0004290806b9ec64b6c32f403f81161be429080011ec600fc04380c700da12c403540878002148401dc03500760d72036c6bf000500fe37c8521007e01ae00086a50bc617442ef82a70aba13cc4fe80418b0e4f3201fc6d5011614840008f6308b212c201dc0010d4a016c2e885df1a6d003e2c3857a800f022c1d883b3074e094c7b340038a4218ca000c0070a42000401f8ac9010e09d41048001007e086c33e800f25b6000c003800d00823c0c770803b098e10bc3b58d6c80830824000803f043619f49d7800f0006001c00687630082406490d895b04a60dac77886ad0db1010600182531da900fe001800125b6010401f824b04a63aaa034c2471d750106007800125b6000c003800d00823c0c01d8689098e10bc4848927101214ac296862b0e9a1d9c7ab841310bd0106001804104963aba020c007001e1d8c00185210cae003426390192436256c12580c3110e1aac0648ec2801f000c045800125b6001c29084b300024b6c00180070a42195c2f1800f05223d1c1258ebf15921b440439219059a0502007c00f00024b6c00182091dc23b94125869f04363aaa007c00125b6108400180070a42195c405820904a6091c7a38ebb114a03ac36893928003000c00385210cae00040078f1f00823c8c14883708083000477d800f1e3e001c2908003001a178c2ec90192436092c4ad8eb30db602b4793400f8006000477d803b0116001c2908657001a203440582090d3201047918689098e10bc4848967001e099c0348f270d7e19ec2558b2a80d31d449bf400f80023bec00380411e46131c001803b001a1a2421789050d32105c406880b041242a44b9801d0cf606fc1a08f2a8007001c29086570002003410480030d324b6c77d800f00823c8c2638633101a202c35f867b12822d3a020c00125b63bec34c80070a42195c006880d101620241048063114a01b46ec878f1e4e132479789410cf61b0436e896d1e59003e000800325b6003c76c80070a42195c3a6876b114a3c8a007c00300024b6c6d0900704ce3bec34c80070a42195c006880d0bc6176440482090522265c7918dd90d12131c163890912ce003c3a6875112323c9a007c80d10164dfc79386bf0f0e2d3c33d4003800e000400680031df6368478f800f1e46131c3b180411bb235b498640418082013400385210cae174449c404180023c7c76c8477000e148431980070a422582007c0011df61a0c00385210cae00340318291114a03ac6ec8ed90e9a099c02084c9261a242490d888b12b651f47048477029a3c9c35586d88007001c29086570412003c03480031b5a1a7c148821b267501161248d9480071084406880b041201ec0768151014e07fc7ae86c90cf61a8c7b0856100d6379410e80031dca092475f8ac9122244340fe800b1cd2163439d8d74800703b40a881ff00d6379410e8209101620342108f5d0d9219ec3518f610d0601ec02680070a42195c006921903120a3c75f821f01be011419281330006039a10ec04d000e148432b85d10ee224e4772406b81da05440ff8209101620342108f5d0d9219ec3518f610ac2029c341807b000e148432b800d10120104264930d2436256c10e874d0ee21d2c7728511055248647098ebf00d60d3a10ec00d0db21ac410e8ebe83ff108400385210cae203440582090d3e0a4410d867b0d923ba41248ec282a31084406880b04123c1c785869f0d9219ea076c0070a42195c10480ed1e0e1a7c148821b11e103b600686ab000e1d5c34181ff0db1029e2e885df1dc63d942bb4069801e108400385210cae20341d8880b074e08247a38f0300c61a7c1488de1043619ec77084c91d761b247a582e105662f9a007c421000e148432b880d101617442ef8209001e01a40768f031e96131c364867b0d46) (q (ReplayFast.packedGroup 6 0x18e0318421083e10944f3843103f607e44de89c30e420a8c4fd4063870a018c228801d005612141f980cf09ea0372067c4670ce21144291848507e606d4017801d0056397c90885d10c0a052c0678dc704ca0cd2067c3f30c4e170488e80ce88cf12444de422587e606d4331801d08ce096c14f8b050449148e39d84508077216401d44f590b2371a26ac41507e61212266d0f122420924870406388a203fc031883b1429116641d8b4480c713342288423083e135422c860709ea4e8c277877d0f0245b48d5824f00c60012053c09b014d13d629b8450899b108c20f8521099a4e8c26ac9c303ee13241c289bc899b18e426a84cd08a21c5437c80ff0e4613d43038a150a4626b44ce85ed102e0f141e48ab114fa479423f45238c1a11443919419104e0fac39d8a8089eb29dc52a8a4f0bda0f24279d2cb2831135626684510f021df438a86f901fe135407484f31076212459144f388a21be438a84cd09aa1df43c080e909ea17b4279881689eb148420f842308a21be438a84cd09aa181c27780b90efa1e0407480ff1336268c8e488d109ea2b5c591827f1bd62ba227ac4510e46183441383e107d61cec56f44f3877e0f2455c44d588a203fc3918a7714aa183441d85ed07921cec40b8a5913360fac95944cd88a21be407f87230c7233bc31781f71336472450a84c9137a209c1f3837913bd13260fc89e6898b0f3c8c844ad80020a7a233c00107620e7c181829e886310c44f34451815a2824338866b08a21d2c915843108ce12120c4c303031112ae2568a0e8917270c0f689ca88a302b45048087805e0094043848b0c521004255884f08a112ae25589e6895b149c4fa44ab810e4dd2245c087090b272c23fc1f11379021e043838513ce07e44e1834f13f511de29185270a51029e210841f014e32dc238847f1fad119e1c289e681ff212c07f40a78842107c8bd80a7232d1166211841f0f0a1dec9d140ff8c4a03fa228c36f0b8110c60f989ca81ff50ac2108025084600ac39b851f093603fa217c40105cd10b689591770482454a215c3f31c050ea61e487010e4a25da1a7c135069d0dc6210842505450dae9ca86ce86c71b9c04e434f883e109494e4345900615f21a0c40128850cfe4b886ff1346247c26a433ba1da43741238fb4858f0efc8eb42bd878a47ec44a42a38c464d92061c9c3141207dc4de4047808e47d420f8f17036606d421280ad0aee158454c8a6703da2d72023c41f1e32000475380470d1a1084797866b004a109403680ad0aee4aac2b0890512162d749509247054628ec2d58b590d7a030c22842a380da1084797841f1e3220243358675031a40ec2dd8f7d0b060df43f84291884610947bc8f7b0bcd09d63068e9e815b4e2c03680ad13d908f62ff8535251502b630c86710cc61084012801d084600ac29c88690a2e02b432386010bfe1c8c41b871701b608f407f82d30e920a4413a89f48523198c00e81c1138a089213ac1ff04ea266c8e489cb2832285213accef1a9a295211ec6710a72191c056866b25a108e62838646843b0c0c907421b80023a547a3824f1dc907fe0ff8b4f0e0e2b420ffc6ff0e022afa0fec6170b3106fe1f9904883130fc495741638c3a0546300864282831fcc07140eb8b96470a036c06d08d6009400e809a818f0f3c9b7406d883e108406380c908d619ac33186e9018e122423e841f084203249bd806d22d2009400e879f22aa091c12691350de643ca064c47d092612248be40c780da0324063879b0842107c075813788de11ec7ec40c78192031c09b814116ea021c39b8b65084200bc012841f01c615c45508b09031605747d1846f1f410506210841f1a760324036814108de11ec7ec87910f0a3f6c7ee880f103a3f7c3fa8fe08283108420f8fd5090e3f9c3c887851fd23fac407881d1fda1fd47f741378842107c69d883b142a04dc04385a90b6a0e1451f41378842107c69d883b10922c8c04385a9163103be338866b0cc619d40768b7110722dd2076c84510762de2064c6630cd611ac21080ed08de0322076c41f084211ac33586631faa11ec3748fd8810f188404340c7818e11bc23e841f08f63f6423586630cd61ba429e806c81d73f54073c4871fcd031e036853d083e1084235866b0cc6031c7ea80c9890e1ba47f340c7883e1084235866b0cc6124c24486e922f9030e210842501dd02b630c842c811718642f3406d80da108420f808a814f122c74b408b81163f5423a8fd6811712042378fe480db1224036408788421094242406d8842107c247847d22f501ae373809a80d3012468a405b83e207b462c404186c64d5201fc079273d00ee1e893da806b0f2438085ed102d00362bc93250af5000e17a92008003000c01d80010c9a0c947b186a510e200342e885df0682161c79e857b1c6e0d742b280351dba00fc799868100823ce43ac898f0706066c64c40418d921b2c3638f1b205a01047a0403f807601ac000403b8002193401d86a500b63af201dc0010d4a161c2e885df0af6016c92e400f80b61a9492e40079b7216246d040038006001c00086a50ba2177c941800e8007001c29080010d4a107c406880b0b3e13d429080010d4a001c2cf863300021a94290835d006a00ec00180690b0e01b2001c5d900021a94003859f0bbe3d8c36385970a420d7401a803b0006) (ReplayFast.packedGroup 6 0x140c744403f807e094c0d882718002092c1288e7a836306c4129803f000236541228d90836306c42ec83a704e1094e0d880730bb20e9c1298da904e31d546e0425380e600fc119c0011d22081e1218eba836301cc0d88f330902123c32c8f03205236a20d8c03f036200042468b2481db3a041228eaa807f00fc039802501da081c3c582ce840f3b840a68edd091a178c2ec82070a2d03b6039803f01d9089698788fc81db18cc10380ed0c6608cc56440ed9dc2123476e40ad849e02b201fc0ed0bc6176494d803f266a03b20e1c5d90bbe24442cd87fe8363123475b40ed80e600040d8824f01d906c674880d784a63642067c2490002093c73d403f80e600040678e91007e035c076c24d1b51035e1d882eb073e000414e8e911eb602b61208eba807f01cc0678f031e66120403980cf015a00940008e91049a36a41208ebb007e38ec03c820b1e060bac1d883a70ba2177c2bc856319d60bec13882ed01ae3784685877d01da0b9206bc80d0ba2177c38c8f3f28a63d3c2b08d5e819f000422780d7019d03b60048049075a177c05793850131035e24185d90ba2190499540ad80e602b478180cf8002093c74240ad8ba2178c2768073000202b406786a701ae03b422780ed0002120c12781c31d3503b6004800107620bac1cf829f101a202c7488f3304e6131c3b58ce919e62af423687a724ea19ea06bc0090ba2178c276800107620bac1cf829f101a202c354867b01ae3a447998273098e2af206bc20b0d6243e475b84c7164d033e4008024815b000474a824f1e8d01ce402802480e300047558e8104863662012c0011d4e035c79780cf1eae02b472580711e321a4423781b1120a4a840128ed1044a1af2012c0d71e5e033c7ab80ad1c96000475380711e321a4423781b1120a4a840398dbd0ac6177c2e88579127603b44888e77004a356a039d0e70ffa3df2038c00901ae3cbc0678f570d2e1ff47be86b9015a392c0008ea7101a202c2ec85df0b2e162413e8071166a245c33d931f0d8a3b4412180731b7a013c4518e7706a2230a13ec0cf1eae1a5c05680d71e5e17442ef847d1b7a013c87a9390844b1ff42c48f7c81db17642ef893b0b3101c635e84531da201c449d8e76819f033c06b8f2f1efa162423d85df0bb2165c0008ea7073e1744056824504a2392c7688dbd1eb637cc0e981bd1979035e0008ea70bb2177c06b80ed1eae091476880ef8ffe44342cd40ed815a392c06b8f7d00023a9c1cf85d1075a177c36188031ef60d1c19580ed1e3215fc2b48af1206e1a4c7b487af0d1e39244c386e110ea349c3808a1881db002472580011d4e3dec19583ad073e0d1c406880b0ba2177c34b867b0af6159457840d7819e1ff47ab40cf80023a9c0678dbd1222091476840cf8002094475340ad80120004753880d101617642e885df112636f412882431eae3b44105893b0d8a39dc33d88030d2e3dec78c85770ffa15842448f7d0b3616346ad40a7821647dc1cb91c2810f084c13e402f805e329c0fb8c5a805f07b40f88c4c80570ee49af4009815a2824043802f001210c4015837113f5021e00480ad141213244e1402f869e00ae0678009223500962c78f7c801302b45048009010e2852004c02b0012029c33886630e2e00944ea8a0f130202b450480ed005e018e306804787d6000a012c047079e0092004c02b014e283c02380ad1412018c8e289c308ce021c00487e3142a07fc077883f13aa226c4d6899d13f6180c49e8744805702b4504848b0056011c30380d708e100ae4e580a7008e02b450480630ce219ac33184230cea00ac23f9235001207fc943854713f500be05380ad1412018c210852127be12aa015c0ad053100961818224803b183444d4009808e018c335800907e20c0c12d837919ed00260178025003a00ac004421ba0aa487c8ba41ff87e20c0c4d440c387e6371a053c385008e0c2442c8047079e02b426a8a08808f011c1c280ad018501b641d8d4c808f011c0ff8047014e02b45048087141203b4036821a808f011c1c2802f003a114472f8381029503b604380ec808f18140d98385015a282424280470cf200bc00e842a844738841218251229107fe29b80a681ff0fac39640ef8c1a182c5b640bb87ea20ba053c385014e02b4504806308424f7c24240a7815a282405d86f701761084012801d083e029c2859199230a026c4f684731fe9029e07780bb004a007405384ac81df1be403180ef03fe21643d440ef83fe00743318223000a009405d809b015a282407f849100da116205dc41f084212a429180bb015a201433886630e3603ba294c70311ad03be50481ff2362021c077452380c619c4331871f10b234a2248c3070f3a49ac7fc8243228511c60568a092422122a05dc0ad141202ec255404780c610843198809015a11c4077806d1412011c10dc5210a662aec5a28b410c1a1c0446b838924562b82023c809015a11c407786710cc61c6402381ff0436104c7b444718a7614dc0368abb008e19c4331871f16561c1c23840478922201440480ad01de17642e88803008d12b65958707157512461cf83a70f361e7c20a4471883e3c1c2108f23101202b45048f4708e2086c3d08f690a761162228c01d00560372212c3b109590a4642b8644808f011c1484265849a09041278fbc80c7018c067c0ad1411))) (q (ReplayFast.packedGroup 6 0x104401b83b48d0300cc8ff86bf08220e14340433b86761aa489882431fa11a061e6839d005a0f4400d83cd028a1b1c36486810d822bdc5208a6d0426045c12446c1841608243608ec904260bb426686c50416083452b883b05c21ce453946c9879a0f44363802d0036051410486810dce1b2457b8a4114da2cec1098117011e3e2a364c6c514be16d450b46c583ee26e2360c6c114b51a0634086c514b51a06363802d00360514339866d0cca19dc1048681148229b45b8811726711a0636481f714de211434046c98412291c42293228d8f294456581f714390926105820920da41ac1249074899b082c10484cc8d8b2bdc360c1f714451afe00d80230d7b0e1404b46b1841a083c1e7850d1c6a0ed2357c8411f611aa612682411f850e76332801b005a19dc1ce867f10b61aa43e5814b0d621abc98286bd0d821afc4eb46c18cfe006c016839d0d52052c885885b0cca19dc3e586b10d5e4c1435e8af1165e29940478117041608247cc8f9b1f163e3440782411f2e3e3c3cc86468d7f046c10582090f7a1afc7cc46bd8cca006c9c886770f96082c1048a23146e28bc3de855f146610a47ef9139048643f2357c39d0cfe199433b86a90f961ac400d802d02961abc5118a370f7a082c10486bd0bfe4ffc50b9295023a1afe83c824321011af652386730cca082c104871714661bfc8a5912304864012358c01b0046025a357c39d0cfe1aa400d802d02961aac33686650036008c374809d04160824356c19b033e3e2c7ca82451f191aae29c92ee8d5319fc352c61922091a660cd819f032a3e2208ac3cf00360834104802906120454286467f8d261a644f181ef0c024f3c33f8a0b138e1a8e42b81628cff211c3a68a11138e0f8433f46998d26278c0fa89be8d270e744dc46918c0221a2346cb1d10722c7a340c6730cca1c641048a5b14de1a045288213224d1a260a78fb08d0f19cc33291c507ae1c5c28646838c32438a340c70114a10e761ce838513c50e761ce89c70d0220dc41e88471422126c5054681873a271c8df89db07b64e2c33fca0b077e1a0420482eb05ee437c4e9439d8cfe10144eb86630c024f3c50891f910ae0e72340c3bf11fa26744b8823d13e10e76505861507be0efc105801b041a083c01482ff26be0af447d89f72392073ca1b941911360e5c1cf839d0e460b844e9467f880a20dc41e866309da284233ec5fd279d19ee5668d4d169919e6426842e8ceb20f44238b768ce317f431f466b918e1db2331c9e303d626fa32fc6190a7218fa32cc5970b321f340a7934c81bb006c01480d91d3a037232bcaad143a045c52846559d162f4c37f8bda8ca704dc7ea464b85ca3cd41a7442580020ec4212829d0efa0a8231cc01f002a036a091c61f08ae048a317d1050f9514c61fe927e8a47213430d87e50a464f3c32385cd0a6116fe1fe850e8b7718049e745b785de4a921a6c6190699167e41b926c8ac70f4430090a50ac6470a2c7c6270aff473c74782cc8ae315540ba859a8ad318642ce859b0a02173431f45639ab212b4442455788ae0cca07ac25b019603d4a0945318a02165a296c61b10aa0fd4418452b8af632c42bb45238c4220b2287c61d24fe00242e0450b8a72191a276c60127d113563a1873d00f10e761ce828706260f4406c44c9958a084c57944c3812a024c01844ad815e014400444aba39e0e5c0e844978fce1c3a248c6ef0d9201e2245c7b10ada1f2a242c5352205120e30b890688ff496487142db9112163c9b5400980120b6a239c0090f8d11c600489b688db002499644678012143a12fc00904bd11660048d3888a700246c1445180121d02227c0091a4105e6004817882d300240b4443380122312218c00922e510ae0048eb88847002439f442180123e1220fc0091a390ebe004893086b300241ac437580121caa1b8c0091c0d0da60048dae86cf00241b3434f8012358a131c00904c50b3e00483ae8527002414942cd80121f52150c00908650a6600482a084fb0024325425380124e4a103c0090e5d070e00487e083630024a25411f801248c2077c0090e15035e0049232818b0024261407f80124b1a03cc0090cf500c6004803080e718841ba4067a3c63052032c04f088900fe01f8cdd19b500fe38387011a45009601280010bb217442ef8073007e019474880671b5201e478f80a10eaa069c732859910020e0c71d858b1e9e15ec19585651a4901e601f806500e600940338da90a06140403c84130f421d540e1807e80f30194039803f00023a44770811f0159019e0008e91101201e477084130f42217c3fd862b1ea6067c0338f1f040e17642ef80ee80ff0ec41d380c480cf019c23e899880f300041268e9080cb01940678065007e01e4000824f01ad019601f802500fe09f475580651b3201e63aa80790142094c0d8407980f23272032c25100c909f61228064836317641d381a51b8101fe012803f00ca0914012803f0ff6019403f85d90bbe11ec2438493036209f40778da084fb01e405081a5193a094e0e1904083633acc75790291b2901fe2ec83a71b8201fc3aa82511b29019600088091d02104c3d0885f0ff618ac0d8807f00ca39ea0d8c00108f6121c2498e891d0a40a46c8406580023a842ec83a7092e37043aa8d91033e01940d8407f8bb20e9c24b8dc100fe0b341b441b19332) (q (ReplayFast.packedGroup 6 0xdec4ed4471850e0c244e681b307a21a34508838113ae084c205841323fe1bb441d839d14090a1e175828713a60c14148c2b113c60efc23883fd0e86161450884c70d8a14c4300839d0522337a263c3e106fa510c4ed925113fd0a1e4f182b1050e1d0c23842918c3a150c148447188e2278a143c2b113c60a1c238c9c70d8e07bc349942f13710a1e17589e305620aa418591c513e217dc1eb81b30ce619b4332820b0cee083c28487450f261e7c3738741004a11c414383f913b608ac8a79143098e44ea3a2c2af14220f741df92a5058e23ec3dd91c92622281413a87cd100d142615882a906160f5c17582b113c60efc95288fd133a215c28481cf13ee22541c189d68e87212441e8a050cf628423a0c20d04120f5c152473f909220ec58f472d889e1cb239ec54d0c3e118c82f472f8bfa4bca396c60501ae4732097d3af025d1cae42b90fa81d703ac2e0472789661c6e28084ae8e33153c6a3470f836618842a6937305951c2e00c8015030d1b661f586d8857f0f8c15f40ed8c0603b209bc47d026d198e178866287df17f41f7401d907e0072384c5fd0cbd1c0e025898c8ae3188c2b846fb8bfa469210bc32b042d0a2e30a828a859f0e8c1674497909a125a37bc0011cf51bce0008d908ddb00047534035908a00d2194c3e31c2908be1e083288407080c11746e39d1e355215cc3e305711b6e0da8e028db30bc43ba46d587823ee2367cc6b1cad0afe17982be89cf4e3c273446d87aa11b212fc3af04bd1b2e1e58f868d0f000464546638792373a275c88d128510961f28e3c86e3083c1b842cf87620b3a149c84b05250d362a6855684b30fd442782e68437082c12c40db81b62734105820d05d6086c2128397079e0f5c958834c85630ac44f14425803600b4175842513a613ac887442593a60bac33186870d8a18041ce86c505d6143437c80330416006c106802d041e278c4dc81ef138e0ff430e8e4505c210943bf86448d8b14244f1468785d608343438e0d0d8d1a1e1758663285e0e72331c50d0e2a0834104935089d70fc421286ce8437036c4e682eb0d0e086c36289d284370d3486f821a869b295c56e81f90d022b9206dc0db13990ac64df81f90d02281206dc0db05e6278a10dc6c70cc61a0454540db841a082417583cf0a1a0a74158871505d60aa4105801b0052036c42c80e92212086c3bd824085630f3c175850d0df200cc346820d04120a7433986650e2e1a1c27589bf19de266c8e48a0b14220074502885b0699086e175821b20ba0ac48a8468d841a083c40483f5076919d633a868c899b0c5491d424f8d962882120c20b099a0904899824522e10906120824f22911ac635880368da30c5490b46cf87e20c0c35846cb94fe054c56d46c9a51605b4a2285030b391b1e4e38a0503e6278a362c30307e2443c06786b08d8320ec394425986fa49da116c22b045a0962340c67f0d0115a630b8023005a19e441681810ad11516339866d0cca19dc2fe91a507de1514238467f880a0e0c33f46bf841e08249db46a9909a038c11c91148d0326fc0fa89b88cf7214424d4657848a3652284c9b903f62812208c31520f50abe0da82ae87df185c31f43a58c1a209a159c2570e4a0292157c809080247fa139c20b041a4ac201bc38104e600dc1f883f507e60f641ce83ef05662b4c5568a7915522b2c1e28315035e18542f6883b04562054208899b239223b4157882685670fbc01b83f107ea0e9457d82b315cd0e961e483ef073a09cc01b83f10a122b645728315042648141d2450987de0e7411582b315ee20ec1768411806e082c206913287df0e7401b83f107de0fd41048ab316162bac56d8b0705da084c41d840d21e10e962f6883b0a110ace105820905da08ac10990d084e7104401b83f5074a09cc1c281f1149509ce1d28411006e09cc1c283f103e22882139c41110760e9430786570bda00dc1f783f307b2008c016867b104a50643408385030209cc0f88a2684e70f14105831504e644cc1a890b884e706bc105820905660abc87090b311ee054c4d38a1d04e6205a10dc72304360ad415990508d030e9434084108cf70e94208867b0d030e140f88a228cf700dc1f789db135a06bc01b83d9062a44bc1c281f114390e9632b84110bda00dc1f883ef07ea0fcc1ec820b041229e45418aa5150e29fc1e487bd0c1a20ec18a8257152a0e9433d899b00da205c54886f90d02209c4d6912f1d4609cc77946818e463ac233dd1c911da209c77982b31d990e9653f8aa514f219cc33686650e321d2c55183a50e4a1c047ac4657881a00da1d2c31507920f641d383a504ae44bc07f88ed135a266c394867b03422d9a208c39d006e0fc41f783f307b22b2c54f8b0715ca2bdc3de8b5b062a06bc89788e5082229b44398a4102a610b61158352882307a41c28a4081db150459c4037806e0e7c20a8037019f2014056c20b041202b40768ee0815b082c10480cf015a3a4201bc6bf006d09261058209085900de340803708220f441e6801b005a195c1c28145073a082c104833b10063b2413282490336290431b84cc8caf1b041c28657101e082c10486a914463b3c19586c48d83006c0168385073a051436086c68d8b3edc12390e08d830824407907d04e6421a354c6a904e606647db46a983323f4a208c415006f082c106820f0412) (ReplayFast.packedGroup 6 0xde1c1806b005220dc01b802d81b6099c016406b8052036406780dc806f00a4402803715da00a440080ad01b2082c1048ec900d60694070832b0ff60df4868909b21de0d4457f40e181b2082c10490ed226209148b740dd8052036420686b0815b00a406c820b0412069c0384037805203641058209006e01c64028ec880df03b42ee8f44806f10141588029034e0694402839d006e0364056840500461b1c4eb83b9008a01bc06e8397052239f2037c1a7005220dc06c83d70a12470c28683d90bd21be49a74045839607341cb80438b96170201bc405005201bc42f402d81b200dc4f182f9139900a601483850036008c04b80d9005200dc1e7850d0df200cc346804301c2103c38a86bd0ce619b4332801b0cee00b496680e9250e0fc4139402d808a00a406c8037079e143437c80330d1a010c070840f06f6045407480d9006e0824105807103120f3c28686b5004600b40c0820b02420994126877b1f3a3f0415a824e8243082c10490991f56064c0eb8b7c81c311c40144071831e091c126903e808b00a41c280d90416006c0118209008a49c2035c0d904160824836907f048a420a022c04301b200a401b83cf0a1a1be4019868d008a11c4207404581b200a401b83cf0a1a1af4339866d0cca082c00d802d0cee1dec3c881ff008a01c435883f3022a4a1c494851901564de49ff880307024082022c01b00460d8a021c0d9005200dc133820b0036008c10480db1d9e3194021402993c600a417c840701b500a60358029008a086c09080e10fca086c1ce83830ad10116035802901b219b4332820b003600b41048183028e19d41208ecf008a200c37484a5028a052c30291a4830700a41be838302420e7426341478052036410580230412051c7648241273e4c14263414780d600a406c820b0036008c016820910061b9c9cf8ecf098e185c3868545028e18041bf406b80d600a40c1812107060e74070418380d600a406c866d0cca082c00d8023005a082409080e1030e4e7c76486e90e5e060c9794187803600b432f8709030718040a340e18052036410580230412131c34590730ffa3b2448a939e80d701ac01480d90416008c01682090692086c1be818306ee0e74263913304823b3c85c88030ffa4e7c24f824922f211ac8b186bb0f5e0b6a035c02900d6038409093450cea4e2c263412181b2082c1048ecf008a069c1c340e181b2082c10783771c9e0fe41ce8373098e1ff4120406b80520364105801b004600b410481a306de01ac1bb836506da05f40a2839d098e3bdc87882411d9e45e428482dd099202762c4916280d700b4011802903460dbc00d9265070e188c1a180450cea131c38681630a8a051a022c343064a03641058023041243c489982411d9e1ff4124868f273e129424f917908d645748b18561008900a606c820b004600b4104804300d600a434584c7043602741cb82e70316061c25081a50ffa3b2204ec21b004600b41579431031500a6035804301b2082c1068023005a08241ce838306ee060430e836f0cea058c386868100521afc1e98803053a254c764402981b219cc332801b00521c7c070862f156a1a4c818406b80d6082410580d91d92006c011809d06720e7204ec043098e01be9a286c680d7010c06c820b0036008c104806f20da41fc1218f8f10061ff4035858480df0364104809d213601bc40190ec80df064408187fd0412036410590d100de503487786bb0f5e229a04ec04301b2082c10481210dee0274401833a813b1eec195820f04121cfc04e8a2310920d1c1ea8681148102761c1867f01391cfe515838315d91bde0c8819d1f3d161610782090d1619d41ce861b19460d1a090c043041e082409084a50b0a1eec19585650afa2bc4589834707aa212434088470dce2dba2c2c121094a11ac06c88030dce42dc8ad85850322396a090c01b0046026a04ecaed10922bda021c0d90416006c0118209210e43c41208ecf0086200c3fe824922f20cac2b2868f0f5e1efc4c389851142495437b809d1146063485c810302411bde23584a525564572362c7e515850fee1f591d484370fec10d46bd81b2083410493a5006d094686d8251228a090c7fd425184a209147df46938e0e2c3a162c2570589086e44f87e71c9e086a207c40f0ce619b4332867716e620e45b8468b8ce619b433286770b0a386c58d462f956a29740608b0e8bb71c1c9808d4c844b089420445d38792353438391bc84973e0c13b90088447088c71090e1049644822c2c849108a2c72284c1b307ae47fa263c73f1e75103e422883b16ed102e18a886a85a717f430e86d30f421902143c9a1134e237c43d886e81b30364505828713c6102c207841305a62114502847187020e72169c2d3138e11c48ff85d30bb606cc4df81ed0c862812238c20b0036008c76886ed04861af46de42d38416006c0da91ff0bb23b4437685c104861a2a143c0d905d60a1c1ed83dd07c20f7c4ed89d31422271c88a93450c520b4c1b6927c850f282c42383bf080a102447e899d0562211c1df897113e247144e68701006a482450285f313ee22341ce40d9850e0c2400d802908e203644df89cd060e274c205840f0826131c109838113ad131e33286770412131c8ff81b50bb600cc7528dc9138e203c0de81ed1d32387c50283430c5d131e10586f70456)))) (q (q (ReplayFast.packedGroup 6 0x158e22f89f90b5e158c0b6944307b20e0c322845713d5191641d860d0b3a1f3441289ad133a17d644a89d88b7f02bc0d48df5009200a22b1c60d0bda105c20e841b0ac6404c9eb80b9139206bc4778635123a134c4f94563907618342f6841d0836276444a899b11de122e0d789c888bf26ec2da845f0b6227e2211c825104e1f34391842288bf20ec30685ed083a106c22f81af07da23244d6848a88bf117c1f383e10ac62a341bd8a888ac7511c0588b0088bf117c2b1888d0a9a20ec3068a85151e187c22b83690fda2a2418a8658891716fc412445f8bea02c40fd8b0c8163188c446854d0c0a06cc22f91cd238615e40e687c5072e0e7c21e848b0b8202c4056445f8c461534096813f0c5e02d4056802908be0dd2317c6230a9a18140d981e1239e12ac05683a7192d17d60fd8a8c886f477c2548437030111b6383846c814f03cc05345c983f62c522dfc7cd06d111760d084b90a6e202c01280ed00e210d422e45a18a2216822c8c2730b81163e74380ee8b0b02d4215440d8a4e10322bfc859061203a22b4cd4d05de49322b1c623075d04ae2aa817502563352228c41708362a3453d8a93109211422a2c3fd01c2077a28cc1b12689143e0f98a1a88a7114c6a344bd9076284a252c629075d114e2a880ee885701ac88843af87a20fcc1244365870202ca151ca070473114c28c855b075e0a8c11c8b37070a129211cc23903aa1464151823b8b4a0e2211cc23b097a114c151850f16862a3c26c8239110908ee28c8569047606b42fa85450b4a18441b2893308a614641518a8f1ab2053c21585a7160246fc5184545854607541c485690a1f169428c423b897a157c2b48519054608ec2d28b28847715a42298519054608ec0d7850f04821694547450f8a320a8c2d28a60847715fc2b48611097a158c229841708361514287891d09a2134c37c87070172429c5388a53079e0c2411d8dc68aff12f42f491f88ad30ebc500456388a6216c29086468a8b107420d861111dd1466229838508a60ebc15186a5094a2cc2287c417083a106c2fb8518875f185c1d786010c8612f642d845288db105c20d85f711f235321d7c46d13ca0ebc12c8a12875f0ebc25e445388da27921d7c23d075e11b428789e508a6185c4e487e313760a8c4f591050b6627e2229c23d0546105c20e841b0c2a172448f89f308a64d0a28cc6ff18c5143e0d689c08a1b185c99b41b989720c7c2a681b9036e14240b7846524ad142603c8029088215e226fc0ad27d9135641b84c3804a179a236c46d098513262e284c788020482261c23d13e512f69c58a0c895b111c37d44a5894a16cc2d68b56894b28e42d28a3c893f51140b6854d10cd12461eb88ad0196470c068824e88db4e2c2368a0c88e721449884143888a110c00a8142881b105c20d840c88e304940b4446d8546105c20d86ff108e17dc1df89711346247c22984d088cf107420d8611224a1ca2229c52513d50a8e29c82a2881b0efc2fb86ff108e103220fc60107ae22b413991c2881b23e44b842a3881a272488189c108a60a8c0fa89ba854710344e49103138206b493d8a130c3a114c9678421260a173420f86111402115c15144538d562792228cd4d0e0e268c48f84d6889f1eec40b86f912f110ce42e8dc68863187430086448857107420c87d30b21108e22b93891ce1107e20e841b0845103e3f2931a881b4c14207823d081a14e443486470b9a173c2f48601085618543098a130a72215420f8b16885706bc20e841b11de266c21589c1079625c4506442ba5de2c42211ca0d13e617dc37f8694884317fc91c441f9ce220ac98d440f83d614e40d7841d083621a411e86470bd218045319305109a29c453a86ff0c2a1a52206c539106e191a203c4bb00f10ebe2fd85f714c50e7637f8cee86ff17f443443758c46495a1b7c6251c210d9e39e86050366115c1b343698e7a187c30281b30a9a165c98d836788ca009418f84bd097e006a1b2c41b083a23221b1c53523810d6621a8603026a1c8403793fb0aa2153c03880cd04ca1b7425943518dce1504259434f810226521a1c61d02f2170219cc4df271d0b6e1dd87c2814f189c25c860701de029c1d3839f0b8200248e140a78366029c2f34145805205140a580cb254d0b361eb81d0856b096c17440bb909e02ea158d22b07110abe30c853527b90a6614c82af18aa047464442af822e046c65d4299996a31d408c8d1e85271bbc3784291809201d496680371cd5006e00d872c84fb006c2c74273803612b2132c01b0985097e00d849084a7006c26a424f803616fa126c01b0a1d092600d857e8483006c2b140098036002210dc01b08e5083e00d9036841b006c236420b8036119a104c01b04bd081e00d845283ff006c22841c38036113a0bcc01b02f105a600d81688363006c2194193803610c20c7c01b0855062600d8422830f006c21041838036107a0c0c01b075d051e00d83588243006c1ba411f80361b6a08ac01b06d103be00d836681c3006c1a740dd80360a4a06dc01b0599036600d829881af006c12940cf8036081a062c01b038502b600d81b080f3006c08f4071803603ba035c01b01ad00de00d827c8063006c062402d803601e2014c01b0061008e60b8ba503d62ef200dc2090046006c10580d9005200dc016809700e100b601488370059) (q (ReplayFast.packedGroup 6 0x216c1bd910f181a2fac0a9831504560d4c47389af25ee176e6668c4289930e1426485db09c72ea45c78bfd022e2f5c00181e91782356430e9105187205241bd88af0e1630c410f84e32672310a2edcba9171e07a45e083f300060f344d944c980062ea45c781e917820fcc1e789b280073104001867318360dbe0f98bc103f62e3c9158beb03f22ea442483bf06de2f5c12b82ef0bb62ff49278c39254a50dc26488fd017230c490a870704fd0dbe31491d9181a48ac5f59345029e44542009235187219d45fe8895249e266c17b88e3188647743e6836e8ceb3a1c9eb80af036119ce00183f50ce62ea41e891d08ce718c462040039882000c5f58673183609e60f982788ce7000c5f58c41070a2e3c0f88279a4562f02001cc41188a0fac0018c1b108607cc0fc81fb17822ea45c785ed077e19145eb825705de176c5fe8ee7181a493c18a8c39254a0b1ca1b813511fa02e490a8e25065609e22edd3d7202602e42ed8c308c8b07ec5c781f9175207cc5e08843246a30e43228bfd0cdb0bcc92746459d0e47949eb81330b9a032c0d88043074204440b44003988a0fac620860d0c622ea43228c43107e00744d6899d006a2f5c8e28c310dfe149c0014645988218c45d48859070a03a45c781f1178118c60fb85a08c1f0f448c845f58c4a20c43ee81468b93148429e8c430e4a11b22d0c385171d164642d855e8ac7215c3ed4519881a10aa271c5ff0a86138a287c01d0981134e06681b0898348ac5f544bda0e61cdc3ee83ab01ae082437087a2894b213491444958abe30c2245c64d0af904b60968f4488db0efc42382f71a9d119e47e899d12e2106611e8c308247048c01242a38d42110a06ec0dd054607dc0fc81ed13ca26ec4e487e31402182c233884f268a12840a7841888cf03740d682a30bde07e44f281ed139207dc4dd87e3140211b450984671dce277220cc7cd083111b615184bd01ba0a8c0f689c9268a053c41b84a10f9a0a8c06e81f903da11b43188cab0546211420c8b6888db09642178a8c883b1fa43ef802c883712e452142359586153431485a10469106606e85fb035a107420c841b126906e630181b888bf115c25c85331cd909ce30f846320be1674a1a831c84730fcc3118591037d071e0e3813f0c5e09cc06d808106e9079e31180ad03cd037611c80dd140d11462998d7c8897153409184b91e8a09cc94240dd81ba270220bc465081b03340698028871b1194199435d817250da0ecc1cf072e510a06ec45101ba07641ae838d0b6216ac5b0825916ad0e365268a3904b2168c51e435d83b20d745268a2d1472168c51e850f0fca188442484a10802511c747884b145229241ed840d146a47140c18a1f144a0bf415e435d8b6217220ecc63706ba223420b84190c6a07645268259109e28f4059837b0b520e2450d8a29030a057485f90c5092a431a0ecc5b50b5607c40ec8a9d04b22a9a0ecc4a503b10d764dd85b50b5607ec0f88b0d162e02c454641d9968602c45b540dd88a217b420e841b0c5a07644cd88ef01ba27e42d18a0109160d0450940dd88a203740c681cf286e284c4f9839f0e1e28042d4866c83b3037431b85ed03b221cc0e78135076e20543dd839306ba2c4458b89490b522c321aec1d9026a17b431b81cf076e20543dd857d072603740f9867713e600d44a4843f0ac628020ecc0dd0c6e117c0f981d9202627e444a8afd0b46225457a8341150907665a88a9316920d042d18b4a81bb18d431b862d0bda105c20e841b098211b432286f90dfe19d40ec80dd11de247426980b9286e4f5c1ae867f0d021a2c2d1889515ea2abc17383d71bf503760ec862d0c6e18d433a85ed0c8a1bfc37c846d098206bc33b85f50d1a06bc33b863701ba0154065844b0d2e0e3428c8a96871b17b431b838d102a1eec2d18895070619ca2facac115aa29ec2d18341158d076631686370c6a19d42f686450dfe105c20e841b0bea02e4269891d123e23bc0ec88150f76488c307868d96c222541c18afc8c1f105c78a8681026638ac2b2860e8d03183c44a86808beb18b431b86350cea4f5c2fa868ba86e27e233ac5ed0c8a1bfc37c846d0982105c20e841b1336268c477891f09a602e4a1b93d70cfe037478a860f082e3c542f686810cea044c0e5884b07ae2b3a340c84b15f10376a1b835d01b919fe5b08afd0d022b5206ed3d7035e17b433f80dd14f62a14340c3d727ca19d206ec5a30802510c57a8b69109603743de86a11eed19fea1b8ac1152e0f5c15293450396097409881b08ceb105c20e87bd112a4ab42b5467395ea2be43f2884b100d183e4258b5e88bf117c33983410cea183c12c8a8c8ceb0d0431085ed082e107420d8259162a2c445468607238a404c0d78ab715de23bc3f283c90f7a24b44cd856b102a044c41b8ca3238519ce1c28b2088bf0e1422f45638b522d0c54780dd167d11462288a010ce619d441d863513e611b42b18677a46a273a33ac5ab13750d662a083588ce728042d485ab0cdb158c4dd89eb086a21cc0e785c5286e1c844f28397019a17542a881f300523a3c4e446658f7a15aa322c417083a106c268891f1346076440b45639402168c4fc445f962e168c58a445188be20ec30685ed0366107420d856310e6073c91a943707260e5c1db839f01721eeca218815133623bc0d781a108a1) (ReplayFast.packedGroup 6 0x3d445ce924f174d101e06c92d328860f640b68341288e188c0fc8c0517c63084115860d07062fd418a883b1ede306499b87cd24a50366a2387e3037e0fcc072825909ea101c0fb8b95170a2e0406c8b92880f2e6c5cf8baf175a036611582f50e4a474c00e4021804200540a540bb81b21cc405d431d8e460c7211bc04b1a1d03b6010846880df35ec076806f046e101a20cc0d1005104b62a8812c84a70ff412d83d70bb603ac2a280e10362175c8e740eb82ca049407541478f8a051c1298418891717fc31d853f09850876181825b079e087414e869f0b0e122a325c3151edd1916442850725dd00de30085db07ae00dc8e1801f08e118c60e7873710960e5c6db460f8a6e08922edc3d72531172697f8954887304842998439012a12ca2d0d2031129143e06585cd02d206c408844d38c4e171430380a7270e134c255428d850a0a341da44ed8b96334226ec61d0802445c41944c590b6443a248c7bf13061312190c80b064108b6300849081bb0374116420381ba080a01ec0dd0079132606e8860898b037447944c187ae0d0a25ec38f26b2490a24ac5f30f7a35ba239c9290aa20452233c89d204a49e21a8c3d5068508be21a8350841b2674904820d254508661eb827c841b170c11740cf860a096c1eb83fd036a24346508219019e0b9432580f701e208346d5444f81c2204a218c4bf1d8110663f98ac2841b1744106436f862a492a1aec3eb25850b4e42c80e8849f113c40a4225909612f2001c24f06ba310400186a91889000e1698c1b077e000c175883d07c210241ae8c4105a608946218c1b107a0efc233436da3f625c2112c22506ba215c6204225849e13041698c1b044a310c41e872506ba31041698c1b077e093c00182eb0fb6191c2ff85211a9e30c2112c2d3183620f41ae8c41044a093c00182eb060a2fac1b68b8f0da630e4927838317f90db61698c1b06ba31040fa931117510d761698c1b044a093c1b78c450c8a1302169c225049e000c175830317d60b4c4428d5901ca053c1b68c4509b20d74296436d85a6216c00182250612310c41c82d30b42093c30e838121c60dec5fe8c3908223032169c0031882104c112800306062fac12782eb05a631149a2911501c612840a780e506bb1c8c3e6836d04423032169c22500060c0c5f5830918860bac39283eb04f230c48e2847284f318344228974844b093c001841924de306c13c8c4110ae093c00182eb044a1aa41698c45187220f41f0835d285e0af45fe435d86ba191a112cbd70792093c00182eb171e07d45d484310a861e3461880e3188a20f41f0822484f3306c0018279061510665eb824f0832310430e824110b644145d4838118722ff4457849488331064239c631175110665eb824f0832310c01a899b239211cc6228365909e0d92239c50f049d10661e88bd7049e000c183885917d60e041bd8bfd01664ad46068213188a08ac41d90e10107507c931808327f9093e1278c451782132460d81f303d631042dd8ba8849f093c5e0800305d60fb423984c50992306c0f98c41285e2ff420c9235057a30e220ccbc10992306c0f98c41077e13141f6800305d62f5c20488fd133a353420c44c9870a093a262c473107620f441c8c410bb6306a239c24f17822ea40f5838518350d765eb8ba900061e642a18c3101be1c1ca10424f849e2f045c781ef183607c4620837b181a0e045fe831520f61a9461c424f97822e3c0f48ba903e2310441b84dd17822e3c0f78c1b03d22ea40f88c411072176a001c4ed049e000c264942f17fa18043078c0d062a19cc00184c90b9231142628c1b0d5211cc5e083df06b917262628c1b07c213b41278003099250bc5fe86010b92183c606831506ba19ce8e283d7246a30c48e18c390bee496a1aecc4309da093c00184c9285e2ff42628c1b17ae0bf438082db057a23f461c921506ba021a307c37d049d172600193c5099113b626484c51836000c41b883d09bb13b462244c9849e131460d8003175207ac5e0861d0d5246fc6228c0d107a13745fe83151ede30e498184c90a7a310a264c4c51836000c0f58bc10d52311441e84c889d747bc8f382da89bb0e0c12744c987c20efc2648c3112e2269c43d840905ee1302264c23d0005093e2628c1b00062e3c0f781f517822ea40da861d0c02093c4048401268a4454747841f17ae1324606867b0dc61c2c63583db18861774126820d108e0bf493c8bfd11020af497287bb09ba30e2264c003092e093a1a1c601214a470c0288342849f131460d8c45107a000c5c781f5175218040f78bc10c3a13245fe84eb17ae47141eb88ad1862470c02880cb0686093c6068beb062a41ec61c85c9260513ae2628c1b107a0f840fa8ba903de2f0400186a318860b6c47e899d1a9a121461844c9898a306c41e8003171e07d45d4860103de2f041df83d51236429409e84c9238a032c618824f17d613ac62182f7249a25c2275cc31111a30e42628c1b00064c1442b8c2709d610a4179915c8993121426444e38e022332264c3d5214a180448d813d0686334436793ec86870fe41a180af24fd13161c28003099246441e684c50c1e138a264c38509922e3c1c0867317ae2ff45c7800304822f041e8885b06f61054606818507e2054c95a8beb04260bb484d467387022ff46228003099209045e0861507da))) (q (ReplayFast.packedGroup 6 0x199c05d42c585e20b12351c80b0e311a4e3518c8286530f7c349420588020ca206ec20501b91c8630f93628e3f211c440447f8bfa11fa2dbc6ff241112463d78490816302c40fd8b81016207ec02b8b7f171621242a54569877616da2a5c3bf0ad102c605893068a0b0f241788d4e81632e1c96985b50a0a02c460a42038a96080a38ac3d5027a072a2a3ccd10a8d12ae37f8cfc86cf473c1d1836709551c3e7338e2c8e1b4bc412f47098ff6167237bc7fb2711166e32a916680371cf400d434b8ff6166a11ac17d0fde08d211fc34b047e0cca378c3e707d62f8206cd27301b108fe1a5823e8ddf203479246e98166155a372c7cd0b2d1b8e310883481334b5413940778a9a1b8403b80988dc3013c025857880ef01dc03d92568dbf115c9f046dd8c3e170436dc17501dd1b4e8b2848722ad1af62e685cb20bd14be32e852e8bc3178435e41b7836e22fa363c61f0dce14ec22b87ab0f5a477c39980d68d7f4ba403e8126802f4a4400b814a8d7b177c3db83b48863178c7388024816f00a413980b684bb097421846bba40a35ba35ac315022e0cc2358c493090e3f5a351c849107621146a846a19a5e34b42148d2a8d2b12a402784b087a70f4c8f944e788861a84273469387c20f6c665441d9ea21fa420e4515897214dc28a44378a6e187c22b86e7086e117a346c43d095d1a2e03c857a863306dc784409181222e9c5c6811717f505fe812889d039505de0bf8177005105360a683188d032eec2da8b7c8cff2e542d88c3e8cef09cc16646598b9a27ba18cc31906e512ee25d806a868f1fdc1a3441981961062317c6df0dca00b229fc4630fd2167227ac5530b3513c600082a4883b15340e1841d087e251a20cc0d101590d9e2e780b6860b154c3dc42758a9a0d9c19940b382de02ca139c0cb083108766a188951a35038612d8305053901ce31183fd239e17040ba80e080af015c3158073037342841c288f482cf187c0dc407380ae47140b3855100e64c1c887883706060fc412d8259070221641bd87fb09e213a420784a3043a0fb41e28971133622c48e488270e4609cc67b421d80ae47140b3855100e64c1c88788590946149c1c0840f100220dc5be85b1078a2efc2a68605043a15dc05c8427067d059e0398167106e443c424853f287630820b3c38507ae073c2ed807301b609d40f98c1917ea22544cd85af239230540b3809f1841059e0b3875a84eb015c5dc805701b62ed41eb81cf177e01cc44a809f133647241eb81cf00ae2efc2ed8073178e16bc13a838902cf1f3407a847909e9049e232859c8167059c014407380ae01cc05981270c5e128c41f825909d118be063883b09d102ce03983810165128e5e281f1172502ce02b8127021202cc20791c50aa201cc12c84e9094607c433b8b92894719dc5e24109976607c45c040b38c6a015c093840f00ae47140938073018e042427885510bd60dec42c8dc707b2128c0f88b8d170a0c545ca854d0c3e02ca251cbbf16fa2edc2a68605062a08ac9ff8e270226450c998819f0b6a1eec7e28389094615da2a8cb8b03e22ef2084c5b116fa04245ca440f970607c45da4127870a01ca06cc07f076902ce1b3865880e702cc42480b3106e14fc6108073108a1cdc60f40b380ae4c1c2ed80d907ae015c98381cf0166049c0f98bbf17662ed45e282f7249d049e02b83d7260e073c60c81270fca176c2d78c151be2103c23c85cd0052032c16641278166015c8e2812703e62ef45e38bb3176a2f141dc82f70a4e4dc227acdf10051049e0598057260e0f5c0e78be318322fd45dc8c21183e1684a0d40b380ae4c1c1eb81cf286202cc61081f3178d02ce09381f307c22efc0598bb4824f2f8c60c8bf5177204261f480b281b7176c06cd1e5024e4f5c2e680cb005205bc1c640b38c1a22544cd85af2392163c1c44057836a188ca2380d907ae471405983fd04b6473c2e080f1015a034474381cb059a015c2e8829d054a0ed418290d3021102ce06c80db07e6154441b8dc709ea02cc41d8845189515463f18623075e18bc33f81bf288e096461f8c1308221544601467f86ca2e52317c62f0c4606fc8e283af0afe15442d88be9185e2fec61e8677878a4b5c00e4675981210445fc462f837e188c1d785ed0fc62e342a8862f1705175e41d8845194913d62a881be81b713d406d88370bae07ec421842f1729175e41b853f085e308229fc81b0a7d036e27a80d9238a036c0fd8b8b0bd619d4a238b8507ae188c8e781e10bae0e8c0ba817b171a10c401480d11d0e072c5c187bd02264cca33ac551170619cc5c691c5171617ac317467387ae181416681c7838e470a317d447170a0c541eb86230f7a4cc408991c30396173406580d101de02b408883a10b81036e5c380db288e301431191cf03c2175c1d18c19086202b4743841117e9036ea238c05170e0f5c07c855101b62fd42088c188baf1dcc317458f8a76108a2b8c12b1d0e063c077817b015a01fc21845518256163a29fc8491076308227ac0d90bb605a2040c5db288a05b42ce8571262a02042e68029015e0b320b4d443074251140b680f302d211c4a1240d9a4560362203d443074205b4094818e81b303649699447288a507c0b68341080e2e6c5d08b9f175e0bcc115884309ea0e0c31a8b9d2286493c2818375174d13d60b687fb0706) (q (ReplayFast.packedGroup 6 0x15c28b410787aa00d4380899b13464724468801d04fe2e5405c9345222a1c540e5810701dd097e29b80ef082e4d5c984871104bd05ee202817b03f64b4c331888d288e145c5c6417b82f607ec5c9417b82f607ec5c2417b9956198c0fd8b8102f62e5228bc5a3000505ee1df884902f6015c001818385e614a20bdc40525a607ec1df884916fe11542a585291716000c0c1838b025605ec0c744178c0e188c25c80ef062e105c28b466383f62e0a193c3c104ae0fa48808662850317ec1e080c1050235344cd89a511da21e419344f7862a0f8c89784f684db0c541e088fd04da237419745098c061422140c70701820a046a6426d91f623f4476899d04d91d9e1e1825723de084c38091bc841b083447e4111873204423a3c019002a062a358c7670d621d1a3b3c481091a123c7ec47639fe611ec7f2472b80b2111a212c75b135e239c21246f186ba26b230dc3ed02ba1f4c96c922089df110427741e7897e079a2e3c3bb0b8d0a6e1df820d053514a61f0925088db14946f74433972211b49be85290866186c64884d91926090462b88850c2e48ac63787251072216c88283810c8e323463b81490a0e497a30dc4330a52186c4429447048248ac30b8b9316f61bc45c086ff0bf20f2c41c8725102e266c8e488230f9a216c87d86470b9a140c2cb45f58a721caa294d37d17162e4c3b188390ec62df430a85f510b62e4c37f85288ec710cc12c8b948d371804a1145f58c02508c219c5f510ba4fe45c585f5199a2e345bd869b079e0c24219837b07020e8c5c291bb17051a6e5bd8b7f115e19161c08b828beb2e2c3528b93000617d4308885b23fa1bfc41c85298ec6443c5bd8529170117d62fa861b972a136632284d88beb216c8fe8b9507ea186c296902707021bfc98e8b8d0bea052494b8b83012241943de869b20cd1d8e38e80df0e8240e23a1d20325ed1cae22b870f8c924c5a372c3c507963142332c6010e5511b6236938b172114c62a685fd0c3a21f429880f100e601ac6fb842a89a31c1c2688d4c8b6f39fc6a644d193a2268a236cb8b170e2e445c984d124562e0426886a90c3a0f7438786650e4a0efc2fb80b70b6e11b4308899b0e86000c8e4886908ae208c2e686e48ccb1aa45ca4205a54a23ec46988e3040913465c38b8b16fa375c3008b9307be0efc42386ff12e2269c43d886907121d0c2688b8d111a00ac5c145c78ec64f62268c5f70b6e268c48f89a1125e211c1df86010852134419f85c70172074493c83d5022619945c1476391fe15a23b0c85901851d7645b88f6869f0d3c28d475790ba030a3a8c61d22091d3e2fe857a84c30e6c1308ce08e970bf45bf4747a30612247f94745a316163485d47438a4a2e22329c0c90ca51d065bd80c116fd102e1e2840a8e7f0f5c12444238a72108a387c70f190e211c652470f907220f464246938bee16da031d1f100c51a0605c867f8e0200d497f84b48ceb480c01a45d78b4e30ba216c315085909ee12b83150782084c21682ed04f623921b5c84b06d5174e1eb85d282ab055c0aa8bb6885b0f8c21645d3880218a412442cfa8a60b3a2cac1b7029508661fc82188a8f07dc5d745278b56000a282c5ab008e000a25ac2fb010d02ae39180aa85cf20dc217869285a7165440342c587760ee45e540b1860e0b4a023c047245602c41628b7c82771cf40e140b1858a011c0f980b1027620dc1738c85107e50ec64342e7808e0fc441b82e70bad04ee023809f260e02c4162862b00ae2dfc0af8b9309d20f4401a899b239250643ad87230f9a0da409d931b0b9a17742a3440f85f6084c87543fb8fee1962162c05703e24c1c0af83d1225a1a042a6897b25aa4c6c2ab8f5f1a2102c6023815f00764c1a023c0b104b2011a031c3e300c5011e1628047186d0b1602380b10aa22e2ca23862303ee2e941d78c2f10760e0433a410985e20fea031c22b0f69011e02380b102122e0431185d3075e16c45f44047881e02c40238063037e03945ca8057172600744d888d5058a2dfa13cc4b50e31018e274883b0c1a011c207805716fe09e425140478162103c0318505008e188c1d7867e808f20ec3068623075e015c32a870f0a4e011a387c5b118791416274883b03e2103c02b84a30a0a2ec2031c40f00c62e54306805716fe0f2405b8b928a530f2c05b42798a4e14a2031c1f700c6511c5cf8057175a2e645d783e30e4a0bc413c45058a4e1c94282406383e207dc6568caf0a4e1bfc41f8062881f103c058870f170207c45d98bf10c46511c1d7883b17c22fa4208873187022f7a387cb810ba707dc5cd45b598a207b462f440f8b6a103c41d8b94881f16d4058840f0702511c31180570ba62dfc12b83c91a9a2e545c28b8316f6266c1f58315035a23b22dac0b1081e511c31185b50ba70ebc387813a8b6b07dc05887310b6a2e8a207c0570162057c39f84e910761cc43a082eb16fe095c2e9813b042638e4207474190b2057c1e8837b00ae0e0495a8e2701424e5c767473f816207c4340873186f61c3e71884570a7637fc731870e8e5f35345ed472d975e03045ee42758a4e2e4a00dc1b30c0a09d438c86ef02f612fc00d40b790724b8203fc07f016d122e41b848a89d7211c275429185224c9a238c13108e116de42385b68e1b4cfc386409987ae026238cc1b322991ad61e186b48177) (ReplayFast.packedGroup 6 0xcbc602411586fa301207fc1f300ba1c5403680f90a6e12e45da83bb0b8a181c0d9939b042603fc05c8115177e04d409c85d5082e11cc18041398bda07cc2b38bc707c20b1c3dd93cc822b0eec44a82bd13460e4476f40ffa86e34c45df81130f7a0a1c44a40f98e2a03e408a81af183e2fd401a8701133626844d188df11a203fc5f183270cb503fe07c8c1f006a268c46887010e2a2fd4036862b0b8a0c4c10f9323096a217c05c874901fd045607c805d177103fe2e286071a62074409283970736045418982e481f301740f98bc50e2a2ed403680350e02268c46880f9177e03fca1b40f9806a268c468870105fa017438a81f3176a0eec03687bd01f203fe05c84b481f334c4089828680db472c02ec38500da32ac09c806d080203fc0a0852108ee017409a9437024201541a2806880bb04e406f80ff028211dc38a806d0802445407c80f300f2048404a805c828f0154400857c828301b409c922b061e2d1c0a0405d887a15f4441805c82831c742cd91150a0e3aa208fc11f030e2b0a09cc0ff00da04a60da86290d4610040a384010272048208fc1870281039e09c821a80db01b431680e701fe01b400181d902da0d3408f8c812731047e07f806d000607642a6862302da166499b838d069a378ca2280f30a064e6403c81a9080e013c786830b0ffa1b4a073c06d01fe06d40734109862a3ec204ec3150d1101be09a8605262615e43e2816080db01b407f9437039e0e64094839f072e04d430288730212189c915811f239e01542be88030f821f1440087f71e1a0c2c0c0809d0a061eaa036c38500de2e641c2806d00df01bc37181f9182e116c4cd91c90e523b9c602406d80de2e945d7806d133647241db406f870a042403786e2876f1ca43cb406f81fe0edc5d0844b00de33ba225c99b23921ca41be8436876f17b407f83b7241201be37c806f0b524e621dbc1f913364724394837d173d05ee9158b9a8213042407f9437017221cc0bd844b076e30d45ed8c1f09a2117e9158bee876f03fc0e783b70c16117c5e980b724562f2222fc0ff0caa50dc05c81cf076e21cc30588cd24563b9c5a38be30a522f82227d22b17cd112e07f94370172312c5ee83b324562fc21d2c72d186d05ee269810982f6182c1d283f30c4e48ac77391cf182603945e68c1102122f821d2c3a502f6189c8ec843783f230121d2c79702f748ac083817b070a07e40d686e3183e2f3c36a8be283630c3420a417b870a1da43714139827211042be416984ae06b41404111877214a207fc17b245603fc5ea8c2f17d20e142a58c1881ff168c00180ff008b51140b68169003204c42df804481d717140758165089e06c2075c3fd0a8a170409280eb0baa04420bdc4d301ff0e9407f8d8902f62f549158107086e06b46178c0b08962fa221bcba702f710dc07fc71501fe2f545d381ad03f22fec60c87e3000648ac0bd40ff81fe117c2d18ba10c5b1f8c001445f8e2a2e745cc922b17360bbc927444b84ae0f8c140443985de14a21d2c3a503f210e41c28c18887310dc1d281f901fe2f5460c83f30fc6000c2d48c2508961b9c21c444b987e1c545fd81ad089503fe31681f9035a1c542d185af0006511ca2187e31bc630141ec86e3179e2fd49cc8be3062a0d741e380ff135a163c60f417b97d23b9c61f8c0b0de205ea225cc3d0fc6000c9158ee717d21b5460543a5974e0e9421bc3410a2d0e965d383a51dce2ebc91581070fc6000c44a899b23921ca45cf43a58e22000c1d285af086e4e621d2c7110006510c1ec86e30896266c8e483a50e46117c2d793988e231b8c77387110e5226b44ce922b112a041a3b4c729135a26742254733971a07c45df4715864a0e041c187148e630c9438ac34724564c1a388cc0503f22e7a371cbaf03f230822a3c547172919d61e492f48ca748ac08345ab808e145a299c84b285512ae2558cf488a30be45cc424f8a66093a09bc4b908a1039e0d080028193194c064813701cd027604e917884eb09d45c54347868e041c2d5815f111a17262d18b8c8acf202431293c88a27159c5d744c780e20c5a1a3c381068d116663381f719590ece12b82f10b9200d21b8c1f31779059e30f84c70766059a1a3c003020e144c1c1804681570394055420b83e207dc65442078e522f82083c2070e62081c0838be282131c9412b8108840f082c1038107070a2fd2105c207020e2fd4105825f0513189c1e8887f014e3bd212fcb8303ee2e72105c5051705081e1c1838104be18a42008809036a4b4c88a93451d1e0f5489480f3008e081c0e586751d0e0dc422c828904160d1c40084a08ceb0ddc367425f8706097a1c5c5a31831097e0838381170e0e0428292d3071619d412f85268ceb0e0433a92d30a0a307c00e89ad133a471401a8bce8ceb0e04610425f9d5a04ac311825e8cc708e40234567975a2e6433a801c88972eb401a8b988473181c9ff823903a106860d080250a66112c1a644c78a6e068421884178e6612e4351818100e210fc777414d8802159c37187ef02fa053213fc5111d51041e083827f07062f7a13fc1f9020e09fc02b800307062e742ed8417098e300a20bc3bf10923b9c0c18bf284ff07e4083827f17962e7442484d30a962fe213fc383020d05ee61f87291815041e0bd81fb0cc62e040fd840525a622345c6810716fe))))) (q (q (q (ReplayFast.packedGroup 6 0x14419f867f0712109c031825b221e0c0c139880505423b5c393405b802e48ac124401781c608ac00b811f00f1005e03c82630c0e4ffc1e8887f00b609e40d98637002e07c40178bc706f605ca03cc079051208bc03c860727fe0f4443f813900b609e40d98637010e005e00184b90c3e11740a5801702460c62117c02f09d101e609c807907e6011c00183d104fa172209cc279170501e603c80470006021e31b8b7d06f613345c2405b80b6047c02d828900b604e40018107078a0fcc1e885a3010e08bc13e8c70845f04e4001860b07e60f4413e822e82cb2e4c0b28b8a845f323405b8c98810f00bc13e8c9a80b7128c02d826303e2471490980871761016e2518279005e2e0402d8057238a08bc2a8807902cb02dc1e28b8281c718d411582650492041c0d9863704fe0b0c0b285b11832038c2d88c190c0e18dc44c8c05025a0fe401286270972473c74791f701e614620b2c22b05861d3431b828d02ca31fa146c22b0ab6168c0018e3105ad09fe5f18249020e0f14132827f238a2d1c2f68637183e0ea45e7427f8c1a08ac1318c7d18da02dc6424265805e3082124c22b260d08d611a86c084570e1411540f787fa077c2e080f101ee17542e5868a845708ac5d042358fa626bc473836e845718dc02e923500ae0e2c00141738c6e2ed45be8899176d059e0788812826f14dc31381b527be11940b340f9a77e04dc22080f882cf145429b8607097210c418c84630bce10342a984c681f3009407c41658972181c31381b5190a14dc180812d1dd6009407c80d309dd04e63f1828c823f0a2413140e388ba000a03cc263005e2e5201ac719000500be38a802f006a194a017c035005e2fd40f98bb4806b00d401792d301c632ac03c8637005e038c6c4803503f22e7c1ed8bad0bda0f143ca8b9b05ee493c9a78ba70dfe04a45d24079805e038c1a08003006a168c60c934502ca18a42008e8f222a048407985a92732099413f807881cf047c07340e3806a00bc8e540a78c1e08aa01ac0a70c6e059c3148401041607ec65593451d1e2e4c2f682ad171a09241eb8b7f01c600d44d3887b03022e146e5823502e6000c39185a90cea2e2409c8274855b18dc44a89a710f6168c0018057288e038c0c08b8482cf00bc31b8167260e48d402e422b909629a41a64167805e18dc0b3805700ba4c1a0b3c00302ce029e0178637014e188402b804700ba181c9838401268a445474786c502ea1034698822b0a9a1612115c63700ba0c9493385072519029e01780030c4a08ac200820b222a3a3c07982ad08560b0c06980a68587098c5c342ad805e000c115820b0bc908ae0178637260e017491a838a841718dc00f805c81c71d2c5c940478c6e011c02b805c805f4fcc01740638c6e01745bf402f805e0964293402f84160d9403183850416041c1928629005e0f3c1fa880917022dec37281ad109e393c16f80e3170a1f34391831504560bd4161924a80c70e14031420b870a2e04017820b00ae000c1c282791bf2471413a855109461bfc31b8b7d17060f14826899b134621dc1bd82ad1709082e1c2815e805f00bc1b2863700ba2e040178107041618dc02e87150dca2dfc1d98741076602e401a899b04ae2dec5c581ad21fe2e14a2380030b4616a45c6841b1711082e31b805d00c737e45c9405b8c6e01745bf84a3076602e4909897b0b561cca017c84f1bf20fd4312941128820b7c39187cd005e0f440d8402f8c6e017438a85b5005e016c03182fb0ece082a1a6c5370e6e41cc1d58dc50fba01c200fc359024a11c41a6801f04e50d662ed812107420f5c0e5850f23850d363138131024a11c40778366845f182c3068c9e825b1b9c2a0822f086a04b4254807b081a4a1425d8fac83a74c2c86781d2838706d430186ef0e7a153420e81c30a550b0e47486b711aa095416180e51e21018e6268c53189e018c1b741cda616433c0e6434587820d121a3c31504ae084c1ca420b84163172176c2ed0426095c1f183151196203c1ca43458f7a1c1c35d406f80de50da0f6c279065e07b4628432f84f2041c62f407980f210f41a2868c855b22c41f481af062a1c4c47682ad05761dda193c99d0d25016e02d8458860314dc20b42e58be64ea207cc62701f10b2e311849e83030ee40c0427584ea10ca146c3d10cc50006000828c850f187439f423987a208e205dc65d017509e6192834684c7063428240ff90724dc207cc1b508a5021e05c83b3176501761c2805c80db0c8c13140698456438202ec0ff179e0a1c2f580ff00da353438389a3123e01a402e8c19026a0b2c0e79111084e0e7c05c827909ad017602e806d01f203fc1438d4d00d2021c4d088df0e2a2fd43de84570636061c6024087871207642d78c1880d30a1c02e80ff1a9a268c4688707079203e403687150006145c60c8135039e44441cb839b0172009c17285a907121b9ca168bf517c6021c29d873b05d601a415042e597ea19fc60f428781fe03e460b41878782084c19740ff830e017407f418783e6061c02e8c79134e21ec1dd939b0302087e1be8bb683b304d42a6806f2221061e07c805d06e106061ed840882cf07cc0a0c5a3177d04e6206841a81f3017407c8bcf01ff07cc5d840f980da017438a80f901fe04e460c816706b2000c2d4838882732fd444a89a111be1ef41e0821306fa) (q (ReplayFast.packedGroup 6 0x11c00e822d106e0df42dd80e300b9047e10e8895209a3522083c2bd181503ae60982e5187d038e60284cd1771017691a805d1a95030e6a88ce71a8a1bfc2074083935a020c4ce88951879020e04189b4810f17dc6174047802e2ffc1c280170076011c41e8837003a48a46244047802e0df401d801d181e0c54023808717b2038c61980eb178648ec06140e3802e16dc061ca691891021e00b801d04a60dac5e1923b1891011e00b8c0f07b60c541e2801d188e021c61980eb0c0e2f0c023815d18920ffc8e28bd905fa1c0438f82db057a0a6c3dd88fb1876095445888e3026a1c4c1a9857d0af60394114843f0a9e06241744087802e0f6c00e85f70dfe1a4c9a7899b05d60bf445891c911c62f64394825b04a631245e183ff02ba1c4c16c8352810721ec0154079878a102416385c304d9011e00b8bc3181e311c18a815d0d5d0076023942f003a2f7c02391fd00f218440238601285e00745fa83bf047a4bcc5fc80b7180101e602385bb285e007460140699cfe205202bc017183a31246198bd9107a1342023c01d0706009e00b8bfe803b007402b8241006e18042b18b470fb620dc2dd8047004e46fc269807900d234640888d0080f3341c03c934b1a0901e667f87291a11011e02b8079004f015c00e85bb004e18043ed856309a601a41e28c3f0c22011a029c9630e021bfc676402780a6009c00e80570c0209043ed8563106e2d1c9274053803a015c02986010fb6090460c8069839e04d4a1b8397028e0482029c0570c0200743ed8837112a2684497899b239217cc3de85490ab6009c2c185bb048246fc269869100a6044c2b585a50d421ca46a040538c021f6c41b8691004a134c1208563061e440c8df861d036649e48e18f5f072e07940f18121052213f4029898b283e0cea02bc01717da005c02b8069078a00746558c49107a3b9c60783150fa610e415c8bd9133648d40374069803a01a402b406f912a30ea034c4d300b7005c1ee83c5188e30cc42382f706d9009e00f801d803a4f1400b802717850076013801d00b6018c2dd923500d2330c0378cc702220df4662406f826a49e405c85bb00d248d41e28bc7178a2ec430884e280b7009c02d8bb280d3211c41e8cd680b7009c03185bb178e2efc2cf805b1789018e00b8bc2804f018c013806f00d1009e00e840500c601a491a8b470b76009c5f8883d02220df45f04069802e2fb4013c063003a01a4013806f90ae4c140a886470baa150c037402780c600740349235080a0c3c5a3813524f2160c11e871d0caa009c6c98f5f20a6075c85a837d031501a60348017078a18c4624883d246a2f6421c837d181d01a600b8c47002e211c91a943717b202e438085c680c701a40318be900f31a442d28be480c701a430080630c260f1403c823d25e6011a03cc691047501a600b8063003a30ec5f68c49107a19b2031c017003a16ec61d8bed0cda211c6238017106e06bc6e99073181e1f340ae84f717b2089429d85a51851007602b93c5003901762d286911a81007602b801d17722ecc5e2887327d62efc5e3861125ee20e42d0401d80ae00745f78be310e64fac5f48bf1107222544cd83792392081a00ec61300ae47f400e4047987a30fc05b8c2e803b015c1e2801d183e02dc0238c1680b72254308874280af005c1c28c1c808f08f401dc017183900c600b82c0805f005c624401d8b76308200bc01d002e07ec0f984050c6e4b4c5be80310006011ca2386230e622e145c1802f170201cc0b3887d01a634c4215811305ca2e32017c01703f6007431b840525a600c400180470e6207cc5be9447170a015c1628b7f005e2e5422a82570ad223ec15980a517261c8c09b4031802e00740fd81f316fa48ac00b801d03f600bc5ca81f30c6e0cbc5c083b900762dfc21c8b850b462e3400b81fb03e600745be83f91702101496986370c4e473c74785c101e610ac01880b901a613445c5403b802e101400e92d307ae07ec0f9832f005e2e545be86370b462e343b992d50432063c04e8b84803b005c02d801d080a1e5200ec05b0c6e005c0fc803b00ba015c001801d020e2e6c1dc862723b2060c5cf405b8416007201dc01d0c6e017400b81f9005e007c5d7401d802e18dc02e8057000607cc202862b214248d40a040178076005c0dd815f2456005c0dd803b02be0f2c0fb81ad0c6e09e40f68b81003a000c0238057288e2dfc5c2825721fe266c44a81c31719007601d801703ee00bc0dd854717020fac0f6827925a6057c0d686370b462e3400e885901862dfc12b821305022e2c113837b170a020c034401d802e00ec0fb86370376168c5c68b8104f200bc2a3860d079617bc5c98165003a16a44d6805b171100ee1c2803b070a005c0dd862b21422f8c0838637002e017402b8003037600bc371862b2142189c8ec8235086d016e4ce824e8077005c0dd8794802f08ac00b803b00b648ac0af405b96f600bc13182790c6e151c12f815f173606d425c805b10b2030c5cc82130dda018c00194470c461bd45cf8411174d018e44c837b173d016e017851300ae149a01dc01704564b4a00bc22b002e016c01d922b0946018c13181f1238a484c5d88715017219fc5da40638946191403c91c524261a04031407989461544023800304ea0fc41e88637078a168c399860512f64b549ff80b90b52) (ReplayFast.packedGroup 6 0x43ea0c3c187173207a45d8418782be18745cc81af039e061c87141cf835e073c9828bda839f2e645e885b303ea338a0d7c61d220a2f6c9828bd10b662f520c3c85703ea33920a9c189060e104c1c0803081d312e429a861901d104be87d800281d30d8c386851a818f12ac38087071ae102ee017884102e5010e0048063039a0f940d7802707a20f140218141003e073c0af81650f7a02ec24a88950e0220dc0b993db068e062205dc9a111be061a021c12f01d2214c1fa83d10012018c0e68027008605943028153031a0f140d780bb04b20614063815f03a6084c85582ed03120b5418385330e721f743fe8cf70baa0b3c3d240e98012018c0178615025e0f440e68027008605943028153078a0c541f281af27fe044c074883727b60624176842d02be239447591c51b8e0c2446e886b11660e8c1d38331065a076c3dd821105760a7c30d80350006177436390d881d300bc0c68027039a002403181f101d21092097c3d10012018c0e68027008605940b980b1005e20e4212889901d31f341b480028163213c0184043878a0c5408d82e50f7a20dc19888db0b4e000c0218173107204ba021c15307ca238c1a981af11da22c49ed818904ae0adc0af828b018e00ba004c24107e60024a238623047217040a780e9008607340b8815f0e0e02c41c0818904f6009a0ccc3150f7a46d2021c00901d20f4411c81bf19a2173431187e307e63a3c741922f008503a600483f30c4617041d7944704820f4420c81cb022615fc0b980e9025f096401740e9907215c4044407da10a06647e7404381d2002411c83f30c461704a23824107a2075c38e8381100a4ad409782508013000c00e837b245a31ac02181f307a20a2431386cf0012072a021c3f320960f441f9837b0086000c00e91c5002e09044cf807d013207de2d3816483e70dec001801d07e60f44385887f27fa13b42e0404383a2010c2e58e8e83e305040e68027113200ba0f6c1730dfe05c2021c1cb03a24994021400987e63bd400485c083c70c5408b832c83b300ec42381728327064c27a80d682df159410b88bb02dd005e00b843283af005c67841cd802e303a0c4c01717d905ce00b8c4682e3005c619416f802e16e20b3c0170b79059600b8c3a82bf005c5ec414b802e2eaa0a0c017172104ee00b8c288273041c8e6413787960f145ce413580ea340a098c0f102f1049e41e8d48824b34fc41e8d64815f02bc8224123a04a016425e411f8c2e108205ac61d24fe02d412640f585ea0bcc60f40eb8a7249ea071c017106e20f424d8c4881b3180448d4087803a000c05986170c02190c41b928b0cca16ec00f82c5047a1a440228e8b03b2119c1be808706522fe40758c00810f1c7474582c501b20f840438c3518222f1461e85f70e5e0c540d7899b057a09a41a2408785fa0af4043934e81b330dc0718bc7187e30b40b8831b085242f428180f48167005c00f801d00062ffc5ec804517860f7c08f8c472862312441e812301660362091c017003a000c0228bc3003e2ffc5ec83df023e311ca188c490c2a20f46198d4d133647242c781d901b30df406c411f802e0074001884705fa0af438f8db31875036600b8bff18761ef406c40b3826a0e4c2a681cf286e02cc1cc80cd034a509428487f700f61672083c6ef027503d60eb9056816717140d48d31019a02ca06cc01717fe30741628bd9178601bc61d8c0f199206bc4d089a7057a0c5446f875c8113005c5ff8c3b05ca303a041c4e1113900a600b8c1d17b20bbc5f6401f870a0006014801d000618042ed80010246007a014c001003a000c01487e507ae073c12987cd002e2ffc60e8c49178630ec41e85a10eb500a600e80030002176c00fc0f508f202cc09380288003007c000407f802e2fb460e82f3002e2ffc5f68c1d189230ec41e924e80030074001807f0fda1f94201810703261f7c3f485db238a0f5c0e781b30412020c9489273011205bc08f844500010226948928901b1020e00e800300fe1fb42ed83d704ba02cc6678083238606a42e6838d0dd2026a041c083034e0222083c01d000601fc8e281070c02048e30f80818ff6190a03fc01d00060f5c040807f0d7e0b340e581a30cb101fe00e80030bb60f5c12e80b30b3a0a0c32c91c308ca01fa090c83d05c9036697484f101b100063fe87fb0fee41c400086a6823f155c22b8dff256e1782083c01717fe2fb402d8c1c81070f5c0d98131024a01fc2f180d880df005c0378bfe80ff04c4092807e80bb005c5ec8c0f186616dc624401d87060072023c83d0e5100761c28047047a011c30092f3003a01740418cd9003a020c01f80470b76300c5fc8c0117960f8441e80eb8bee030e17e934e8107011c30092f3008e007445680b9246a2fe46008bfb0d261bfc4d1891f0d2211b45fb405d97ea00761c280470c024bcc023926d008e08f41be80470c020074400805d04c20c4c0418135039e50dc2be83971ebe01549728ed28107011c300805d039a20dc1be85bb018603ac1f0808281d7011c2dd837d106e017430081cd01861a4408f40c38626038c38e80c280bb011c41b837d0b760074116923501d60174194808381061ca460882ff020d03ae023860107ae470c0899235106e0df42dd80ea823f047c4cd91c90e5234ac2d28d2e81c7304c6258c3f17ba0f6c3de871e80bb))) (q (ReplayFast.packedGroup 6 0x77402282af002e028434c403f803600c42fa81dd007e0fcc1cb804b00b20144852859d02da01f201fc03f0036188c28f84bf09bd00fe01881dd01de1554199403180621b74018862303ce147a018c01b0e1e0054915801b0062188c2e0927f0a7a17d40568045055e014c02b809f083e058c38e8801007d027e00d85f500fb0114033405780120f341e7814905321c7406f86550c9e405a029c053008a006c2fa80a080a7511c00a922b00a648f400d86230bea0114157807d02d2015a03ec01b055e01140864053803600c431185c124fe14f42fa922b015a005402282af0cba110c07986bd013e216c297803f014204aa01fc01700ce0f5420f8b47061e01f49d0803f033e3f3a01fc03f00a61ef40cf8fd080fb49e4148807d007e040408d80528203067c7c740f38d7a02b400d865d036a00c4311927f09fa0cf467d40ad80620e7c00d81b5017649fc27e931880b71bec02c88d88063006c93f801b015a14f429c810102ea05f401883b1055e011431181b501e603f407784fd00b602ec09e805706b602840a8816982d201640b6c7fd019105a600b87fd01920a9c356415181fa0d6c022801700ce0e0420a81490ffa0c3414286ac829b01ac0a3c8471072308209ec01b055e03cc02d817501de011442d8539055e04f429c80a0827b019c086c017027a067c086819b1f2104f602c812b900a0322086c805033611ec7ca40bb8bfa0c7a056c70f003500c60188633003614e401285d1035d00c600d82af0c4649fc2e085f501e6016c01880bb0e1e006c9158045002e02b431185c1288e06d41da85cd0c7a165c11f8415021a1d5434383350ffa1ab205dc01b055e49fc31185c101e6016c018922b0176192431e853d036102ee00d82af24fe188c2e080f300b600c4056c85b013f006c311864280b7180420f8ce08063006c2fa9447245606d41da82af008a188c03380a1070e0cd419b88d925be14f41888031100a1ff402b4031819200c40e94057a786190a018c4e7168d006e018803b008a050402b8027036a48aca238189039a006c02d82e7034210440b2401b806200ec022814100ae009c0718e31082200940fa81650036052a018c057004e0f14004814b035a027c018815f2456511c0c482ed039900c602b809f106e1d84018409f8012052c2fd80450282015c0138117035a0fcc1e28623036a511c0e68315266602243dd854d038609640b8802f07ce06fc91585c1031205d429585d102d2057c1e7876100d61c944b8809f1ae6266a04fc1ed00d605c419192730cc219bc8ef931b0a06144409d87170a4a46b202bc05704b2027a052d22b0311027e05d80ad00ae05340da803b05ce027c0e6806b02be0624061854b0be602940b840bb9956015a056c57100ae011412c88b880af0e0402b40a58342059202bd22b008a22e4052818907aa246c2b881cb0c0e02e402b40a5807600bc05280e3017502960c4803b008a188c0da88b9288e04ac09e8571039a063c07780ad0052057c8e784bf06ce0eec12b8569074e072447d85e7014a164c18e407f80760bcc0c4404582da0d046f187e30c460e0c02293370cb21b2403f40458ff605b4a22804521f6191c2e685030665011602294450ffa1fec3e68de307060df41a0816d0fc6188c0a3837500fd051e072853f0a06144401d8027005e06240e6814b06de0bcc15f81ad11ca23ec1ae818102be02ec0c987a281ab0f7412b820d0ad1001600280d5244a3eea098c131091e123423a8fe682631d8c249847d232d004e2e6801281e316242c590ca81b30e5c6fd407383de005a035c17300d620dc323817302a22f140ea8c1f00d620f4625883709b901ae0a88bc508be05cc0a88bc503aa307c0358bad03ea2e4c8df8c1100e6000c1df818305e6312c426820480d701cc00181d5183e05cc0a88bc50c3a00745c980d91802169c61e90e3039e312c44c8c1107f20a1c93f8e8f0b822f6c0358bef0a96121461a406b81e204c4215806b028d03660398003003a2e4c44685a7187901ce06c8073175903660fc8c0103aa307c0fa8383172501ce0fc8c0102e605445e281d5183e0f5406c90a5027a02e40398bef03e630d42b884d117b507e60a88bc5288e304418a81f9187a10447b78b93008a2eb20fcc17303aa307c0a88bc50c3a4c0c0fc8673175a07d41658b9283f3075460f81fb168e07e20fdc151178a05cc2988de3175a07d45c941f997b615340b98151178a187498190e303aa307ca238c110cf2312c1f081b5030201e447e87bb133a1bec3978c3509b6122a0f9c17302a212145e241d5870a2e4c0a88bc502e61d4461e81d51822076ea2381d683ab0e04600817302a22f143a88c3d0f7a216c0048bad070a2e4c08b83cb0bf635640a78199062a1ad446d88e111c6248443c85a721ca000c21790fb189617fc1f38c350caa0d5c1a986fd0e0a133c05f80bd221e1f3c2b5820317dd05460ea8151070a2e4a097c601003a04ba0eac1d52552307c0a88b9303e60c9400f808717b505460ed817302a2312c9f581f882a3054400181f302e607ec41b85a70d0630f20fdc89906f630420a8c17303de307c42d81730c2e05440fcc1e9175907ce60081d502e60e040f9942f255107ce5c9838103b707bc60f41d78b4e000a0e9d1db08fa124c8af40c38e020f241ed80c2839f213487141af906e) (q (ReplayFast.packedGroup 6 0xe844349347031d046e235816680cf122403341138dae019a087c48700cd04362478066821716b403341018b4a019a07cc47d00cd03de23d806681e711d403340f188de019a077c49300cd039e2468066814b03c405240c3908e030a05ac13f016901464048050810f101404340e38abe006a06dc6970e55034e2408066819f148c00d40cd8b66019a064cba703d63062060cc0503d62e7a059cbaf03d63082015cbb9178e0f84423809d16fa428411e80230d26269c43d838300562ed2056c3831769029e2f89418814b43042c691a0813f164400b408f948a2e72044c1b3036a01fe04e8bb903d22e8203ec10b021e018a037c56d0545018e0d4809e80bb01740c8819d1f49017683181971f25015e35884b300cd010e2928066807701ec27c80bb08d100d60478066805f12c409880668053032403340278852019a00dc02706ee006c01780028037009c00d83830281006e00d802904b206344b4402f80ae00740a081f700ae22340134029805e00a441e803b0702009a014c027070200d401780270706057c014806b00760be40564035804e015c01a80db014900d6017802900d600ec0138057028202b40f78063019e01fa014c03b039a00a401a814103de018c02188fb23921ca403e404380760efc0e68029006a05040f7806307ce01742044035877e07341f3802700ae04cc91b817112e2269c43d935e805307340af802902820e0c013402980760eec17e81ef0a5201f40314027808600ec02b80b312d2009c021803b01c60762013c035004e010c02b803b0166050401481650236076c04440358086015c01d80b312d100a6021803b00ae02cc4b480350052010c01d8057016601bc0f88673000501be014821900ad00d602b85d30053010c01d8057016625a4915815f008600a4021803b004e062401a806b0e02035201ac0430076009c02b80b3028206242b488fd133a01bc2a580d50c0a05c437c812d014e12e429b8317004a00d406680d303de07c403183f902f203e40ef404386f6010a052c05701170074001406780ce305409d838510b603dc1c487510116000c2d38c2481170e241c2808b1746511c60380c110b60e043a890fb014a17a42ff8c23184a2fdc1e58199115e1bfc5e8875700d5030600d8388816315342c0408b811600241c4408b982a019e1c480b1008a04ec0588389080a019c88186010cf206bc07980ef288e022c1df840911fa26743499226816302c407980ef080a019c09d80e7106e0304616800307120efc2948c0706860d441eb8bf717a21c0406a8100816304ec00180e7106e03046168389237e301c39489ad133a02c40358693047a308a073c0c1185a000c058813b071204348df87db180e039c2ff8729135a01ac1938c22821b04ec1c4840502c6019a080c2b117c903de2af801681e703bc202806701620e2409d9207045a47a2077c0b11855039e20288410249030609d86a9071102c69c5813a814b044c8858298813f1a6400b4001a85e000204ec1ef03ea2e5a04bc4471d6a1112045c3db07c234ca038cc0518322e843258bf480d3025c050807b0951010e021805781620e1402b405d85ee029202bc14b0372015c03880b1011600bc01d883d039a017401383151ede0594034809f136a21ec03f818080d320f42fd83bd07fa02743dd80690201027641e8de3013a03da045c1cd00760f6c1de80c103120dac10d81d90bf6022c03582ff0075022e12d836b269e102437c81ed11fa0f4c073808a818344540729345029e073415480c10aea212c39184a100fe1f3411040c18076073403582f707b60ef42fd8847269e10240f688fd133a04a41c1806e816322e407980c1064a02c40dc8071039a0504060806b005e20e444c807c8183015c0dc8761117101c60dc8ee700e1022e4ce806e80e30dec45c405780e2015c035815f0372052c060818901de3be4017808b10724ae444d40ef80d60bc4380814b0bf60f1c01d81d907ba4d3a060c07103720dec0a5803b03ea05ac0a0407180ae052c0af81b9035a01740388027039a01ac00d80b1000600bc36a80a480e3073402b806b02be052c01d83db09d501761c083831171015e02e88b906f60e040dc815f00ba03bc017810d039a1f4c001862307ce052c0a085fb0f9a21641f983c7035a009c08b83150426078c46d88e111be170447188ed10f226840a7835304aa095c0e282290312054c02b826b04de0b849ed81991032205c39a839902ca1eec182822700e20302086c85903720fcc0af805d01de00bc0458141029604340c481530702009c1bd81cd062a0f9c1e3821303c6236c9ed91c911c60e6c414900f06a904360af805d037205040a581ad021a0dec0e6410d8036000c0ab84f701e70e0401340ef995606e202ec1b9195606e4077816b037203bc1c2803b07fa00bc41e80f300ba040204ec09d00050406a21800281e703bc6f581b881df052c0af83c703720e14017818907d600ec0148ee7039a20f4480809f8e52027a03ac60124f2470c735807503c90306875880f21d902b64b481cd015a32ac01740ad80760efc41e852900f9027e02280028117184403ec01b0005016e2ff84b90115015e0b880c10295014e029819d03223e02029d011032e3dfa028c14d004900fe02d84ac8063006c0188e790c46147c37b90fa806300fc00d80310bea) (ReplayFast.packedGroup 6 0x6c30e801d182e011c00b80091812511c00191050bad00260618c3707ce02d45fc8047002e0c5400e8c1700122e9408b801b0bf60f2c0d6861d220a30bc20886cb01ba066441c88db00d623b43b0826f17a5030e0238017003a305c00d861d220a033c0eb8c2e816b007403cc381182d011e0aa801d82ae000c0618bf902a630dc00d861d003a005c05a81f50b4e30245d28c2f09822f4c871885700d601e4227401d82a630dc41e81570006030c5fc83e1003618748df801d18122e9418a87d3008e042408881ad135a26bc0a7840b11ce17041aa83fd05562f9a0abc0c317f2511c60480b502ad030e06181598706005a0abc045002d030e00d81f5174a0d444468c09185e17cc2d380030cca01ac061857117a502d60a98c37003607d441e8411174a226461786010006153405a8397038e429205ac601050e49fc05a91eb24f1054e354801a80e7006c5d28073177a19ec9a2806b222a107c0a98bd280e72e94067808b00e505561c28c1682a705540a984eb1749055600d83db092e30220a9c5bb0035021ea17808682a343142c691a6829701fc00b401fa85e007a048c003013e06140a4809102aa419a0a3d1fd0035031606283728283042c001413f82c6006a09ec4db00b215cc3044095812a0bfc035413b89fe0212099c8370c7a130a098c01508d104be8518fa7048642ba096c12d01ee03bc7f4412d9ff603e48ce412b82563f6c0878ffa8257019c0779188824b04947f480f11fb5049603380f922fd04860909187021a3f8a090c0d300ce3fe204ed4470139027e04f801a823f096c1fb91ed0b290476800810f1fc5041628181048237400407b8ff0820b4ebc28082e281d7015427092cc81c31864070932f2681038630c930926524aea06ed0e524161b2a06ac01b100a157a063c01b07de185c8118d7e81832014401847f003502fe29c801a817b0e3c00d40b98a7a006a056c6470035013e30b86f48077013c22380650cba00ea051c1ef177d025e9be801a80d301a402b40798e020bf442080d480e3010c0898778806f0e1401b404d8cb243ea01bc01b034a01e404d804d00e200dc5cb800300f2006c29c8647106e0df41c1927b01822e7426680b2812721a429c86de80e3013401b8079003601c4982806b0a7249ec0154071809a03d403890450146037c05c8037004601e400d81a503d60df41c1930501822fd403580930136000a049c31507ca099c309815d0126032433e80b3028e48ea049c3c3062a17e40d6811d21ca152445488ab11c623bc476810511be0d4c25b832d042a0372038c04d00f2024c00d81a7012e32743238013015a07ac41b837d070620043a78070815b069400d8079012e12640498c9d002607f40018647106e00dc1be8383260a49ec0924097809a00dc03c801b012e0dfc064409780f2006c0758383012e01340f5855b00f2006c1be9305029a01c204bc097009a00dc07a80230bf22ee41de80ad07062ed405f81c50ac202f445540bf806e2ed45dc855b009a03d401184cf023e12544d080bd91be1b4410f40ad806e02b204bc03700f2006c0d281a7012e0e0c05e811d176902f6830809b0006162c2c69089211a12743fd86468137115c0964097834e013401b80f5004601e40d281eb13c206341be838301822fd408e9061202a056c0ac815d017e02f42648937023501e607a8037009a006c0d281a7012e01ec04d804f00f2008c06380c9004e040400180e103d60df41c18bf500e21ef408e883721160fec87d40e18202000c067837d07062f1c0568bb9176e04845da40c7812e01ec04d804f0036069c0634079812e01ec04d804f0036069c03c80c78bfa04ac3704079812e01ec04d8049270200dc026801b034a2e9c08083830006185c0678b9717422e7405983df107a0af417580c705fe01e40e0825b00d603840c983972489025e07a8037009a006c0d281a7012e0194098812f174d04c601180c9004e04c2097c101025d04c6098811d015a07ac1c18bf482634184844858b025f04b400140ad823a02b2064c0c9177d04b630b85990e12173432140978036069c2fe80970af204ae2be85d51002190a04bc01b0bfa03d40d281a7009e025c432800d0006175432188570ff60294094c11300d504965e38bb5176e2ee403582ff0221047e5da87bd177d00362fe800c81eb08f400d407983d61142026c01b034a069c93c8049003a01340978003023e4f9c384404d8036069c93c80490002069400e8f5f025e000c04d8709093a4b7201bc01b034a18749f685c1072e01343008037047a3342026c1a7034a006c9f68079009a0492063c2f31735025607a8be2809b069400d861d0b820ff41d18397009a0124063829d1e1a0252063c311061614f46c68646812b0e0c02681a5003618742e0839700920e8c14e83fd008a000c11e91bf18d2023c0944079834e069400d91bf0c3a17041fe8c6907b20e8c1cb934527160c4404a812b009a012414e823d008a48fc38e8003018e04a432a908521d606f41958b99173e20f403c4129a03604a42c5858d0ffa0b748b0412b803606949f681a7024b04946ef4129a056407c122902e818f1c7406383a5206102560d293451842006c0d2861d0b820ff41d1839727da02546ef8b0300924e2c188829d00d62e845f186d9179d025600d81a5034e0254092c61d0b82)))) (q (q (ReplayFast.packedGroup 6 0x2a40468055022e02ec6bf80bc80ab013c0548055022f025c05e40558b9e013c054808d00aa02f608691a880ab35fc06d8138809f02a40468fdb1ff636b434b804f0886111c0808015132a0c7c27c8116809f1a5c6d6808d0212035c25c80bd00aa4e4402780e31c2e0d3a054c0ef0151044e151810909f215b2076c0d709f2112405d902500c502a60738ff5017204a202dc0bd00b601549c886610cba03b42ac409181223fc40798ff88123043407c919a81030404034889c80ff05ac023c04701f20242023cfc901ee3f32020c047023900ce06e8032807f01048ac80671f9900ce0198039806e0282019c52f106e00944028177013200e40108033007e1a7c2c3403f900a05dc040852f007200842818837004a031404c871d006600fc0f087fb00fe000c3ff80a88193042c00b40a980d6044c3a2812f00ce16347ff407f89f202640408801100a031441b802508ca0c640a3867700fe032403580090152009c0898fd9226e090c87b403f834604ec044801680671be40318033027500e6402817710021fec29780c500720ce486a92fd0d3a156c01f8063002a1c5c28e8003010a1bac0bc810b002e0df4054874724560c440be858901f23ffa0becfe7227a091c8af417981de03dc7f58fef1f5e3fb47c886b304021a14195849082ef015c9c781758202045a03fc07f1bad05ce03586ff001105c60348442813f050404f416d85ee2eca078c0f101ce05b2078c0f101e6034c8be40f1a30603c48cb416d81ee043c8bd40b18222040405840b381662f1a03ec7470316111403e800c82d704b43b28753233e03e47fe401ba4da006a049c0930035026e04d801a809b013400d403b8076006a006c00d0035013e027801a81c3038400d41698d36006a000c0010035059e96e801a807f00fc00d40bb8176006a02dc05b003501d603a801a82cb19c400d40138026006a074c0e90035048e091801a82c717d400d415f8846006a0aec4a50035056e940801a82af125c00d41558906006a0a3c6fb00350516977801a826f43ec00d4135a7ee006a099d0e30035047e9e7801a823347e400d4117a516006a088c6170035042630c801a820317f400d40dd90ae006a06bc5350035032e426801a818b216c00d40c38c86006a05ac6410035029631f801a813318f400d40818c76006a03dc601003501a62ff801a808303bc0878fc6803f007c3af8771021a3ff200fc01f2282091c7f9401f8eb203bc7fb40078036007c00380b5070e006c1eb825b036601042f185d90bbe1804320864310d204ca021c0431d263ea2021c19d032e41a2003c01b003e02d40038386805b1a4400d400780360f5c3008007238500a60218008804312bc01440078036030c00d83f7003e0f5c12d86010366471400b80070042047c1da81b706c20d7c2868003005a201403481d1028a020408581352126026403d866b014a06540628245216103162c482452159026638d810a8103096c1478cb305c100b600d81b3003e0f5c0108683023d008600d800707ee007c30085df0bb200842bb880121c5008640683ad046e008497580c506e619743fe87fb0fda00b42348028805b197c00d400780360fdc00f83d70c0206cc003811f25d60eb42ec808106e5001e00d864d238a0fdc12d80d70bb2001c3fd90e2800f006c0d983d70642203406e85d9075a15bc0d5801f002e18041b98703100e20dc42b80250b0210ec152802d019602640bb84610006067c00340dd8c5e036a06bc01b238a06cc12d83f707ae0c8406e810101ae1a7428e90e9052e22b2080c01b04b60f5c0d983610ade19340d58601054a0264080928b00360f5c12d8601036618ec07d85e709f6424a080c01b100e413c32340ff90d2006a06ec01b0c021974434844681a31bcc32b8da88187034445640b5898a006a04bc995002a5022048c0ef22bd010e021806a811f03bc0738fca80f33f340869164808f03bc033918c806300c479880ef1b4500c608680e71b4d008e00d86a500460e041bd8bf30786302c04b806b0036216c0048385002e169c45781e900062f345db80cf079e443c1f98c130c8e2f8420a852105d603fa011c01b10b61a0c0118031008e2efa018c02300f2006c42d81bb001222143a88381187e04dc04b806b107225c44cd91c90e5200c2011c023070a005a011c01b00460e0403c885b011e0242018c0030c8e141c2818030812301ac0dd855b031a052408c80090bf204dc37f8199180620e484a852f24564bec5ef8725212d023e0dd801b00460e042ad818d02920464004874d0eae4c1406f80a10122023c01a8f7e812306ec457818680470e0401140878d56006a011c385002e021c3de83c300121ad446f89a10462008a043c1e9176901e61a481bb003614b40678381008e01e42ad8087176a1ef41c287f70121021e26c801a80f3011c00d807309b22efa039c67d0035011e1c281e9002d007600d850b0201002600e8bf9001201e2011c09700d50026202801d17f200245de801b004607bca178016803b007400b8385182e00245de801b00e62f4c043804680e7305c0048bbd00360004023c1eb174900760048bbd0036007461b81e9174a01cc9f58c16803b00245de801d107a305c0f48147174900760048bbd003a07bc60b401d80122ef400d801d00061a6c0f48ba4803b22641bd8c088013) (q (ReplayFast.packedGroup 6 0x4403a812c802302e400c400f804e001406d80210172003c1c28011002e042c00a8019867202c4001401581720304008c00f018a0e140348137013d003e06b8005004e0084007801501a604b2007c027000a036c01080b909fa141c00f800f00a201ac05d833900fd003e00f80d7000a009c01080b90626003c008800707ae38e40bf400f8172035c002802706260b4401080db06fa0e0c00c800e803f02e406b80fb01fa141c0ae84fd021200140138021054e036c001810b002e0df41c1808b01d6007c168831300321fac1cf80d500fa018a00cc0b90d3a4bf438b8295003219bc406866700d9007e05c810901b60084028806b00de01fc34e80330e2e201c33786670fe1005605c8109052641da008c0fd0295003e0b9812c801b0014013838506220254023400b806619540114005800a002c006800301ae0322006c005000600dc1be808b070a002c05c87ff004e035c00680df21ae18e4234865d0d9a00440078311051e48ac0c58058801b002c28080d7000a00dc1c1837d070a140c05c87ff004e003400780d1029a03ca007c3850172041404a803e801b035c3268501070a140c05c87ff001a0414189804f01b2017c2978130801b0e1418880951d91002e00287ff004e00e402b8031001a02341c28109005200d403484b9004a002c288800f002a11cc1888079003e01aa01ac027000a00e40548056804b042403480e309722644328815b106e002c074802503fe0052014c08b0091005600785df26b2016a006c0f50019003e00c8015088219a2006c0050282005a005c4d50149001601c800501ea0382002c005028a0014281899f070a038c05c837b070200e4013800b05a6164c9908c61001a4b1403a80228017038c002816907020e1401c8119020205240314005800a00e4088802701c6005c0058057014a059400484e501020a8c812802305a6017426580528017001401384f90172038c00b8039019e00d4014802500160b4c00781128053033c01c80e3002e13e40448029020202ec083808f121e201a014c0b9019a00a201ac055008200d405e80cd017600a60578839024d001601380e300760234014837d275e00e404c80dd000900ee0718027022200ec153803d02660a8a01ec37d275e00e440382c9011e03b201dc045003600e40678041070a023403588390165009e01d8037011a009a01dc80501860284013c80501c63dd4060400b8072002c0488121004e00ec8d5810d200100ee07780e71ff1009e06380e3012d002e01d800b004e046c07780f92345009e0078041004a035c07682a70ffe088a007cdbb01de3d52005c03d00760104013804d0b1a000c0889337001e0ce4041800b0086035c1514043809a163402081230085013680680ef2371010e02180ef20163edc7cd824b02dd010e8db9121206a424413b816e807b00ec0208025004e010c80e810b032e000c08d8dbb01da201a01dc03b089a009c2c5803d000500ee01d803d00061ff40a8403d8ffa167201dc03b002a0134934403b807a00ec033804d004e000c2c687fd201900f606b94088077009c02680030b1a1ff48ca4027807a431c06b803d218e02fc01390cd007a431c73a8e77021e03dc07790bf218a00ec7d44027807a431c08184a7021200dc0134103807a431c05f8fa91cea39dc03380f9217e43146bf809702021c8201ec5210159009e0508e751cee3ea403380ef217e43340138043007903ce02080e18066034c01140db81c203dc06d40e19b4e03e478e40db81de367a068c31107fe013a047c0d104e208ca02cc05901b6163408780ef1fc101e6047807881bb0e0c32640db825e16347ff91470486447a06ac5732049004e08880130695034e0468172818702e405640c1801201840354075817205ca025c075009634f49bb9386817b36a40878d9c815f35e44238d4a811b02e4046405980b203bc09740a982ea050a024c0f50c7211a44ca865d02c2015c057804901c1026601b8056811b0374056406581ea05d40324085975e1f4c5cf40618dfe008a02ccfa1021e3e9a02ac05501de019c78040559b4e043c6cd404f86260ad41884023809e03e40278023001604348cc404f8046002c7f480f31fe9002e011812d0046002c092403d81ae005a005c00b0ff21a5c084813302e2030a005c00b213e0304027400b807a03e4011800b009e0554001858d2186441c121893b227d013e34b80d7088500f60118fe9024a04b434b880510061ff48049005001600f43d786b90b1215743048fb300b21a3c7cb856506561efc4be8cb913124d9c801403d801605542c48002804f04f406d4023807a008c213812a8047201408c803d00ce015404c810100f602e401e8427009e4024004806b004e2e9c01188471831015601e805501a63fd202ac0670079013e03480d7277d00f6054804f007a035c06a80bc807b02a401e8f471e0e1a5c107403d809e02a4046805509f20214089806108c602ec01e8d7f01da04ec04c880680c30a9c3ff809704a100f60468113054e140c27c80bb010640946bf9033211e446482c91b32192040c0ce820100c20cac01e408580aa02a48c486c3010a42f40549189009a000c2c687fd001501363fe880500990216280918f0172023409d8085089201ec04c80cf0016464c40e814d00462eba02ac055009e04348c24055809e) (ReplayFast.packedGroup 4 0x23407a80012456000c03580090d26269c43d899b2392211c1df872917e20bdc952400b82a6000607a8007002e0004005800f019e032c0018073003a2e9a007c08d00162ebc03580f500121a4c4cd91c9172e185442383df0eb6001c00b837d010a000c0af808d00d603d40048693134621dc42386ff05fe01c2005c08d080a01ac0f5802b011a01ac07a800903d61a4c4d088df0016003c5da83150d9601cc5df400f81ea0564003c1f50022001c0f78b96800f023400a83bf00d6211c07a80090d26269c43d801101460234080840500d607bc08f888d001e0b6c2048bb1000e05b2008c08d00d603d400486ff002a063400c81f5174e01ec0084019831a00640fa801b00e62eba00dc08d020203d4004806b0dfe0046008813e8033023403580f500121a4c4d3887b108e0efc37f818d07c207d420482f702f60424080813301ea004200ac1f5011a03d4004806b002a0efc42386931336269c8e4887b03de2e5c00c8b9f07b6102417b817a803302340358157013a2ebc0018e4d02f5005603d80ff0199004607f80330096008a005c157176d00061c28001011a006c07a807b01fe00dc005400f801e0fb41ef8c20801f2ee41f08bc6801b021c002c027000a0034017806501e1003601c80d70172003c00680170216009c00280db0042))) (q (ReplayFast.packedGroup 3 0x234007800301ea0014004806b020204d407f803300ee0182007c001001e2e8401680f5000a0322007c08d000e184407a8005002e0004004806b079602dc5f181e924562ee2005c08d000e206c0a64005801602fc002400b811a0424003800101ea002403580ad016a059c2fb883717421bfc1ce83cb133622c40058003002601140a78bb909e602ac145400b811a02b441b800102ce2e8407a800900d6001c1ce899b23921ca408a400780020034610800d000201cc60c80cf0006032c00e400181ea001c00b8001008a023403580f500121a4c4cd91c9108e001c00b80011dce000c915800b001e304c7268be0801f) (q (ReplayFast.packedGroup 1 0x407a8005002e002460c80cd0212003c001800b000e000407f80bf02c6024c22b809b0b9a02b439180e50b2e053c3fc80a70d2a1b6c5dc40098212) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40473 : (runProg 6 (evenMask 217) (s40473,get4 s40473 0) p40473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h92 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s40473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u92 Z3091 92) 124),Z6873,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4027 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),(R (R Z4834 u8 8) u72 72),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2359 109),Z6124,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z127 65),Z3353,Z7224,(R u65 Z127 65)⟩,⟨Z1120,Z4200,Z1120,Z1120⟩,⟨(R u44 Z1829 44),Z5006,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2524 49),Z6356,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z406,Z3619,Z7530,Z406⟩,⟨(R Z1225 u8 8),Z4475,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u103 Z2009 103),Z5525,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u62 Z2749 62),Z6546,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z559,Z3845,Z7740,Z559⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z4737 u8 8) u72 72),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R Z2188 u108 108),Z5922,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2870,Z6715,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3229,Z6949,(R u65 Z25 65)⟩,⟨(R Z931 u84 84),Z4066,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4858 u8 8) u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),Z6182,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3420,Z7312,(R (R Z193 u72 72) u84 84)⟩,⟨Z1144,Z4236,Z1144,Z1144⟩,⟨Z1856,Z5047,Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z6396,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z483,Z3677,Z7556,Z483⟩,⟨(R u93 Z1293 93),Z4551,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5618,Z2030,Z2030⟩,⟨(R Z2786 u126 126),Z6582,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z593,Z3876,Z7785,Z593⟩,⟨(R u93 Z1489 93),(R (R Z4757 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,Z5996,Z2241,Z2241⟩,⟨Z2886,Z6769,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3273,Z7083,(R u1 Z42 1)⟩,⟨(R u20 Z990 20),Z4102,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1756,(R (R Z4889 u8 8) u72 72),Z1756,Z1756⟩,⟨(R (R Z2483 u80 80) u108 108),Z6218,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z267,Z3498,Z7364,Z267⟩,⟨Z1170,Z4343,Z1170,Z1170⟩,⟨Z1924,Z5172,Z1924,Z1924⟩,⟨(R u113 Z2603 113),Z6434,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z504,Z3733,Z7606,Z504⟩,⟨(R u92 Z1348 92),Z4576,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2068,Z5716,Z2068,Z2068⟩,⟨(R u103 Z2829 103),Z6624,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z684 16),(R (R Z3979 u8 8) u72 72),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1505 29),(R (R Z4778 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2299 45),Z6034,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2975 124),Z6814,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,Z7178,(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z4151,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1801,Z4927,Z1801,Z1801⟩,⟨(R u113 Z2508 113),Z6264,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z298,Z3569,Z7500,Z298⟩,⟨Z1196,Z4384,Z1196,Z1196⟩,⟨Z1963,Z5439,Z1963,Z1963⟩,⟨(R u124 Z2665 124),Z6472,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z534,Z3799,Z7658,Z534⟩,⟨(R u92 Z1390 92),Z4671,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u44 Z2150 44),Z5773,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2851,Z6680,Z2851,Z2851⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4005 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z4814 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2324 109),Z6080,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3029 124),Z6846,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3147 93) 109),Z6877,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4032 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1628 u28 28),(R (R Z4840 u8 8) u72 72),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R Z2381 u126 126),Z6136,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z139,Z3373,Z7248,Z139⟩,⟨Z1127,Z4207,Z1127,Z1127⟩,⟨(R u44 Z1833 44),Z5014,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2528 49),Z6368,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3635,Z7535,(R u65 Z440 65)⟩,⟨Z1242,Z4496,Z1242,Z1242⟩,⟨(R u103 Z2015 103),Z5541,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2757,Z6554,Z2757,Z2757⟩⟩,⟨⟨Z563,Z3850,Z7754,Z563⟩,⟨(R u29 Z1469 29),(R (R Z4741 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2197 44),Z5962,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2874,Z6748,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3237 u61 61),Z6955,(R u65 Z29 65)⟩,⟨Z936,Z4075,Z936,Z936⟩,⟨Z1723,(R (R Z4863 u8 8) u72 72),Z1723,Z1723⟩,⟨(R u109 Z2424 109),Z6188,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3451,Z7318,(R u1 Z201 1)⟩,⟨Z1148,Z4314,Z1148,Z1148⟩,⟨(R Z1865 u108 108),Z5059,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2575,Z6402,Z2575,Z2575⟩⟩,⟨⟨Z489,Z3692,Z7564,Z489⟩,⟨Z1316,Z4555,Z1316,Z1316⟩,⟨Z2047,Z5637,Z2047,Z2047⟩,⟨(R Z2813 u39 39),Z6590,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3880,Z7803,(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z4762 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2247 44),Z6008,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2890,Z6778,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 Z3280 62),Z7089,(R u65 Z62 65)⟩,⟨(R u20 Z996 20),Z4107,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1762,(R (R Z4897 u8 8) u72 72),Z1762,Z1762⟩,⟨(R (R Z2487 u80 80) u108 108),Z6226,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z273 u8 8),Z3521,Z7383,(R Z273 u8 8)⟩,⟨Z1175,Z4348,Z1175,Z1175⟩,⟨Z1937,Z5253,Z1937,Z1937⟩,⟨(R u113 Z2613 113),Z6442,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z508,Z3739,Z7622,Z508⟩,⟨Z1360,Z4595,Z1360,Z1360⟩,⟨(R u45 Z2084 45),Z5734,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2833 103),Z6658,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z715,(R (R Z3983 u8 8) u72 72),Z715,Z715⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z4799 u8 8) u72 72),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6046,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 Z2988 124),Z6820,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3321,Z7187,(R u1 Z99 1)⟩,⟨Z1096,Z4165,Z1096,Z1096⟩,⟨Z1815,Z4957,Z1815,Z1815⟩,⟨(R u113 Z2512 113),Z6276,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3577,Z7506,(R (R Z322 u8 8) u39 39)⟩,⟨Z1200,Z4420,Z1200,Z1200⟩,⟨Z1969,Z5464,Z1969,Z1969⟩,⟨(R Z2677 u84 84),Z6480,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z543,Z3814,Z7664,Z543⟩,⟨(R u92 Z1394 92),Z4679,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2156,Z5798,Z2156,Z2156⟩,⟨Z2855,Z6688,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4010 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1567 29),(R (R Z4819 u8 8) u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,Z6088,Z2329,Z2329⟩,⟨(R u124 Z3033 124),Z6851,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 Z3176 62),Z6901,(R u1 Z16 1)⟩,⟨Z883,(R (R Z4046 u8 8) u72 72),Z883,Z883⟩,⟨(R u92 Z1645 92),(R (R Z4845 u8 8) u72 72),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u45 Z2394 45),Z6150,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3384,Z7282,(R Z163 u8 8)⟩,⟨Z1134,Z4218,Z1134,Z1134⟩,⟨Z1837,Z5025,Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z6380,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3642,Z7542,Z455⟩,⟨(R (R Z1252 u72 72) u84 84),Z4519,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2022 103),Z5552,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2772,Z6562,Z2772,Z2772⟩⟩,⟨⟨(R u44 Z569 44),Z3856,Z7761,(R u44 Z569 44)⟩,⟨(R u29 Z1474 29),(R (R Z4746 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2215,Z5976,Z2215,Z2215⟩,⟨Z2878,Z6755,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3260,Z6977,(R u65 Z34 65)⟩,⟨Z954,Z4083,Z954,Z954⟩,⟨Z1736,(R (R Z4870 u8 8) u72 72),Z1736,Z1736⟩,⟨(R u16 Z2445 16),Z6198,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3460,Z7330,(R u65 Z227 65)⟩,⟨Z1154,Z4320,Z1154,Z1154⟩,⟨(R Z1869 u108 108),Z5093,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2579 49),Z6414,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z496,Z3713,Z7575,Z496⟩,⟨(R Z1330 u28 28),Z4563,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2056 u8 8),Z5666,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2818,Z6606,Z2818,Z2818⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3884,Z7811,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z4769 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2255 44),Z6016,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u113 Z2927 113),Z6798,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3298,Z7106,(R u65 Z66 65)⟩,⟨(R u20 Z1005 20),Z4130,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1788 u39 39),Z4908,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2494 49),Z6244,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z290,Z3531,Z7489,Z290⟩,⟨Z1182,Z4356,Z1182,Z1182⟩,⟨Z1945,Z5272,Z1945,Z1945⟩,⟨(R u113 Z2617 113),Z6448,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z513,Z3767,Z7629,Z513⟩,⟨Z1380,Z4619,Z1380,Z1380⟩,⟨(R u109 Z2116 109),Z5749,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,Z6666,Z2843,Z2843⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z3992 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z4803 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2316 109),Z6056,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3017,Z6826,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3326,Z7206,(R u1 Z103 1)⟩,⟨Z1107,Z4175,Z1107,Z1107⟩,⟨Z1821,Z4972,Z1821,Z1821⟩,⟨(R u113 Z2516 113),Z6286,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z340,Z3593,Z7511,Z340⟩,⟨Z1205,Z4442,Z1205,Z1205⟩,⟨Z1973,Z5476,Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z6488,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z548,Z3821,Z7677,Z548⟩,⟨Z1406,Z4696,Z1406,Z1406⟩,⟨Z2179,Z5813,Z2179,Z2179⟩,⟨Z2859,Z6696,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4014 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1581 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2334 45),Z6098,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3051,Z6855,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 (R Z3183 u61 61) 62),Z6918,(R u65 Z21 65)⟩,⟨Z926,Z4051,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4852 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6158,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3401,Z7307,(R Z189 u72 72)⟩,⟨Z1138,Z4228,Z1138,Z1138⟩,⟨Z1848,Z5038,Z1848,Z1848⟩,⟨(R u113 Z2552 113),Z6390,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z472,Z3649,Z7552,Z472⟩,⟨(R u93 Z1281 93),Z4532,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2026 103),Z5571,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2782 u126 126),Z6568,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 Z576 16),Z3868,Z7771,(R u16 Z576 16)⟩,⟨(R u93 Z1485 93),(R (R Z4753 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2237 u108 108),Z5984,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2882,Z6761,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 Z3266 62),Z7030,(R u1 Z38 1)⟩,⟨(R Z984 u84 84),Z4095,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1751,(R (R Z4883 u8 8) u72 72),Z1751,Z1751⟩,⟨(R u16 Z2455 16),Z6210,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z247,Z3488,Z7342,Z247⟩,⟨Z1161,Z4328,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5148,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2589 49),Z6426,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z500,Z3726,Z7594,Z500⟩,⟨(R u92 Z1344 92),Z4568,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u103 Z2061 103),Z5694,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2822,Z6616,Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z3974 u8 8) u72 72),Z7842,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z4773 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6024,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z2942,Z6806,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3308 124),Z7158,(R u65 Z70 65)⟩,⟨Z1065,Z4136,Z1065,Z1065⟩,⟨(R u103 Z1797 103),Z4917,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2502 49),Z6256,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3553,Z7495,(R Z294 u72 72)⟩,⟨Z1190,Z4370,Z1190,Z1190⟩,⟨Z1950,Z5432,Z1950,Z1950⟩,⟨(R Z2649 u60 60),Z6460,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z524,Z3793,Z7646,Z524⟩,⟨(R Z1384 u28 28),Z4652,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2133,Z5760,Z2133,Z2133⟩,⟨Z2847,Z6673,Z2847,Z2847⟩⟩,⟨⟨Z741,(R (R Z3999 u8 8) u72 72),Z741,Z741⟩,⟨Z1553,(R (R Z4808 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u109 Z2320 109),Z6068,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3023 u60 60),Z6842,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,Z7212,(R u65 Z117 65)⟩,⟨Z1116,Z4194,Z1116,Z1116⟩,⟨Z1825,Z4996,Z1825,Z1825⟩,⟨(R u113 Z2520 113),Z6350,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3613,Z7526,(R u103 Z344 103)⟩,⟨(R u20 Z1212 20),Z4455,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2004 103),Z5490,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2734,Z6534,Z2734,Z2734⟩⟩,⟨⟨Z555,Z3829,Z7687,Z555⟩,⟨(R u92 Z1445 92),Z4720,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2184 u108 108),Z5849,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2866,Z6706,Z2866,Z2866⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4023 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1591 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),Z6114,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3083 124),Z6862,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 (R u92 Z3093 92) 124),Z6874,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4028 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,(R (R Z4837 u8 8) u72 72),Z1604,Z1604⟩,⟨(R u109 Z2360 109),Z6130,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3355,Z7232,(R u65 Z128 65)⟩,⟨Z1121,Z4202,Z1121,Z1121⟩,⟨Z1830,Z5007,Z1830,Z1830⟩,⟨(R u49 Z2525 49),Z6362,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3620,Z7531,(R u1 Z408 1)⟩,⟨Z1229,Z4490,Z1229,Z1229⟩,⟨(R u103 Z2010 103),Z5526,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2750,Z6548,Z2750,Z2750⟩⟩,⟨⟨Z560,Z3847,Z7742,Z560⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z4738 u8 8) u72 72),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨Z2871,Z6730,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3233 u61 61),Z6950,(R u65 Z26 65)⟩,⟨(R Z932 u84 84),Z4070,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4859 u8 8) u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2421 109),Z6184,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3422,Z7314,Z194⟩,⟨Z1145,Z4238,Z1145,Z1145⟩,⟨Z1857,Z5050,Z1857,Z1857⟩,⟨(R u113 Z2557 113),Z6397,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z485,Z3689,Z7558,Z485⟩,⟨Z1304,Z4552,Z1304,Z1304⟩,⟨Z2041,Z5621,Z2041,Z2041⟩,⟨Z2787,Z6584,Z2787,Z2787⟩⟩,⟨⟨(R u92 Z594 92),Z3877,Z7786,(R u92 Z594 92)⟩,⟨(R u93 Z1490 93),(R (R Z4758 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2243 44),Z5998,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2887,Z6770,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3274,Z7085,(R u1 Z43 1)⟩,⟨(R u20 Z992 20),Z4103,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1759,(R (R Z4890 u8 8) u72 72),Z1759,Z1759⟩,⟨(R (R Z2484 u80 80) u108 108),Z6220,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z268 u8 8),Z3503,Z7365,(R Z268 u8 8)⟩,⟨Z1171,Z4345,Z1171,Z1171⟩,⟨Z1925,Z5208,Z1925,Z1925⟩,⟨(R u113 Z2604 113),Z6436,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z505,Z3735,Z7611,Z505⟩,⟨(R u92 Z1349 92),Z4587,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2070,Z5718,Z2070,Z2070⟩,⟨(R u103 Z2830 103),Z6628,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z688,(R (R Z3980 u8 8) u72 72),Z688,Z688⟩,⟨(R u29 Z1506 29),(R (R Z4779 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2301 45),Z6036,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2976 124),Z6815,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3318,Z7180,(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z4155,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),Z4931,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2509 113),Z6270,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3572,Z7502,(R Z299 u72 72)⟩,⟨Z1197,Z4396,Z1197,Z1197⟩,⟨Z1966,Z5457,Z1966,Z1966⟩,⟨Z2666,Z6474,Z2666,Z2666⟩⟩,⟨⟨Z536,Z3810,Z7659,Z536⟩,⟨(R u92 Z1391 92),Z4672,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u44 Z2151 44),Z5774,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2852,Z6682,Z2852,Z2852⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4006 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z4815 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),Z6082,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3030 124),Z6847,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3150 93) 109),Z6882,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4034 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1637 92),(R (R Z4842 u8 8) u72 72),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u45 Z2383 45),Z6140,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z141,Z3375,Z7254,Z141⟩,⟨Z1128,Z4210,Z1128,Z1128⟩,⟨Z1834,Z5015,Z1834,Z1834⟩,⟨(R u49 Z2529 49),Z6369,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3637,Z7537,(R u65 Z441 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4510,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2016 103),Z5544,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2763,Z6556,Z2763,Z2763⟩⟩,⟨⟨Z564,Z3852,Z7757,Z564⟩,⟨(R u29 Z1470 29),(R (R Z4742 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2198 44),Z5964,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2875,Z6750,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3242,Z6959,(R u65 Z30 65)⟩,⟨(R u20 Z941 20),Z4078,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1733,(R (R Z4864 u8 8) u72 72),Z1733,Z1733⟩,⟨Z2435,Z6193,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z206 1),Z3454,Z7319,(R u1 Z206 1)⟩,⟨Z1149,Z4316,Z1149,Z1149⟩,⟨(R Z1866 u108 108),Z5063,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2576 49),Z6404,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z491,Z3696,Z7565,Z491⟩,⟨Z1327,Z4556,Z1327,Z1327⟩,⟨(R (R Z2052 u8 8) u39 39),Z5653,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2815,Z6592,Z2815,Z2815⟩⟩,⟨⟨Z618,Z3881,Z7807,Z618⟩,⟨(R u93 Z1494 93),(R (R Z4763 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2249 44),Z6010,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2891,Z6793,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3295 124),Z7091,(R u65 Z63 65)⟩,⟨(R u20 Z999 20),Z4118,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1763,(R (R Z4900 u8 8) u72 72),Z1763,Z1763⟩,⟨(R u49 Z2490 49),Z6232,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3527,Z7386,Z281⟩,⟨Z1179,Z4350,Z1179,Z1179⟩,⟨Z1940,Z5257,Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z6444,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z509,Z3756,Z7624,Z509⟩,⟨Z1374,Z4599,Z1374,Z1374⟩,⟨(R u45 Z2090 45),Z5737,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2835,Z6660,Z2835,Z2835⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z3984 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z4800 u8 8) u72 72),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2313 109),Z6050,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2997 u126 126),Z6821,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3323,Z7202,(R u1 Z100 1)⟩,⟨Z1098,Z4168,Z1098,Z1098⟩,⟨Z1818,Z4960,Z1818,Z1818⟩,⟨(R u113 Z2513 113),Z6278,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3578,Z7507,(R (R Z323 u8 8) u39 39)⟩,⟨Z1201,Z4422,Z1201,Z1201⟩,⟨Z1970,Z5466,Z1970,Z1970⟩,⟨Z2681,Z6482,Z2681,Z2681⟩⟩,⟨⟨Z544,Z3816,Z7665,Z544⟩,⟨(R u92 Z1395 92),Z4691,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2161,Z5801,Z2161,Z2161⟩,⟨Z2856,Z6690,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4011 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1568 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2331 45),Z6090,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3034 124),Z6852,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 (R Z3180 u61 61) 62),Z6903,(R u1 Z18 1)⟩,⟨(R u20 Z894 20),(R (R Z4047 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u92 Z1650 92),(R (R Z4848 u8 8) u72 72),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u45 Z2395 45),Z6152,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z176,Z3385,Z7285,Z176⟩,⟨Z1135,Z4219,Z1135,Z1135⟩,⟨(R u44 Z1838 44),Z5028,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2549 113),Z6382,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3644,Z7543,Z459⟩,⟨(R (R Z1253 u72 72) u84 84),Z4526,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2023 103),Z5555,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2773,Z6564,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z570 16),Z3857,Z7762,(R u16 Z570 16)⟩,⟨(R u29 Z1477 29),(R (R Z4747 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨Z2879,Z6756,Z2879,Z2879⟩⟩⟩,⟨⟨⟨Z35,Z3261,Z7022,Z35⟩,⟨Z962,Z4086,Z962,Z962⟩,⟨Z1737,(R (R Z4871 u8 8) u72 72),Z1737,Z1737⟩,⟨(R u44 Z2452 44),Z6200,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3465,Z7331,(R u65 Z232 65)⟩,⟨Z1155,Z4322,Z1155,Z1155⟩,⟨(R Z1870 u108 108),Z5096,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2586 49),Z6416,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z497,Z3718,Z7577,Z497⟩,⟨(R u92 Z1335 92),Z4564,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u103 Z2057 103),Z5671,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2819 103),Z6608,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3885,Z7834,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z4770 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 Z2257 44),Z6018,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u113 Z2933 113),Z6801,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3299,Z7113,(R u65 Z67 65)⟩,⟨(R u20 Z1008 20),Z4131,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1789,Z4909,Z1789,Z1789⟩,⟨(R u49 Z2495 49),Z6246,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z291,Z3536,Z7491,Z291⟩,⟨Z1184,Z4366,Z1184,Z1184⟩,⟨Z1946,Z5292,Z1946,Z1946⟩,⟨Z2626,Z6454,Z2626,Z2626⟩⟩,⟨⟨Z518,Z3769,Z7631,Z518⟩,⟨(R Z1381 u28 28),Z4620,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2121 109),Z5754,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,Z6668,Z2844,Z2844⟩⟩,⟨⟨Z722,(R (R Z3994 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1531 93),(R (R Z4804 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2317 109),Z6062,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,Z6828,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,Z7207,(R u1 Z104 1)⟩,⟨Z1108,Z4186,Z1108,Z1108⟩,⟨Z1822,Z4974,Z1822,Z1822⟩,⟨(R u113 Z2517 113),Z6288,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3594,Z7522,(R u103 Z341 103)⟩,⟨(R u20 Z1206 20),Z4446,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1974,Z5477,Z1974,Z1974⟩,⟨(R u113 Z2719 113),Z6489,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z550,Z3823,Z7680,Z550⟩,⟨Z1412,Z4706,Z1412,Z1412⟩,⟨Z2180,Z5838,Z2180,Z2180⟩,⟨Z2860,Z6700,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4015 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1582 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6100,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3079 124),Z6857,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,Z6920,(R u65 Z22 65)⟩,⟨Z927,Z4055,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4853 u8 8) u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2411 109),Z6170,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3412,Z7308,(R (R Z190 u72 72) u84 84)⟩,⟨Z1140,Z4229,Z1140,Z1140⟩,⟨Z1850,Z5041,Z1850,Z1850⟩,⟨(R u113 Z2553 113),Z6392,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z475,Z3651,Z7553,Z475⟩,⟨(R u93 Z1286 93),Z4534,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2027 103),Z5599,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2783,Z6572,Z2783,Z2783⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z3873,Z7775,(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1486 93),(R (R Z4754 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2238 u108 108),Z5990,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2883,Z6763,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 Z3267 62),Z7039,(R u1 Z39 1)⟩,⟨(R Z985 u84 84),Z4096,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1752,(R (R Z4884 u8 8) u72 72),Z1752,Z1752⟩,⟨Z2469,Z6212,Z2469,Z2469⟩⟩,⟨⟨Z255,Z3489,Z7356,Z255⟩,⟨Z1164,Z4332,Z1164,Z1164⟩,⟨(R u109 Z1906 109),Z5150,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),Z6428,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z501,Z3729,Z7596,Z501⟩,⟨(R u92 Z1345 92),Z4570,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u103 Z2062 103),Z5697,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2823 103),Z6618,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z671,(R (R Z3975 u8 8) u72 72),Z7844,Z671⟩,⟨(R u29 Z1502 29),(R (R Z4774 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6026,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z2946,Z6810,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3309 124),Z7165,(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4138,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1798 103),Z4922,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2505 49),Z6258,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3563,Z7496,(R Z295 u72 72)⟩,⟨Z1192,Z4374,Z1192,Z1192⟩,⟨Z1951,Z5434,Z1951,Z1951⟩,⟨(R u124 Z2659 124),Z6462,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z529,Z3794,Z7649,Z529⟩,⟨(R Z1385 u28 28),Z4654,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2136,Z5768,Z2136,Z2136⟩,⟨Z2848,Z6674,Z2848,Z2848⟩⟩,⟨⟨Z750,(R (R Z4002 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1554 29),(R (R Z4809 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2321 109),Z6070,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3025,Z6843,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,Z7213,(R u65 Z118 65)⟩,⟨Z1117,Z4195,Z1117,Z1117⟩,⟨(R u44 Z1826 44),Z5002,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2521 113),Z6352,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3614,Z7527,(R u103 Z345 103)⟩,⟨(R u20 Z1214 20),Z4466,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2006 103),Z5499,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u62 Z2736 62),Z6536,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z556,Z3830,Z7733,Z556⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z4733 u8 8) u72 72),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R Z2185 u108 108),Z5853,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2867,Z6708,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4024 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1592 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6118,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z6869,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R u92 Z3096 92) 124),Z6875,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4030 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R (R Z4838 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u109 Z2362 109),Z6132,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3359,Z7233,(R u65 Z129 65)⟩,⟨Z1122,Z4203,Z1122,Z1122⟩,⟨Z1831,Z5008,Z1831,Z1831⟩,⟨(R u49 Z2526 49),Z6364,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z429,Z3632,Z7533,Z429⟩,⟨Z1231,Z4492,Z1231,Z1231⟩,⟨(R u103 Z2012 103),Z5533,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u62 Z2751 62),Z6550,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z561,Z3848,Z7743,Z561⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z4739 u8 8) u72 72),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u44 Z2193 44),Z5956,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2872,Z6734,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3234 u61 61),Z6951,(R u65 Z27 65)⟩,⟨(R Z933 u84 84),Z4071,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4861 u8 8) u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6185,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3427,Z7315,(R u1 Z195 1)⟩,⟨Z1146,Z4250,Z1146,Z1146⟩,⟨Z1860,Z5053,Z1860,Z1860⟩,⟨(R u113 Z2558 113),Z6398,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z486,Z3690,Z7559,Z486⟩,⟨Z1307,Z4553,Z1307,Z1307⟩,⟨Z2042,Z5632,Z2042,Z2042⟩,⟨Z2796,Z6586,Z2796,Z2796⟩⟩,⟨⟨(R u92 Z599 92),Z3878,Z7789,(R u92 Z599 92)⟩,⟨(R u93 Z1491 93),(R (R Z4759 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2244 44),Z6000,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2888,Z6771,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u62 Z3278 62),Z7086,(R u1 Z44 1)⟩,⟨(R u20 Z993 20),Z4104,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1760,(R (R Z4893 u8 8) u72 72),Z1760,Z1760⟩,⟨(R Z2485 u80 80),Z6222,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z269 u8 8),Z3505,Z7369,(R Z269 u8 8)⟩,⟨Z1172,Z4346,Z1172,Z1172⟩,⟨Z1930,Z5223,Z1930,Z1930⟩,⟨(R u113 Z2605 113),Z6438,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z506,Z3737,Z7618,Z506⟩,⟨Z1353,Z4588,Z1353,Z1353⟩,⟨Z2073,Z5724,Z2073,Z2073⟩,⟨Z2831,Z6654,Z2831,Z2831⟩⟩,⟨⟨Z696,(R (R Z3981 u8 8) u72 72),Z696,Z696⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z4780 u8 8) u72 72),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2305 45),Z6038,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z2986 124),Z6817,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,Z7183,(R u1 Z91 1)⟩,⟨Z1091,Z4162,Z1091,Z1091⟩,⟨(R u103 Z1809 103),Z4932,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2510 113),Z6272,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3574,Z7503,Z300⟩,⟨Z1198,Z4402,Z1198,Z1198⟩,⟨Z1967,Z5460,Z1967,Z1967⟩,⟨(R u124 Z2668 124),Z6476,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z539,Z3811,Z7661,Z539⟩,⟨(R u92 Z1392 92),Z4676,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u44 Z2152 44),Z5785,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2853,Z6684,Z2853,Z2853⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4007 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z4816 u8 8) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),Z6084,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3031 124),Z6848,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 (R u93 Z3151 93) 109),Z6883,(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4035 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1639 92),(R (R Z4843 u8 8) u72 72),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u45 Z2385 45),Z6146,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u20 Z151 20),Z3380,Z7255,(R u20 Z151 20)⟩,⟨Z1132,Z4211,Z1132,Z1132⟩,⟨(R u44 Z1835 44),Z5022,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2530 49),Z6370,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3639,Z7540,(R u65 Z446 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4515,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2019 103),Z5547,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2764,Z6558,Z2764,Z2764⟩⟩,⟨⟨Z565,Z3854,Z7758,Z565⟩,⟨(R u29 Z1471 29),(R (R Z4744 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2199 44),Z5966,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2876,Z6751,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3258,Z6974,(R u65 Z31 65)⟩,⟨(R u20 Z944 20),Z4079,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1734,(R (R Z4867 u8 8) u72 72),Z1734,Z1734⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6194,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R u1 Z207 1),Z3456,Z7323,(R u1 Z207 1)⟩,⟨Z1151,Z4318,Z1151,Z1151⟩,⟨Z1867,Z5069,Z1867,Z1867⟩,⟨(R u49 Z2577 49),Z6410,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z492,Z3707,Z7570,Z492⟩,⟨(R Z1328 u28 28),Z4561,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5654,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2816 103),Z6596,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3882,Z7808,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),(R (R Z4764 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2251 44),Z6012,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z2892,Z6794,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3296 124),Z7093,(R u65 Z64 65)⟩,⟨(R u20 Z1001 20),Z4119,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1765,Z4906,Z1765,Z1765⟩,⟨(R u49 Z2491 49),Z6238,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z282,Z3528,Z7387,Z282⟩,⟨Z1180,Z4354,Z1180,Z1180⟩,⟨Z1941,Z5258,Z1941,Z1941⟩,⟨(R u113 Z2615 113),Z6445,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z511,Z3763,Z7625,Z511⟩,⟨Z1375,Z4606,Z1375,Z1375⟩,⟨(R u109 Z2110 109),Z5743,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z6662,Z2840,Z2840⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z3990 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z4801 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2314 109),Z6052,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z6823,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3324,Z7203,(R u1 Z101 1)⟩,⟨Z1102,Z4170,Z1102,Z1102⟩,⟨Z1819,Z4968,Z1819,Z1819⟩,⟨(R u113 Z2514 113),Z6282,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3589,Z7509,(R (R Z324 u8 8) u39 39)⟩,⟨(R u20 Z1202 20),Z4426,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1971,Z5474,Z1971,Z1971⟩,⟨(R u49 Z2682 49),Z6484,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z545,Z3817,Z7666,Z545⟩,⟨(R u92 Z1396 92),Z4692,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨Z2170,Z5802,Z2170,Z2170⟩,⟨Z2857,Z6692,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4012 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1569 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6092,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3035 124),Z6853,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 (R Z3181 u61 61) 62),Z6907,(R u65 Z19 65)⟩,⟨(R u20 Z897 20),(R (R Z4048 u8 8) u72 72),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R Z1656 u80 80),(R (R Z4849 u8 8) u72 72),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2398 45),Z6154,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z182,Z3386,Z7286,Z182⟩,⟨Z1136,Z4226,Z1136,Z1136⟩,⟨Z1845,Z5036,Z1845,Z1845⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z466,Z3645,Z7544,Z466⟩,⟨(R u29 Z1255 29),Z4527,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2024 103),Z5566,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2776,Z6565,Z2776,Z2776⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3861,Z7768,(R u44 (R u16 Z572 16) 44)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z4750 u8 8) u72 72),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2235,Z5980,Z2235,Z2235⟩,⟨Z2880,Z6758,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3263,Z7026,(R u1 Z36 1)⟩,⟨Z980,Z4087,Z980,Z980⟩,⟨Z1749,(R (R Z4872 u8 8) u72 72),Z1749,Z1749⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6202,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3469,Z7338,(R u65 Z233 65)⟩,⟨Z1158,Z4326,Z1158,Z1158⟩,⟨Z1871,Z5117,Z1871,Z1871⟩,⟨(R u49 Z2587 49),Z6418,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z498,Z3719,Z7588,Z498⟩,⟨(R u92 Z1336 92),Z4566,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u103 Z2058 103),Z5687,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2820,Z6610,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3886,Z7835,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z4771 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u44 Z2260 44),Z6020,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u113 Z2934 113),Z6803,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3300,Z7117,(R u65 Z68 65)⟩,⟨Z1042,Z4132,Z1042,Z1042⟩,⟨(R Z1791 u39 39),Z4911,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2496 49),Z6248,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z292,Z3540,Z7492,Z292⟩,⟨Z1186,Z4367,Z1186,Z1186⟩,⟨Z1947,Z5298,Z1947,Z1947⟩,⟨Z2628,Z6456,Z2628,Z2628⟩⟩,⟨⟨Z519,Z3771,Z7643,Z519⟩,⟨(R Z1382 u28 28),Z4649,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2122 109),Z5756,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2845,Z6670,Z2845,Z2845⟩⟩,⟨⟨Z724,(R (R Z3996 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1532 93),(R (R Z4806 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2318 109),Z6064,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3020 u60 60),Z6839,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3328,Z7209,(R u65 Z115 65)⟩,⟨Z1111,Z4187,Z1111,Z1111⟩,⟨(R u44 Z1823 44),Z4981,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2518 113),Z6290,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3595,Z7523,(R u103 Z342 103)⟩,⟨(R u20 Z1208 20),Z4447,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1975,Z5480,Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6490,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z551,Z3826,Z7684,Z551⟩,⟨(R u92 Z1442 92),Z4708,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2182,Z5839,Z2182,Z2182⟩,⟨Z2862,Z6702,Z2862,Z2862⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4016 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1583 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2336 45),Z6102,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3080 124),Z6858,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3216,Z6946,(R u65 Z23 65)⟩,⟨Z928,Z4062,Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4854 u8 8) u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2412 109),Z6172,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3413,Z7310,(R Z191 u84 84)⟩,⟨Z1142,Z4231,Z1142,Z1142⟩,⟨Z1851,Z5043,Z1851,Z1851⟩,⟨(R u113 Z2554 113),Z6393,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z478,Z3671,Z7554,Z478⟩,⟨(R u93 Z1287 93),Z4538,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2028 103),Z5608,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2784 u126 126),Z6578,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u44 Z580 44),Z3874,Z7782,(R u44 Z580 44)⟩,⟨(R u93 Z1487 93),(R (R Z4755 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2239 u108 108),Z5992,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2884,Z6766,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u62 Z3268 62),Z7054,(R u1 Z40 1)⟩,⟨(R Z986 u84 84),Z4099,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1753,(R (R Z4885 u8 8) u72 72),Z1753,Z1753⟩,⟨Z2475,Z6214,Z2475,Z2475⟩⟩,⟨⟨Z256,Z3491,Z7357,Z256⟩,⟨Z1167,Z4334,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5151,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2591 49),Z6430,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z502,Z3730,Z7599,Z502⟩,⟨(R u92 Z1346 92),Z4573,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u103 Z2064 103),Z5710,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2827 103),Z6620,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z3976 u8 8) u72 72),Z7846,(R u16 Z682 16)⟩,⟨(R u29 Z1503 29),(R (R Z4775 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6028,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u62 Z2965 62),Z6812,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨Z87,Z3310,Z7169,Z87⟩,⟨(R u93 Z1076 93),Z4146,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z4923,Z1799,Z1799⟩,⟨(R u113 Z2506 113),Z6260,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3564,Z7498,(R Z296 u72 72)⟩,⟨Z1193,Z4378,Z1193,Z1193⟩,⟨Z1957,Z5436,Z1957,Z1957⟩,⟨Z2660,Z6464,Z2660,Z2660⟩⟩,⟨⟨Z531,Z3795,Z7651,Z531⟩,⟨(R u92 Z1388 92),Z4656,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u44 Z2138 44),Z5769,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2849,Z6676,Z2849,Z2849⟩⟩,⟨⟨Z767,(R (R Z4003 u8 8) u72 72),Z767,Z767⟩,⟨(R u29 Z1555 29),(R (R Z4812 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),Z6072,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3026 124),Z6844,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3351,Z7214,(R u65 Z125 65)⟩,⟨Z1118,Z4196,Z1118,Z1118⟩,⟨(R u44 Z1827 44),Z5003,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2522,Z6353,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z346 103),Z3615,Z7528,(R u103 Z346 103)⟩,⟨Z1216,Z4467,Z1216,Z1216⟩,⟨(R u103 Z2007 103),Z5505,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u62 Z2742 62),Z6538,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z557,Z3842,Z7735,Z557⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z4734 u8 8) u72 72),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R Z2186 u108 108),Z5856,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2868,Z6712,Z2868,Z2868⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4025 u8 8) u72 72),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1593 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2356 109),Z6120,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6870,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 (R Z3099 u108 108) 124),Z6876,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4031 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1626 16),(R (R Z4839 u8 8) u72 72),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2364 109),Z6134,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3372,Z7237,(R u65 Z130 65)⟩,⟨Z1124,Z4206,Z1124,Z1124⟩,⟨(R u44 Z1832 44),Z5011,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2527 49),Z6366,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3633,Z7534,(R u65 Z434 65)⟩,⟨Z1236,Z4494,Z1236,Z1236⟩,⟨(R u103 Z2013 103),Z5538,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2754 62),Z6552,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z562,Z3849,Z7747,Z562⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (R Z4740 u8 8) u72 72),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u44 Z2196 44),Z5958,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2873,Z6735,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3235 u61 61),Z6953,(R u65 Z28 65)⟩,⟨Z934,Z4074,Z934,Z934⟩,⟨Z1712,(R (R Z4862 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6186,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3430,Z7317,(R u1 Z200 1)⟩,⟨Z1147,Z4251,Z1147,Z1147⟩,⟨Z1863,Z5058,Z1863,Z1863⟩,⟨Z2574,Z6400,Z2574,Z2574⟩⟩,⟨⟨Z488,Z3691,Z7560,Z488⟩,⟨Z1315,Z4554,Z1315,Z1315⟩,⟨Z2044,Z5634,Z2044,Z2044⟩,⟨(R Z2810 u39 39),Z6588,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u92 Z605 92),Z3879,Z7796,(R u92 Z605 92)⟩,⟨(R u93 Z1492 93),(R (R Z4761 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2246 44),Z6006,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2889,Z6773,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u62 Z3279 62),Z7087,(R u1 Z45 1)⟩,⟨(R u20 Z995 20),Z4106,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1761,(R (R Z4894 u8 8) u72 72),Z1761,Z1761⟩,⟨(R (R Z2486 u80 80) u108 108),Z6224,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z270 u8 8),Z3506,Z7376,(R Z270 u8 8)⟩,⟨Z1173,Z4347,Z1173,Z1173⟩,⟨Z1936,Z5234,Z1936,Z1936⟩,⟨(R u113 Z2612 113),Z6440,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z507,Z3738,Z7621,Z507⟩,⟨Z1358,Z4593,Z1358,Z1358⟩,⟨(R Z2082 u72 72),Z5732,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2832 103),Z6656,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z714,(R (R Z3982 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1508 29),(R (R Z4783 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2306 45),Z6045,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z2987 124),Z6819,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3320,Z7185,(R u1 Z92 1)⟩,⟨Z1095,Z4164,Z1095,Z1095⟩,⟨(R u103 Z1810 103),Z4933,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2511 113),Z6274,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3575,Z7504,(R Z321 u8 8)⟩,⟨Z1199,Z4418,Z1199,Z1199⟩,⟨Z1968,Z5463,Z1968,Z1968⟩,⟨(R u124 Z2671 124),Z6478,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z542,Z3813,Z7662,Z542⟩,⟨(R u92 Z1393 92),Z4678,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2154,Z5797,Z2154,Z2154⟩,⟨Z2854,Z6686,Z2854,Z2854⟩⟩,⟨⟨Z776,(R (R Z4008 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1566 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2328 109),Z6086,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3032 124),Z6850,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u62 Z3169 62),Z6887,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4036 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1643 92),(R (R Z4844 u8 8) u72 72),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u45 Z2386 45),Z6148,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3382,Z7278,(R u20 Z161 20)⟩,⟨Z1133,Z4215,Z1133,Z1133⟩,⟨(R u44 Z1836 44),Z5024,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2531 49),Z6378,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3641,Z7541,(R u65 Z447 65)⟩,⟨(R Z1251 u72 72),Z4518,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2021 103),Z5550,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2770,Z6560,Z2770,Z2770⟩⟩,⟨⟨Z567,Z3855,Z7759,Z567⟩,⟨(R u29 Z1473 29),(R (R Z4745 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨Z2877,Z6752,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3259,Z6976,(R u65 Z32 65)⟩,⟨Z953,Z4082,Z953,Z953⟩,⟨Z1735,(R (R Z4869 u8 8) u72 72),Z1735,Z1735⟩,⟨(R u16 Z2444 16),Z6196,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3458,Z7326,(R u65 Z221 65)⟩,⟨Z1152,Z4319,Z1152,Z1152⟩,⟨(R Z1868 u108 108),Z5072,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2578 49),Z6412,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z495,Z3710,Z7572,Z495⟩,⟨(R Z1329 u28 28),Z4562,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5656,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2817,Z6600,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3883,Z7810,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),(R (R Z4767 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2253 44),Z6014,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u49 Z2895 49),Z6797,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3297 124),Z7094,(R u65 Z65 65)⟩,⟨(R u20 Z1002 20),Z4124,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1787 u39 39),Z4907,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2492 49),Z6242,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z283,Z3530,Z7390,Z283⟩,⟨Z1181,Z4355,Z1181,Z1181⟩,⟨Z1943,Z5271,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6446,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z3765,Z7626,Z512⟩,⟨Z1377,Z4608,Z1377,Z1377⟩,⟨(R u109 Z2115 109),Z5746,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z6664,Z2841,Z2841⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z3991 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z4802 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),Z6054,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,Z6824,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3325,Z7205,(R u1 Z102 1)⟩,⟨Z1105,Z4174,Z1105,Z1105⟩,⟨(R u44 Z1820 44),Z4970,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2515 113),Z6284,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3591,Z7510,(R (R Z325 u8 8) u39 39)⟩,⟨Z1203,Z4427,Z1203,Z1203⟩,⟨Z1972,Z5475,Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z6486,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z547,Z3818,Z7675,Z547⟩,⟨Z1402,Z4694,Z1402,Z1402⟩,⟨Z2171,Z5807,Z2171,Z2171⟩,⟨Z2858,Z6694,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4013 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1580 93),(R (R Z4822 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2333 45),Z6094,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3044,Z6854,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u62 (R Z3182 u61 61) 62),Z6912,(R u65 Z20 65)⟩,⟨Z908,Z4050,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4850 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),Z6156,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3390,Z7289,(R (R Z188 u72 72) u84 84)⟩,⟨Z1137,Z4227,Z1137,Z1137⟩,⟨Z1847,Z5037,Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z6386,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z471,Z3647,Z7545,Z471⟩,⟨Z1278,Z4531,Z1278,Z1278⟩,⟨(R u103 Z2025 103),Z5568,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2781 u126 126),Z6566,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u44 Z574 44),Z3866,Z7770,(R u44 Z574 44)⟩,⟨(R u93 Z1484 93),(R (R Z4751 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2236 u108 108),Z5982,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2881,Z6759,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3264,Z7029,(R u1 Z37 1)⟩,⟨(R Z983 u84 84),Z4094,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1750,(R (R Z4875 u8 8) u72 72),Z1750,Z1750⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6204,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨Z244,Z3472,Z7340,Z244⟩,⟨Z1160,Z4327,Z1160,Z1160⟩,⟨(R u45 Z1879 45),Z5138,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2588 49),Z6420,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z499,Z3725,Z7591,Z499⟩,⟨(R u92 Z1337 92),Z4567,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u103 Z2059 103),Z5688,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2821 103),Z6612,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z3973 u8 8) u72 72),Z7841,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R (R Z4772 u8 8) u72 72),Z1500,Z1500⟩,⟨(R (R u44 Z2263 44) u60 60),Z6022,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u113 Z2939 113),Z6805,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3307 124),Z7132,(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z4134,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),Z4912,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2498 49),Z6254,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z293,Z3547,Z7493,Z293⟩,⟨Z1187,Z4368,Z1187,Z1187⟩,⟨Z1949,Z5309,Z1949,Z1949⟩,⟨(R u20 Z2647 20),Z6458,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z522,Z3773,Z7644,Z522⟩,⟨(R Z1383 u28 28),Z4651,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2128 109),Z5757,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,Z6672,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z3998 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1534 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2319 109),Z6066,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3021 u60 60),Z6840,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3335,Z7210,(R u65 Z116 65)⟩,⟨Z1114,Z4188,Z1114,Z1114⟩,⟨Z1824,Z4982,Z1824,Z1824⟩,⟨(R u113 Z2519 113),Z6292,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z343,Z3596,Z7525,Z343⟩,⟨Z1210,Z4450,Z1210,Z1210⟩,⟨Z1976,Z5488,Z1976,Z1976⟩,⟨Z2731,Z6492,Z2731,Z2731⟩⟩,⟨⟨Z554,Z3827,Z7686,Z554⟩,⟨(R u124 (R u92 Z1443 92) 124),Z4718,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R Z2183 u108 108),Z5842,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2864,Z6705,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4022 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1590 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6106,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6859,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3228,Z6947,(R u65 Z24 65)⟩,⟨(R Z930 u84 84),Z4063,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4855 u8 8) u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6178,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3417,Z7311,(R (R Z192 u72 72) u84 84)⟩,⟨Z1143,Z4234,Z1143,Z1143⟩,⟨Z1854,Z5046,Z1854,Z1854⟩,⟨(R u113 Z2555 113),Z6394,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z481,Z3675,Z7555,Z481⟩,⟨(R u93 Z1292 93),Z4550,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z5610,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2785 u126 126),Z6580,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z3875,Z7783,(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1488 93),(R (R Z4756 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2240 u108 108),Z5994,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2885,Z6767,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3272,Z7082,(R u1 Z41 1)⟩,⟨Z988,Z4100,Z988,Z988⟩,⟨Z1755,(R (R Z4888 u8 8) u72 72),Z1755,Z1755⟩,⟨(R Z2482 u108 108),Z6216,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z265,Z3496,Z7361,Z265⟩,⟨Z1169,Z4336,Z1169,Z1169⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5152,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2602 113),Z6432,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z503,Z3732,Z7600,Z503⟩,⟨(R u92 Z1347 92),Z4575,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2067,Z5713,Z2067,Z2067⟩,⟨Z2828,Z6622,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z3978 u8 8) u72 72),Z7848,(R u16 Z683 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z4777 u8 8) u72 72),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6032,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R Z2970 u60 60),Z6813,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z88,(R Z3314 u126 126),Z7174,Z88⟩,⟨(R u93 Z1077 93),Z4150,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z4924,Z1800,Z1800⟩,⟨(R u113 Z2507 113),Z6262,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3566,Z7499,(R Z297 u72 72)⟩,⟨Z1195,Z4380,Z1195,Z1195⟩,⟨Z1962,Z5437,Z1962,Z1962⟩,⟨(R u124 Z2662 124),Z6470,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z533,Z3797,Z7654,Z533⟩,⟨(R u92 Z1389 92),Z4659,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2145,Z5770,Z2145,Z2145⟩,⟨Z2850,Z6678,Z2850,Z2850⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4004 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z4813 u8 8) u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2323 109),Z6078,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3028 124),Z6845,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3352,Z7215,(R u65 Z126 65)⟩,⟨Z1119,Z4198,Z1119,Z1119⟩,⟨Z1828,Z5005,Z1828,Z1828⟩,⟨(R u49 Z2523 49),Z6354,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3617,Z7529,(R Z347 u72 72)⟩,⟨(R u20 Z1219 20),Z4470,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2008 103),Z5521,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u62 Z2748 62),Z6540,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z558,Z3843,Z7736,Z558⟩,⟨(R u92 Z1451 92),(R (R Z4736 u8 8) u72 72),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2187,Z5865,Z2187,Z2187⟩,⟨Z2869,Z6714,Z2869,Z2869⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4026 u8 8) u72 72),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1594 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2357 109),Z6122,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3089 124),Z6872,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40473 ok40473)
