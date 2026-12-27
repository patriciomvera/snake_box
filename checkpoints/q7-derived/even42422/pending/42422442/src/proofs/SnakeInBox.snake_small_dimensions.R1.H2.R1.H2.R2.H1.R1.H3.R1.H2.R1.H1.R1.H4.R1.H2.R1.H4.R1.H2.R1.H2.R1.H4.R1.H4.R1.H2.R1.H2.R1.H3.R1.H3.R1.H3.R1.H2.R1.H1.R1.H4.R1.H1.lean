import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s37588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 8707529810309797806088) (lf 57349)) (node (lf 88255274378863047984037892) (lf 810742501865848876) (lf 1107975676205776932) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 7896017197248293535772) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 7379517383576880857140) (lf 1876163) (lf 1876163))) (node (node (lf 22541129293831) (lf 3547567) (lf 6051207673089068548108) (lf 22541129293831)) (node (lf 8707709976289488486540) (lf 138546787147840) (lf 1062958370958917670) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 783713201815928862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355080077512) (lf 9298276005921082507318) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81605370723237347941498886) (lf 3342711) (lf 828740400520151054) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 954849988058529808) (lf 9002902928456405270596) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1135002771930857512) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582258228) (lf 1117015860944044110) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429642887) (lf 85766403784732) (lf 7305793440084505690132) (lf 14429642887)) (node (lf 1466539) (lf 1008916274136809488) (lf 1466539) (lf 1466539)) (node (lf 1007699) (lf 94563235004460) (lf 1007699) (lf 1007699)) (node (lf 136905708437688) (lf 96768030367780) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1597575) (lf 3522845) (lf 9076536749378697986056) (lf 1597575)) (node (lf 56628540203047) (lf 95662746656814) (lf 9076626836764408348708) (lf 56628540203047)) (node (lf 57729259987013) (lf 1008892084880932892) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 9298059832039456702516) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3539277) (lf 936825693676027916) (lf 1006739467)) (node (lf 131403519221903) (lf 954875282128011340) (lf 1044936280431722552) (lf 131403519221903)) (node (lf 130305886822541) (lf 7822239229252087496734) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 123151745400896) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1225023080250834952) (lf 85766403489808) (lf 7231952417295469838350) (lf 1225023080250834952)) (node (lf 93696104730989123407855654) (lf 783720896249823248) (lf 9003056057440805912656) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 112155286831144) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664330421) (lf 828747552714588168) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253979) (lf 1134992876326379548) (lf 8560027923010472411158) (lf 253979)) (node (lf 12685058205) (lf 1008923970718318608) (lf 12685058205) (lf 12685058205)) (node (lf 8389402717) (lf 8265060173910305767468) (lf 8389402717) (lf 8389402717)) (node (lf 139104060407996) (lf 129752774836262) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 1071953477465128968) (lf 4630683653)) (node (lf 1400875) (lf 100066497511478) (lf 8781587017975575740452) (lf 1400875)) (node (lf 57729796874249) (lf 963856087936253980) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 9298276004821570879540) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3359067) (lf 8707745985290935238668) (lf 24740957921293)) (node (lf 3691405331) (lf 138551552344142) (lf 1044949474571255888) (lf 3691405331)) (node (lf 100949364644900102929432590) (lf 7896107270340352737310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 61030076637231) (lf 9150503904843137646664) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 46732801187861) (lf 13086752784) (lf 7231799298206673846292) (lf 46732801187861)) (node (lf 35737953558581) (lf 1135002771930857488) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 123151745400872) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 1044920335097200652) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506572181645) (lf 918841536971112478) (lf 936845489583292438) (lf 121506572181645)) (node (lf 12819226783) (lf 774704900767809564) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 7379517380278345973806) (lf 14832738461) (lf 14832738461)) (node (lf 991297) (lf 936849887965347896) (lf 991297) (lf 991297)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 8707754990291166740488) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 112163272884288) (lf 882806686598234150) (lf 11068532865973856059404)) (node (lf 1044949476249731208) (lf 86866653413406) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257863) (lf 918834384776822838) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3195245) (lf 792716007318929422) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 783712100156669968) (lf 9002893914660080746552) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 8265105202209998159902) (lf 6510223433) (lf 6510223433)) (node (lf 7852679251) (lf 1008918473160114252) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 123158389325840) (lf 891794094777745428) (lf 1237015)) (node (lf 136351858475188) (lf 963870381587218448) (lf 136351858475188) (lf 136351858475188)) (node (lf 8120885321) (lf 810742495222071340) (lf 8120885321) (lf 8120885321)) (node (lf 66528440295481) (lf 85222083575828) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1843359) (lf 98966985670696) (lf 9002902903167637831702) (lf 1843359)) (node (lf 97926681079912863791333380) (lf 8264916049926136627228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794705) (lf 7822320302841473335342) (lf 794705) (lf 794705)) (node (lf 3514795) (lf 1099005862830047336) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 7231799291609604079624) (lf 155655)) (node (lf 125906229502117) (lf 900814494413422636) (lf 936845490522816548) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 7379517370382741323804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 900818886352961588) (lf 1892547) (lf 1892547))) (node (node (lf 40134925950981) (lf 3260741) (lf 7674521151578461880332) (lf 40134925950981)) (node (lf 25841409253391) (lf 109962102161480) (lf 1044949469739221030) (lf 25841409253391)) (node (lf 114912724082829) (lf 9150368773764572102686) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 963880277192015936) (lf 15906726091) (lf 15906726091))) (node (node (lf 86871016292486) (lf 3375485) (lf 1044913185855160334) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 1134993975837704208) (lf 8707908145663846449220) (lf 9002857885867424645268)) (node (lf 5704933397) (lf 1008905279020367912) (lf 5704933397) (lf 5704933397)) (node (lf 136905641320661) (lf 9150593983432754987092) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659209) (lf 918823944650850332) (lf 9002893894868871446548) (lf 10134659209)) (node (lf 1548349) (lf 954875276826345488) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 1116987273641459756) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 882795697320525860) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3473695) (lf 891787497707978760) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 918833290969448500) (lf 8707745998485074772004) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 900805692616146972) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 9298077846437966217268) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3457359) (lf 936845488912203788) (lf 13624254603)) (node (lf 1071953480082866318) (lf 1135019264605519907) (lf 1107986675215024184) (lf 1071953480082866318)) (node (lf 8707854109071898132620) (lf 9297978755151535980574) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 1008922871206674496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 82814444134824463330082835) (lf 10939072528) (lf 7305793436785970806798) (lf 82814444134824463330082835)) (node (lf 101717107957911) (lf 900814488306286608) (lf 9076861061328427384936) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 123151745286184) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 1044920334828765192) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269907) (lf 774708756708950046) (lf 9076536757075279380502) (lf 1269907)) (node (lf 16980091037) (lf 1135030259721961488) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 1116987273641574444) (lf 6241820701) (lf 6241820701)) (node (lf 16577716415) (lf 101166882185272) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 7674674271766769500168) (lf 11074084997)) (node (lf 11745468587) (lf 963870386754863158) (lf 9003056033251550101540) (lf 11745468587)) (node (lf 110514274869385) (lf 9150539909450900865052) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 954863182198341686) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 8707800028486463782924) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 1008922877850550356) (lf 1107999869354557520) (lf 12282388627)) (node (lf 44535523155985) (lf 7896125284738862252062) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976937) (lf 1117002666804363336) (lf 7449976937) (lf 7449976937))) (node (node (lf 12147925139) (lf 109964249595920) (lf 792723704303091732) (lf 12147925139)) (node (lf 66524816023607) (lf 918833285130780688) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116066455) (lf 1117009263874179112) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 738668406630473742) (lf 16577880279) (lf 16577880279))) (node (node (lf 52228882882575) (lf 954849988058832926) (lf 7305739397988488773654) (lf 52228882882575)) (node (lf 1441187619047702584) (lf 900805692213231644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 8264961095818015064110) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 1107986673805738040) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3211577) (lf 8707908112678497615880) (lf 4764852231)) (node (lf 130304007577771) (lf 116553870237760) (lf 1062950674377408550) (lf 130304007577771)) (node (lf 15772262603) (lf 1116979577059868702) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 9298077847537477845046) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3457393) (lf 9076473702282449567758) (lf 1171471)) (node (lf 101716973740181) (lf 900805692213133328) (lf 9002902921859335503928) (lf 101716973740181)) (node (lf 123159329734856) (lf 9298167906335885885470) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662515) (lf 9298113888429124780108) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 138546787147792) (lf 1071938082556919828) (lf 47832447049751)) (node (lf 516139) (lf 109955995140112) (lf 516139) (lf 516139)) (node (lf 8120967241) (lf 8264952087519248678956) (lf 8120967241) (lf 8120967241)) (node (lf 8121131113) (lf 1044920335634071572) (lf 8121131113) (lf 8121131113))) (node (node (lf 303139) (lf 112161125400616) (lf 8707908120375079010326) (lf 303139)) (node (lf 125907840344261) (lf 6715398554930970476572) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 9150503890549486485550) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 1108015261108060268) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 792723703497785352) (lf 1106053)) (node (lf 1026915284114751620) (lf 954857689941966892) (lf 1098975077108449316) (lf 1026915284114751620)) (node (lf 127008023044231) (lf 8264961085922410414108) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925283) (lf 963869282075672628) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 6789140486433576091660) (lf 79791760605864921497911300)) (node (lf 11142328850567594852390) (lf 963880277192015907) (lf 1107999865461932070) (lf 11142328850567594852390)) (node (lf 121510062301381) (lf 7822230222052832739358) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071986469458493610) (lf 112155421147200) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 783713206178758790) (lf 3473789) (lf 828759097989333006) (lf 783713206178758790)) (node (lf 34638441930775) (lf 100059182333968) (lf 8707800060372300988486) (lf 34638441930775)) (node (lf 7852433429) (lf 900819985864507432) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028069) (lf 9298276023513268551766) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416376969) (lf 107212853329948) (lf 9003056024455457079316) (lf 12416376969)) (node (lf 8389140541) (lf 1135019264605519888) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 7822320301741961707564) (lf 1826971) (lf 1826971)) (node (lf 8389566573) (lf 1062939682415673380) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 872488965) (lf 3195173) (lf 1098953083654029320) (lf 872488965)) (node (lf 31338833174537) (lf 963869287243235380) (lf 7674737337554715590692) (lf 31338833174537)) (node (lf 5436416069) (lf 9150485866255372320796) (lf 5436416069) (lf 5436416069)) (node (lf 15906709733) (lf 1116991671688085556) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3424599) (lf 1098975075497836556) (lf 1155085)) (node (lf 11879694508) (lf 116559171977294) (lf 1062957276011003972) (lf 11879694508)) (node (lf 44535523106831) (lf 954849988058808350) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135037413930598572) (lf 1117010363385823296) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013723795) (lf 95668450738192) (lf 9002902898769591320590) (lf 12013723795)) (node (lf 135801968418967) (lf 1116987273641295888) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839151127) (lf 954873077803057192) (lf 5839151127) (lf 5839151127)) (node (lf 65427854778423) (lf 698136016963354636) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 51129237020685) (lf 819744752982736926) (lf 891795194289373206) (lf 51129237020685)) (node (lf 4362592303) (lf 6641539521041959993372) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 9150593961442522431532) (lf 15101305045) (lf 15101305045)) (node (lf 15973728446) (lf 114361021718608) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 7305793433487435923464) (lf 13221601413)) (node (lf 15772016811) (lf 1116992771199623222) (lf 107763951239206) (lf 15772016811)) (node (lf 128107132035269) (lf 9298167905236374257692) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 1135007169977516086) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093899) (lf 3195235) (lf 666610812726706190) (lf 112710479093899)) (node (lf 31339638579237) (lf 1008923977362178134) (lf 1108013063494090856) (lf 31339638579237)) (node (lf 6510223439) (lf 963857187447881758) (lf 6510223439) (lf 6510223439)) (node (lf 909393) (lf 9150539933640156676168) (lf 909393) (lf 909393))) (node (node (lf 14295474325) (lf 10939383824) (lf 7674584206371291693076) (lf 14295474325)) (node (lf 66524279119913) (lf 1008905279020367888) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108003719927611542) (lf 1117015860944044072) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577650871) (lf 96767426281486) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551960982613777399822) (lf 1116982328389730334) (lf 7305793441184017317910) (lf 10551960982613777399822)) (node (lf 680003) (lf 1116978477548240924) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 918829986595995694) (lf 15101321431) (lf 15101321431)) (node (lf 3285391) (lf 1062957274601717828) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 9076861008551869251592) (lf 9597689991)) (node (lf 130304007577765) (lf 117660831105088) (lf 891820483057057830) (lf 130304007577765)) (node (lf 42336231399437) (lf 7379472335485979164702) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 1116992771199713334) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 25839664226311) (lf 3195253) (lf 7231862345302922264590) (lf 25839664226311)) (node (lf 134702322573461) (lf 1116978477548142608) (lf 8707908139066776682552) (lf 134702322573461)) (node (lf 15034097864) (lf 918828887084204072) (lf 15034097864) (lf 15034097864)) (node (lf 1108019665060905138) (lf 9298167931624653324364) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10256777044239291965446) (lf 878288799225069596) (lf 936845489449074708) (lf 10256777044239291965446)) (node (lf 94905178124558540946620442) (lf 117653516058640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1549304248285167688) (lf 7527091331768779194412) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 991289) (lf 96767426347030) (lf 991289) (lf 991289))) (node (node (lf 1466531) (lf 116559171977256) (lf 828752495148056612) (lf 1466531)) (node (lf 125908377247941) (lf 7895990175650529263644) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 1008901980485697582) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 8559919828922833928200) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 7674584199774221926408) (lf 1597573)) (node (lf 25841275035655) (lf 1135001675037114412) (lf 7674674287159932289060) (lf 25841275035655)) (node (lf 8486466154191170060422) (lf 918820090991345692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 7527172400960118521908) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004103) (lf 3342663) (lf 8707601870102859120652) (lf 13490004103)) (node (lf 97318524510351) (lf 1135017070347386952) (lf 1108015258624950310) (lf 97318524510351)) (node (lf 121510062301325) (lf 9297969747952281223198) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389500973) (lf 1117004865827602496) (lf 8389500973) (lf 8389500973))) (node (node (lf 44531361882121) (lf 3211649) (lf 1044931880103510030) (lf 44531361882121)) (node (lf 65424767508503) (lf 5234819088) (lf 9003074066341757288518) (lf 65424767508503)) (node (lf 134704470319253) (lf 963870381587218472) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205941) (lf 698140414741495816) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1515657) (lf 1116982328255512604) (lf 6789140491931134230550) (lf 1515657)) (node (lf 4094009373) (lf 138546787237904) (lf 4094009373) (lf 4094009373)) (node (lf 999920077649821850) (lf 9298059827641410191404) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 139104127525053) (lf 107762541953062) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 891809492369981448) (lf 1409392645)) (node (lf 57728185999397) (lf 1135006073083625524) (lf 9002902910864219226148) (lf 57728185999397)) (node (lf 4899512329) (lf 7896125283639350624284) (lf 4899512329) (lf 4899512329)) (node (lf 16443613413) (lf 8265105214304626065460) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 3227993) (lf 7674674273965792755724) (lf 42333143932939)) (node (lf 1450156) (lf 136350381572174) (lf 1044943977013116998) (lf 1450156)) (node (lf 100949364644900102929465414) (lf 1134993975837982750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413527748780) (lf 1135043453861691456) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1220629) (lf 100066497314832) (lf 9076861011850404134926) (lf 1220629)) (node (lf 1107986675685277846) (lf 918829986595848208) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7986667543) (lf 1008918473160097832) (lf 7986667543) (lf 7986667543)) (node (lf 13798705064517816729654) (lf 96767426265100) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 85837127663780156267462668) (lf 900809546275553310) (lf 1071939182068547606) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 7822131141761518780444) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 7379508373079091216430) (lf 14832804045) (lf 14832804045)) (node (lf 1024097) (lf 134152231018612) (lf 1024097) (lf 1024097)))) (node (node (node (lf 7231862348606289805445) (lf 3375413) (lf 9002893888271801679880) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 109955995164736) (lf 129754184122406) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 819741997224230942) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 6912794663) (lf 7896107283534492270646) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 3211625) (lf 7674512145478718750734) (lf 112711552835717)) (node (lf 64325255864357) (lf 1135030264486920288) (lf 7674728341350577111096) (lf 64325255864357)) (node (lf 44535388905489) (lf 7896161313535881281566) (lf 44535388905489) (lf 44535388905489)) (node (lf 860241) (lf 9150593976835685220424) (lf 860241) (lf 860241))) (node (node (lf 99516339626117) (lf 117658683621392) (lf 9076536755975767752724) (lf 99516339626117)) (node (lf 12416639157) (lf 900819985864507408) (lf 12416639157) (lf 12416639157)) (node (lf 5839167561) (lf 783720897457799212) (lf 5839167561) (lf 5839167561)) (node (lf 8121147509) (lf 891797947900542990) (lf 8121147509) (lf 8121147509))) (node (node (lf 14966579343) (lf 1134993975838007326) (lf 9076680872263355498518) (lf 14966579343)) (node (lf 1728707) (lf 6715389547731715719196) (lf 1728707) (lf 1728707)) (node (lf 1826975) (lf 1008901980485582894) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 1071965573368102982) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 792714907673067532) (lf 13355835527)) (node (lf 130303739076749) (lf 136347495456832) (lf 1071964470836232230) (lf 130303739076749)) (node (lf 59928551661581) (lf 8264916051025648255006) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355080093924) (lf 9298113876334496874550) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 25840603750411) (lf 3211639) (lf 8781388847497343172622) (lf 25840603750411)) (node (lf 134702591025301) (lf 86865713807376) (lf 9076897063737167347768) (lf 134702591025301)) (node (lf 14430150867) (lf 95661806960680) (lf 14430150867) (lf 14430150867)) (node (lf 68727329300533) (lf 1135023662652096590) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671546503) (lf 810737553593761820) (lf 7305739396888977145876) (lf 10671546503)) (node (lf 1548443) (lf 918844280247222288) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 9150404810258172526636) (lf 761931) (lf 761931)) (node (lf 136905775456441) (lf 1062934734277804054) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29140078338053) (lf 123158389325864) (lf 1044925280483065892) (lf 29140078338053)) (node (lf 8412634141899923931268) (lf 810733699129049116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 9150548926545760272430) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244303) (lf 8559928836122088685576) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3490065) (lf 6051207670890045292552) (lf 155653)) (node (lf 88255274414891845003001860) (lf 819749701120606252) (lf 828759099465728036) (lf 88255274414891845003001860)) (node (lf 47834057990151) (lf 8264952078723155656732) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876131) (lf 7822239241346715402292) (lf 1876131) (lf 1876131))) (node (node (lf 40133315338247) (lf 3178821) (lf 792716007184711692) (lf 40133315338247)) (node (lf 8707709974640019669132) (lf 138551552344128) (lf 1071965570347876390) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 7822203200455068467230) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 918844280247222336) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911371) (lf 3449251) (lf 882783596853903374) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 963857187447488528) (lf 9076689904751377694788) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 98960341893160) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434528969722038816768052) (lf 1135030259721961550) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429905047) (lf 107212853215260) (lf 7674728321559367811092) (lf 14429905047)) (node (lf 1466523) (lf 1117002666804314128) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 954857684640202796) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521933496) (lf 828752495148040219) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1204363) (lf 3359007) (lf 96766150361096) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1116988376039227438) (lf 7305793448880598712356) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 1116978477548437532) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 7896125296833490157620) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033271307) (lf 3359055) (lf 828759097855115276) (lf 5033271307)) (node (lf 131403384971407) (lf 954875276826345539) (lf 1062950678941237304) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 7896026205547059920926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 136347495546944) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 107212852920336) (lf 7305739393590442262542) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 810742494416699408) (lf 9076861048134287851600) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 5235015720) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513108) (lf 882790748243132424) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 221203) (lf 1135014318951071772) (lf 8707601875600417259542) (lf 221203)) (node (lf 16980091061) (lf 1117010363385823248) (lf 16980091061) (lf 16980091061)) (node (lf 6510321693) (lf 9150503889449974857772) (lf 6510321693) (lf 6510321693)) (node (lf 1139544861982818492) (lf 130852286480422) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 1098975075229401096) (lf 4630814725)) (node (lf 3154485291) (lf 100060793167926) (lf 9002947946860493013028) (lf 3154485291)) (node (lf 7047028745) (lf 1116978477548552220) (lf 7047028745) (lf 7047028745)) (node (lf 15369543845) (lf 900819985864589366) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3391835) (lf 8560181039900245147660) (lf 42333143965709)) (node (lf 12282405043) (lf 963886879429279828) (lf 1062963873080770640) (lf 12282405043)) (node (lf 1712209) (lf 9150485867354883948574) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 9298077857433082495048) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981046450943836164) (lf 109955994902544) (lf 7305586274501646270484) (lf 10182981046450943836164)) (node (lf 31339772813353) (lf 819754091852234768) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164759) (lf 136347495546920) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130743) (lf 1062934733606715404) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414155484147122316) (lf 89620801503262) (lf 1044931880640380950) (lf 8117414155484147122316)) (node (lf 1564847) (lf 783712100156768284) (lf 1564847) (lf 1564847)) (node (lf 16980353181) (lf 7527091332868290822190) (lf 16980353181) (lf 16980353181)) (node (lf 794689) (lf 936849885817864248) (lf 794689) (lf 794689)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 9002902895471056437256) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 10939383872) (lf 891813885987192870) (lf 11068532865973856010252)) (node (lf 1663051) (lf 954849988058611742) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 7896125297933001785398) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707914) (lf 3244397) (lf 6789077437138304417806) (lf 918828892453707914)) (node (lf 93091568025198314593337364) (lf 810733698323546128) (lf 9076680890955053170744) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 9150548917749667250206) (lf 5436416017) (lf 5436416017)) (node (lf 111830139851395719213236274) (lf 1117004865827618892) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 30238650327059) (lf 136350381572112) (lf 936830091722539028) (lf 30238650327059)) (node (lf 516157) (lf 1008906378532012048) (lf 516157) (lf 516157)) (node (lf 6510256201) (lf 7379508371979579588652) (lf 6510256201) (lf 6510256201)) (node (lf 8121147449) (lf 96767426330644) (lf 8121147449) (lf 8121147449))) (node (node (lf 1843357) (lf 100066497314856) (lf 8560226081394077073430) (lf 1843357)) (node (lf 97926681115941660810297348) (lf 9150359765465805717532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 8265042160611307880494) (lf 15101321425) (lf 15101321425)) (node (lf 3547567) (lf 1071986464089030764) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3277077) (lf 8559964864919107715080) (lf 286727)) (node (lf 125905692565637) (lf 918828892922937388) (lf 1044931881579905060) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 7527091322972686172188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 918833285130879028) (lf 1892515) (lf 1892515))) (node (node (lf 40134926016521) (lf 3293509) (lf 9076473701182937939980) (lf 40134926016521)) (node (lf 34637770711055) (lf 109956397858883) (lf 1062963868517138470) (lf 34637770711055)) (node (lf 130305886871749) (lf 9297942726354516951070) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 1008916274136809536) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667109314694) (lf 3391869) (lf 1062927584633077774) (lf 95667109314694)) (node (lf 1499191) (lf 94560953106448) (lf 9003074065242245660740) (lf 1499191)) (node (lf 46734814781461) (lf 1116991671687872552) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320629) (lf 9298167936022699835476) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12416376981) (lf 918841536836894748) (lf 8560181044298291658772) (lf 12416376981)) (node (lf 4362575925) (lf 963882476215304208) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 1135001672419377196) (lf 1810587) (lf 1810587)) (node (lf 1007731) (lf 891802896575283236) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1597587) (lf 3490079) (lf 936823494652772360) (lf 1597587)) (node (lf 31338833174565) (lf 98966985883700) (lf 8781532974780047196196) (lf 31338833174565)) (node (lf 7047028807) (lf 7822320292945868685340) (lf 7047028807) (lf 7047028807)) (node (lf 7852564549) (lf 954862082686828596) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3539279) (lf 1044931879969292300) (lf 11476787339)) (node (lf 1071961176731410574) (lf 1135019267223158860) (lf 891820490170613828) (lf 1071961176731410574)) (node (lf 8707854107422429315212) (lf 900806791725056030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1117009263874179136) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 13086556176) (lf 8560172033800502018062) (lf 10134659219)) (node (lf 135802102669491) (lf 94563234840592) (lf 9076897090125446414440) (lf 135802102669491)) (node (lf 1098999269653250196) (lf 136347495432232) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 1062934733338279944) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 783713201077731358) (lf 96767089885206) (lf 1269899)) (node (lf 1135011022027194524) (lf 1135043453861691408) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 8389369933) (lf 8265096202707324796972) (lf 8389369933) (lf 8389369933)) (node (lf 16510730462) (lf 101166881923128) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 8560117987306438590472) (lf 13221568645)) (node (lf 11611234443) (lf 963877534855512118) (lf 9076843009546522525732) (lf 11611234443)) (node (lf 128107132035271) (lf 9150548916650155622428) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 963870381587300406) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 8707908114877520871436) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 1117009263874179139) (lf 1062977067220303976) (lf 16308953267)) (node (lf 53331750412361) (lf 9150503881753393463326) (lf 53331750412361) (lf 53331750412361)) (node (lf 909421) (lf 1135017065582280776) (lf 909421) (lf 909421))) (node (node (lf 14295408787) (lf 112161125400592) (lf 6789140490831622602772) (lf 14295408787)) (node (lf 66524279136297) (lf 98961281417232) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553951430) (lf 1135023662652096552) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 738675560569667598) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551816850382935736334) (lf 963859941058854942) (lf 8560117995003019984918) (lf 10551816850382935736334)) (node (lf 565315) (lf 918820090991149084) (lf 565315) (lf 565315)) (node (lf 6376054863) (lf 9150404811357684154414) (lf 6376054863) (lf 6376054863)) (node (lf 3219847) (lf 891820488761327684) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3309881) (lf 9003056017858387312648) (lf 2617434119)) (node (lf 130303739125901) (lf 116561319460928) (lf 1071957873766367270) (lf 130303739125901)) (node (lf 13758980235) (lf 1134993975837786142) (lf 13758980235) (lf 13758980235)) (node (lf 8121032777) (lf 954863182198456374) (lf 8121032777) (lf 8121032777))) (node (node (lf 17043571204107) (lf 3482023) (lf 738668406764765198) (lf 17043571204107)) (node (lf 134702591025331) (lf 85767141687312) (lf 9076689898154307928120) (lf 134702591025331)) (node (lf 123159329734856) (lf 9298275992726942973982) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880275) (lf 9150548943038434689100) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256632915856606773254) (lf 138551552344080) (lf 828759098391986196) (lf 10256632915856606773254)) (node (lf 516123) (lf 112155286831120) (lf 516123) (lf 516123)) (node (lf 12691900407449786155080) (lf 9150395803058917769260) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8121131065) (lf 1062934734143586324) (lf 8121131065) (lf 8121131065))) (node (node (lf 319523) (lf 10939383848) (lf 9003056025554968707094) (lf 319523)) (node (lf 112713432342661) (lf 783712101364776988) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 9298077843139431333934) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 1108015258960576620) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 6789140484234552836104) (lf 1138821)) (node (lf 1026919682161262724) (lf 1008900885470511148) (lf 1107982276363206692) (lf 1026919682161262724)) (node (lf 1035945575462789314) (lf 9150404801462079504412) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990851) (lf 1008905279020466228) (lf 1990851) (lf 1990851))) (node (node (lf 9740205152082650513412) (lf 3227975) (lf 7231862344203410636812) (lf 9740205152082650513412)) (node (lf 11142328842320922066958) (lf 963880284506996808) (lf 1062977062656868390) (lf 11142328842320922066958)) (node (lf 130306155323589) (lf 7896017198347805163550) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 954875276826345536) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 3506557) (lf 882802293517877262) (lf 9346855575561)) (node (lf 65425170178103) (lf 4295294992) (lf 9076734941847163109446) (lf 65425170178103)) (node (lf 64327135043605) (lf 918834384642424872) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 9298276029010826690656) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220745) (lf 954852741669879836) (lf 9076861015148939018260) (lf 1220745)) (node (lf 4094074925) (lf 117653516173328) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 7896107278036934131756) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 1071946881670430756) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 1107960283042988040) (lf 1409359877)) (node (lf 57728185999399) (lf 1008905283517022260) (lf 8560181053094384680996) (lf 57728185999399)) (node (lf 57729796874309) (lf 9298059818845317169180) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1135006070466002996) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3490135) (lf 1107982274752593932) (lf 15944059559947)) (node (lf 11879694508) (lf 116553870327875) (lf 1071964475265761348) (lf 11879694508)) (node (lf 61028331806735) (lf 963857187447767070) (lf 61028331806735) (lf 61028331806735)) (node (lf 1067481769849749676) (lf 1135024762163740736) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 95662008287248) (lf 9076689875064563744782) (lf 14161207443)) (node (lf 855785096552530070) (lf 1135001672419213328) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6376054855) (lf 1008916274136809512) (lf 6376054855) (lf 6376054855)) (node (lf 13798705064518622167126) (lf 698139315498287116) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 10478020865789331144716) (lf 819741998096760862) (lf 936831191234166806) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 711654507326717980) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 9298167914032467279916) (lf 15101305037) (lf 15101305037)) (node (lf 135255903944894) (lf 127555161251944) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 7674728314962298044424) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1135007172595253302) (lf 108863462883366) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 9298275991627431346204) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 7527172402059630149686) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835723) (lf 3309923) (lf 792714907807285262) (lf 112711552835723)) (node (lf 31339638579221) (lf 1117010363385823299) (lf 1071986465498316908) (lf 31339638579221)) (node (lf 53331750412305) (lf 1008893184392675358) (lf 53331750412305) (lf 53331750412305)) (node (lf 893033) (lf 9298113886230101524552) (lf 893033) (lf 893033))) (node (node (lf 12147925125) (lf 5235040272) (lf 8560027921910960783380) (lf 12147925125)) (node (lf 66524816023593) (lf 1116991671687872528) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553853078) (lf 1135030259721961512) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 828747553117241358) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86441664369572064459407374) (lf 1116979577060089886) (lf 7674728322658879438870) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 1134992876326158364) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 95662746632238) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 1098986071620747332) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 6051171644292049518604) (lf 10134560903)) (node (lf 103915728511117) (lf 123156241842240) (lf 936856480001851430) (lf 103915728511117)) (node (lf 59928820162629) (lf 7527046288075924013086) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 1135007169977630774) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 25840603766799) (lf 3277173) (lf 7305649321597894688782) (lf 25840603766799)) (node (lf 103916265447573) (lf 1134992876326060048) (lf 9003056044246666379320) (lf 103916265447573)) (node (lf 1728595) (lf 1008900880973791272) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 9298276018015710412876) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 89620666974236) (lf 1044931880506163220) (lf 10671546515)) (node (lf 1564861) (lf 123151745286160) (lf 1564861) (lf 1564861)) (node (lf 1549304248956272712) (lf 819749695416352812) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121032761) (lf 828747553654112278) (lf 8121032761) (lf 8121032761))) (node (node (lf 1351717) (lf 123151745089571) (lf 882795691481808932) (lf 1351717)) (node (lf 117111747289221) (lf 8264925057125391384604) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 1116988373153202222) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 6051171642093026263048) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 8560027915313891016712) (lf 1138823)) (node (lf 56628003282983) (lf 95668450885678) (lf 8560118002699601379364) (lf 56628003282983)) (node (lf 1035945575395639430) (lf 85767141982236) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 900818886755680308) (lf 1876069) (lf 1876069))) (node (node (lf 13490004101) (lf 3375437) (lf 9076536751577721241612) (lf 13490004101)) (node (lf 131403519221931) (lf 112161125417036) (lf 882806693846089784) (lf 131403519221931)) (node (lf 130306155323533) (lf 819741997895434270) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1135019264605519936) (lf 7315497005) (lf 7315497005))) (node (node (lf 10035389073414974177288) (lf 3244417) (lf 1062946278613024782) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 116553870016528) (lf 9076861042636729712710) (lf 30239992635415)) (node (lf 134705007206597) (lf 1008906378532012072) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641074869) (lf 738675560167014408) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 101165137297544) (lf 1116978477548462108) (lf 7231862349700968775702) (lf 101165137297544)) (node (lf 8389107757) (lf 963886874261880848) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 918828887218683948) (lf 1810525) (lf 1810525)) (node (lf 139104597410012) (lf 108862053597222) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 936845488643768328) (lf 2483134469)) (node (lf 57727112224777) (lf 100059853537315) (lf 9076689887159191650340) (lf 57727112224777)) (node (lf 57729259970569) (lf 8265060165114212745244) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 9298122882434240004148) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217674763) (lf 3277145) (lf 7305793435686459179020) (lf 42334217674763)) (node (lf 1466419) (lf 136347495546947) (lf 1062958375522631750) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 7527172388865490616350) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 918844280381472840) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 100060054863888) (lf 6051207677487115059220) (lf 29139004465171)) (node (lf 1107989974287310998) (lf 963865983540641808) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426780905495) (lf 1117004865827602472) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130803) (lf 828747552983023628) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312397) (lf 900827138461597726) (lf 828759098526203926) (lf 10537312397)) (node (lf 12819292335) (lf 7895918118056491204636) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 7527082325669036064814) (lf 16980353237) (lf 16980353237)) (node (lf 1024065) (lf 135251742646390) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1105927) (lf 3391797) (lf 9076680864566774104072) (lf 1105927)) (node (lf 11068316684945203691532) (lf 109964249595968) (lf 130853695766566) (lf 11068316684945203691532)) (node (lf 936859236700815496) (lf 86865713889310) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108203214782563847118569510) (lf 8265042165009354391606) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 112711552966797) (lf 3260777) (lf 8559955861018387841038) (lf 112711552966797)) (node (lf 64325255864341) (lf 1135043456478969976) (lf 8560172056890246201400) (lf 64325255864341)) (node (lf 6510223437) (lf 8265096195010743402526) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479568) (lf 9298167929425630068808) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117110136348821) (lf 117653516083216) (lf 96766955667476) (lf 117110136348821)) (node (lf 136901614297269) (lf 918834384642424848) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120885333) (lf 7527055302971760164908) (lf 8120885333) (lf 8120885333)) (node (lf 66528440393785) (lf 1044920335231418382) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8191210140077751713934) (lf 1135014319085289502) (lf 7674737329858134196246) (lf 8191210140077751713934)) (node (lf 1613893) (lf 774704902110019612) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1116988373153087534) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 1044949473161969744) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 6789068428839538032652) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 136352529055808) (lf 1098986069003108390) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 9150359766565317345310) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542600) (lf 9298122883533751631926) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43433863536651) (lf 3252619) (lf 9002749776382260445198) (lf 43433863536651)) (node (lf 134702859460773) (lf 900806791724777488) (lf 7674737355146901635140) (lf 134702859460773)) (node (lf 16309199059) (lf 918829986595848232) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 1008923970718318670) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224791) (lf 819744752848519196) (lf 7674674278363839266836) (lf 12282224791)) (node (lf 1564851) (lf 109956397858832) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 9297978762848117375020) (lf 1007709) (lf 1007709)) (node (lf 136905641238713) (lf 1071941933532561430) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528894341157) (lf 136350381572136) (lf 1062939679260983332) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 7379508363183486566428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 9298122879135705120814) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 792714907404632072) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 548869) (lf 3522833) (lf 675614713446580232) (lf 548869)) (node (lf 88255274414894044026257412) (lf 94568939257900) (lf 882802294994272292) (lf 88255274414894044026257412)) (node (lf 98531217821735768226848834) (lf 9150395794262824747036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925351) (lf 8264961099116549947444) (lf 1925351) (lf 1925351))) (node (node (lf 22541129293829) (lf 3195205) (lf 7231799293808627335180) (lf 22541129293829)) (node (lf 8707709976289488437388) (lf 918844280247222307) (lf 1098987168514752550) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 7895990176750040891422) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 109956397858880) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 3187075) (lf 891790796242862094) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 1008893184392282128) (lf 8560226106682844512324) (lf 9002839869819446395028)) (node (lf 1744981) (lf 954862082686615592) (lf 1744981) (lf 1744981)) (node (lf 112434676557187076642734132) (lf 1135043453861691470) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7896026205551422750854) (lf 900809546141335580) (lf 8560172037099036901396) (lf 7896026205551422750854)) (node (lf 1400987) (lf 1135017065582231568) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 963864884029161516) (lf 1827037) (lf 1827037)) (node (lf 136905708339384) (lf 828752501791981604) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1335435) (lf 3408159) (lf 828737101985267720) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 819754099167117364) (lf 7674728330355460833316) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 1134992876326354972) (lf 5436416071) (lf 5436416071)) (node (lf 7852630117) (lf 8265060178308352278580) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033287691) (lf 3408207) (lf 882802293383659532) (lf 5033287691)) (node (lf 855780697969082510) (lf 1008918479804039244) (lf 1071957878195994680) (lf 855780697969082510)) (node (lf 8117504253868195217548) (lf 8264961087021922041886) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 138546787237952) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1543675923) (lf 89620801110032) (lf 7674674275065304383502) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 819749693805658128) (lf 8781713156148537688168) (lf 93696104703966975552176150)) (node (lf 1098999269653364884) (lf 116553870213160) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513076) (lf 891797947497889800) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1286299) (lf 89620801191966) (lf 8781388851895389683734) (lf 1286299)) (node (lf 12684992669) (lf 1135024762163740688) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 963864884029276204) (lf 6241820749) (lf 6241820749)) (node (lf 16577847519) (lf 134150821412902) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 7231952413996934955016) (lf 9463472261)) (node (lf 3154468875) (lf 954863187500105782) (lf 9076734923155465437220) (lf 3154468875)) (node (lf 114912455614661) (lf 1134992876326469660) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041038983332) (lf 918834384642506806) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217707533) (lf 3473755) (lf 9076689873965052117004) (lf 42334217707533)) (node (lf 12148170899) (lf 963886874261880899) (lf 1071971072335528016) (lf 12148170899)) (node (lf 53331750412365) (lf 9298059819944828796958) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 963880277192065096) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645083369476) (lf 109962102112272) (lf 8559964871516177481748) (lf 10182981059645083369476)) (node (lf 66524279136309) (lf 98960341893136) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 138546787237928) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440087) (lf 698139315632504846) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1302559) (lf 86866653634590) (lf 1107982275423682582) (lf 1302559)) (node (lf 1564831) (lf 819740897712603164) (lf 1564831) (lf 1564831)) (node (lf 6510338135) (lf 819750794927980590) (lf 6510338135) (lf 6510338135)) (node (lf 1729450434685042752) (lf 1044936279022436408) (lf 1729450434685042752) (lf 1729450434685042752)))) (node (node (node (lf 1543626759) (lf 3506487) (lf 8560226073697495678984) (lf 1543626759)) (node (lf 97318390292645) (lf 5235040320) (lf 936849882931986470) (lf 97318390292645)) (node (lf 5302231115) (lf 963857187447570462) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 8265060179407863906358) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 7305586271203111387150) (lf 7527046286980775231620)) (node (lf 93091568025196665124454420) (lf 819740897712504848) (lf 8560181064089500958776) (lf 93091568025196665124454420)) (node (lf 6510223377) (lf 9298122870339612098590) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 1135019264605536332) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832446984211) (lf 136347495456784) (lf 1044916484390043668) (lf 47832446984211)) (node (lf 499755) (lf 1116992771199516688) (lf 499755) (lf 499755)) (node (lf 8120967253) (lf 7527082324569524437036) (lf 8120967253) (lf 8120967253)) (node (lf 8121131113) (lf 96766956363796) (lf 8121131113) (lf 8121131113))) (node (node (lf 15033680028) (lf 10939269160) (lf 8707800033984021921814) (lf 15033680028)) (node (lf 97926681115943859833552900) (lf 9297933718055750565916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 9298059828740921819182) (lf 15101305041) (lf 15101305041)) (node (lf 3383707) (lf 1099008061853302892) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3162391) (lf 8707538817509052563464) (lf 548871)) (node (lf 810742502000967812) (lf 918841537910636588) (lf 1062946280089419812) (lf 810742502000967812)) (node (lf 98531217821735768159698950) (lf 819740899323330588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 98961281515572) (lf 1990891) (lf 1990891))) (node (node (lf 9740061023700435124228) (lf 3342661) (lf 738667307253137420) (lf 9740061023700435124228)) (node (lf 61026049777679) (lf 109964249645128) (lf 1071971067906097190) (lf 61026049777679)) (node (lf 112713566560397) (lf 810734798640676894) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1117002666804314176) (lf 16040943819) (lf 16040943819))) (node (node (lf 95668115988618) (lf 3416479) (lf 1071934784022036494) (lf 95668115988618)) (node (lf 31339772796967) (lf 95660598951952) (lf 9076861041537218084932) (lf 31339772796967)) (node (lf 7852433477) (lf 1135006070465789992) (lf 7852433477) (lf 7852433477)) (node (lf 139104664576213) (lf 9298276022413756923988) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237129) (lf 89620667285532) (lf 8560226080294565445652) (lf 1237129)) (node (lf 4362575917) (lf 1008918473160097808) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 7527172396562072010796) (lf 1827027) (lf 1827027)) (node (lf 1007723) (lf 936838892849070116) (lf 1007723) (lf 1007723)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 1044909887320277000) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 98961281540148) (lf 9002893903664964468772) (lf 22542605918217)) (node (lf 4899528713) (lf 7896107269240841109532) (lf 4899528713) (lf 4899528713)) (node (lf 7852564517) (lf 963869282075787316) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3359063) (lf 1062946278478807052) (lf 13624270987)) (node (lf 1071961176664260750) (lf 1135019264605519939) (lf 936856486444400708) (lf 1071961176664260750)) (node (lf 8707854109071898083468) (lf 918821190502973470) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 1135023662652096576) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 94568939094032) (lf 7674737325460087685134) (lf 12013707411)) (node (lf 135802505339063) (lf 963864884028997648) (lf 9076870070726705397868) (lf 135802505339063)) (node (lf 1761367) (lf 138546787123240) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 1098963530357309448) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1286173) (lf 810737553727979550) (lf 828744798566662166) (lf 1286173)) (node (lf 1564735) (lf 711654505716105244) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 9150539918246993887276) (lf 6241755165) (lf 6241755165)) (node (lf 16510730430) (lf 107763951951940) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 8707691939896383438856) (lf 10000375941)) (node (lf 15772000427) (lf 1008906383028650038) (lf 9076861023945032040484) (lf 15772000427)) (node (lf 114912455614601) (lf 9298122869240100470812) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 1008906378532094006) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 9076861010750892507148) (lf 81000834017453136196747268)) (node (lf 8929043885775664726162) (lf 1135023665269669972) (lf 1071984266475061352) (lf 8929043885775664726162)) (node (lf 5436465225) (lf 9298077834343338311710) (lf 5436465225) (lf 5436465225)) (node (lf 909417) (lf 7896161336625625464904) (lf 909417) (lf 909417))) (node (node (lf 10537312389) (lf 112155286855696) (lf 7231862348601457147924) (lf 10537312389)) (node (lf 35737953542185) (lf 954862082686615568) (lf 35737953542185) (lf 35737953542185)) (node (lf 999917328870719638) (lf 1008923970718318632) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 738668412469018638) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960965571011592206) (lf 963857187447791646) (lf 9002839852772854530070) (lf 10551960965571011592206)) (node (lf 581699) (lf 954848888546983964) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 9297978763947629002798) (lf 6376054815) (lf 6376054815)) (node (lf 3252619) (lf 891820486613844036) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 9076842994153359736840) (lf 4764917767)) (node (lf 103915728511141) (lf 117658683621440) (lf 1098979471933243430) (lf 103915728511141)) (node (lf 1053954476615417994) (lf 6715389548831227346974) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8121032745) (lf 963870381587415094) (lf 8121032745) (lf 8121032745))) (node (node (lf 25839664226315) (lf 3359091) (lf 792723703900438542) (lf 25839664226315)) (node (lf 99517816152213) (lf 963856087935844368) (lf 8560226100085774745656) (lf 99517816152213)) (node (lf 14027423944) (lf 783720896249823272) (lf 14027423944) (lf 14027423944)) (node (lf 16577880243) (lf 9298122895628379537484) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777031044682629126) (lf 734173611149213724) (lf 882802293920530452) (lf 10256777031044682629126)) (node (lf 1007679) (lf 5235015696) (lf 1007679) (lf 1007679)) (node (lf 1549291054145634376) (lf 819749694476828716) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 991337) (lf 738675561106538518) (lf 991337) (lf 991337))) (node (node (lf 1351843) (lf 5235040296) (lf 9076861016248450646038) (lf 1351843)) (node (lf 125908377215173) (lf 7379481341585722294300) (lf 125908377215173) (lf 125908377215173)) (node (lf 827459) (lf 954858784151945262) (lf 827459) (lf 827459)) (node (lf 3293449) (lf 792710509358055432) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 7231862342004387381256) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 7231952429390097743908) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 9297978754052024352796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990819) (lf 1116991671687970868) (lf 1990819) (lf 1990819))) (node (node (lf 9740205152083120300038) (lf 3260743) (lf 7305649320498383061004) (lf 9740205152083120300038)) (node (lf 11142328850567594852366) (lf 1117002666804314179) (lf 1099005860212703270) (lf 11142328850567594852366)) (node (lf 114912724033677) (lf 8264952079822667284510) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 963882476215304256) (lf 7315693613) (lf 7315693613))) (node (node (lf 44531361898509) (lf 3539325) (lf 891809492772634638) (lf 44531361898509)) (node (lf 31339772698647) (lf 109955994943504) (lf 8707908146763358076998) (lf 31339772698647)) (node (lf 134704470319301) (lf 100060793061416) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028021) (lf 129752774959212) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1515669) (lf 1008895937198424092) (lf 738672804811276310) (lf 1515669)) (node (lf 4094074909) (lf 123151745400848) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 8265042159511796252716) (lf 1728667) (lf 1728667)) (node (lf 139104664527069) (lf 11812429862) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 828759097586679816) (lf 2483101701)) (node (lf 57727112241161) (lf 1008913530995081268) (lf 8707755005684329529380) (lf 57727112241161)) (node (lf 44535120437257) (lf 918820091125661724) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 8265096207105371308084) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740152582155) (lf 3178841) (lf 7231952416195958210572) (lf 24740152582155)) (node (lf 11879694508) (lf 117653516173379) (lf 1098986073030033476) (lf 11879694508)) (node (lf 43435743043599) (lf 1008893184392560670) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930401964) (lf 1117015860944044096) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161436819) (lf 98966985670672) (lf 9076734911060837531662) (lf 14161436819)) (node (lf 1107989974287311026) (lf 819750793317302288) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 7986667591) (lf 1135017065582231592) (lf 7986667591) (lf 7986667591)) (node (lf 13798705064518622036022) (lf 738675560435449868) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 10478164998020038606868) (lf 89620801388574) (lf 1044917583901671446) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 7379409283991684235292) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 6715425586424339398702) (lf 16980386013) (lf 16980386013)) (node (lf 135255903944894) (lf 129754184507500) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 8560172030501967134728) (lf 13221666949)) (node (lf 1417261) (lf 109955995140131) (lf 114361021104166) (lf 1417261)) (node (lf 128106595131529) (lf 783713199668396062) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 900819986267308086) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 3424615) (lf 6789068429939049660430) (lf 95118293049477)) (node (lf 29140480991253) (lf 1135024764781297750) (lf 1108015262517346412) (lf 29140480991253)) (node (lf 5436465169) (lf 1116979577060179998) (lf 5436465169) (lf 5436465169)) (node (lf 7315726417) (lf 9150548940839411433544) (lf 7315726417) (lf 7315726417))) (node (node (lf 14295408773) (lf 116559171977232) (lf 8707601874500905631764) (lf 14295408773)) (node (lf 11511308765289750364200) (lf 1135006070465789968) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798001593970114710) (lf 1135043453861691432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 828740405016592398) (lf 2039929) (lf 2039929))) (node (node (lf 10671546511) (lf 1116999920575774750) (lf 8560172038198548529174) (lf 10671546511)) (node (lf 1630403) (lf 6420241642551826022428) (lf 1630403) (lf 1630403)) (node (lf 1827031) (lf 954858784151830574) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 1044943975603830854) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 792711609138135052) (lf 13355786375)) (node (lf 130304812916909) (lf 123158389325888) (lf 1044942872669356070) (lf 130304812916909)) (node (lf 44535388872717) (lf 7822194193255813709854) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 8265096208204882935862) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43432789811215) (lf 3309941) (lf 7674584203072756809742) (lf 43432789811215)) (node (lf 101716973625493) (lf 86864103194640) (lf 9076843020541638803512) (lf 101716973625493)) (node (lf 5839167571) (lf 1116987273641295912) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 963886874261880910) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12282159251) (lf 774708756574732316) (lf 1062946279015677972) (lf 12282159251)) (node (lf 1548467) (lf 136347495432208) (lf 1548467) (lf 1548467)) (node (lf 1549304248956256328) (lf 7896026213243641315372) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 136905775554793) (lf 891797948437413910) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29140078370853) (lf 123156241842216) (lf 891802890870767652) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 9150368772665060474908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843843) (lf 1135002771931119662) (lf 843843) (lf 843843)) (node (lf 3162383) (lf 639585916427550728) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 8707601867903835865096) (lf 1204359)) (node (lf 56628540153895) (lf 95662008434734) (lf 8707691955289546227748) (lf 56628540153895)) (node (lf 1646665) (lf 954848888547180572) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 7822320306140008218676) (lf 7315726437) (lf 7315726437))) (node (node (lf 109960357789828) (lf 3391821) (lf 96766418796556) (lf 109960357789828)) (node (lf 105015240155279) (lf 112155421147203) (lf 891813893100847160) (lf 105015240155279)) (node (lf 130306960629957) (lf 7379517371482252951582) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 116553870327872) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023080250851340) (lf 10939293736) (lf 1071953477867782158) (lf 1225023080250851340)) (node (lf 65424633159703) (lf 136347495235600) (lf 9003083073541012045894) (lf 65424633159703)) (node (lf 121510330671253) (lf 1116992771199516712) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 85221278269448) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 1116999920441557020) (lf 7305649325995941199894) (lf 1269787)) (node (lf 8389107741) (lf 1117009263874179088) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 7822338316140471222316) (lf 6510321749) (lf 6510321749)) (node (lf 139104597409980) (lf 114359611818022) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 1044931879700856840) (lf 4630618117)) (node (lf 57728185999369) (lf 100066497396790) (lf 8560226089090658467876) (lf 57728185999369)) (node (lf 7047094345) (lf 9150503880653881835548) (lf 7047094345) (lf 7047094345)) (node (lf 15906676901) (lf 9150593965840568942644) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944059559941) (lf 3293529) (lf 7674728317161321299980) (lf 15944059559941)) (node (lf 3691421747) (lf 138549404860494) (lf 1098987172541661254) (lf 3691421747)) (node (lf 100949364581849158054887438) (lf 900806792127774750) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927759) (lf 7822338331533634011208) (lf 7449927759) (lf 7449927759))) (node (node (lf 46731190509587) (lf 10939269136) (lf 675621310516346900) (lf 46731190509587)) (node (lf 1107989974220161174) (lf 1008901980485435408) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038389123694614) (lf 1135019264605519912) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775538391) (lf 882790748511567884) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12684861581) (lf 918823944785068062) (lf 882802294054748182) (lf 12684861581)) (node (lf 12819292319) (lf 9150296715071022415900) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 8264952088618760306734) (lf 14832803997) (lf 14832803997)) (node (lf 8389402689) (lf 882806692436803640) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 7674737322161552801800) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 112161125400640) (lf 134152230699046) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 900806791724859422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040927463) (lf 9150485880549023481910) (lf 16040927463) (lf 16040927463))) (node (node (lf 774704907278172292) (lf 3309929) (lf 6051207674188580175886) (lf 774704907278172292)) (node (lf 64324987297813) (lf 711654505045000208) (lf 8707746009480191049784) (lf 64324987297813)) (node (lf 53331750395921) (lf 9150539910550412492830) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 9298276015816687157320) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 123156241842192) (lf 828743699055034388) (lf 117110136283269)) (node (lf 16711622839) (lf 100060793061392) (lf 16711622839) (lf 16711622839)) (node (lf 6510272585) (lf 8264925065921484406828) (lf 6510272585) (lf 6510272585)) (node (lf 991351) (lf 1062934733740933134) (lf 991351) (lf 991351))) (node (node (lf 1302685) (lf 94568939094056) (lf 8560181045397803286550) (lf 1302685)) (node (lf 46734412161093) (lf 7379472334386467536924) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338129) (lf 1135002771931004974) (lf 6510338129) (lf 6510338129)) (node (lf 3449251) (lf 1062963871671484496) (lf 3449251) (lf 3449251)))) (node (node (node (lf 891795199122014343) (lf 3440961) (lf 7674512144379207122956) (lf 891795199122014343)) (node (lf 8707709976289488486564) (lf 138546787123235) (lf 936857579513495590) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 783713200876404766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129425608) (lf 9150593966940080570422) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 43433863667727) (lf 3277175) (lf 9076536752677232869390) (lf 43433863667727)) (node (lf 134702322458773) (lf 918821190502694928) (lf 8560181070686570725444) (lf 134702322458773)) (node (lf 14295916691) (lf 95662746484776) (lf 14295916691) (lf 14295916691)) (node (lf 112434676557187077582389332) (lf 1117010363385823310) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429708439) (lf 878301993364799516) (lf 8560117993903508357140) (lf 14429708439)) (node (lf 1564843) (lf 954873077803057168) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 900814488306450476) (lf 778315) (lf 778315)) (node (lf 136905708437736) (lf 1107970730551590934) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88253503491431971867082756) (lf 138549404860456) (lf 1071946878649942052) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 7527082315773431414812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 9150593962542034059310) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 7305577260705321746440) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90119) (lf 3358995) (lf 792716006916276232) (lf 90119)) (node (lf 99517413499013) (lf 94562496806956) (lf 891809494249029668) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 819740898383806492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990887) (lf 9297978767246163886132) (lf 1990887) (lf 1990887))) (node (node (lf 40133315338245) (lf 3227973) (lf 7305586270103599759372) (lf 40133315338245)) (node (lf 1433647) (lf 918844288233209928) (lf 1107994367903711270) (lf 1433647)) (node (lf 130306155323595) (lf 8264925058224903012382) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 954873077803057216) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3219847) (lf 936826793187655694) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 1116979577059786768) (lf 8707800059272789360708) (lf 9002857884217955877012)) (node (lf 5704933445) (lf 963869282075574312) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028083) (lf 9298122900026426048596) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237141) (lf 900827138327379996) (lf 8707745989688981749780) (lf 1237141)) (node (lf 855787295240175770) (lf 112155421147152) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810643) (lf 1008900880973955116) (lf 1810643) (lf 1810643)) (node (lf 136905574121656) (lf 828752499644497956) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1597579) (lf 3440927) (lf 882780298319020040) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 98966985769012) (lf 8560172045895129923620) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 7527172387765978988572) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 9150503893848021368884) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3440975) (lf 891809492638416908) (lf 9597722763)) (node (lf 1071961176731410602) (lf 1117004868713644108) (lf 1098979475960266808) (lf 1071961176731410602)) (node (lf 8707800064226900869260) (lf 9150404802561591132190) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 963886874261880896) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5570224147) (lf 86865915133968) (lf 8560117990604973473806) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 94562295316496) (lf 9003074085033454960744) (lf 93696104730988573316399126)) (node (lf 1098995421161226388) (lf 117653516058664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9150688575524852891828) (lf 936833943771676680) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302683) (lf 107212987236382) (lf 9002749780780306956310) (lf 1302683)) (node (lf 16980091053) (lf 1117015860944044048) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 1008900880974069804) (lf 8389369941) (lf 8389369941)) (node (lf 16577847487) (lf 101166881374235) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 10000343173) (lf 3375405) (lf 7305739390291907379208) (lf 10000343173)) (node (lf 7181033515) (lf 954863182198366262) (lf 8707908128071660404772) (lf 7181033515)) (node (lf 128106595147973) (lf 8265096193911231774748) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 100060793143350) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3490139) (lf 8560226075896518934540) (lf 42334217805837)) (node (lf 16308936883) (lf 963886881576763476) (lf 1098992670099800144) (lf 16308936883)) (node (lf 5436465229) (lf 7822338308443889827870) (lf 5436465229) (lf 5436465229)) (node (lf 131407344877742) (lf 1008916274136858696) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537312403) (lf 109955995164688) (lf 738671705299648532) (lf 10537312403)) (node (lf 35737953558569) (lf 900818886352863248) (lf 35737953558569) (lf 35737953558569)) (node (lf 122609976533143) (lf 1008922871206674472) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775308983) (lf 698140415144149006) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696838159) (lf 954852741804097566) (lf 7231952421693516349462) (lf 34636696838159)) (node (lf 4362575929) (lf 85766202261532) (lf 4362575929) (lf 4362575929)) (node (lf 6510338127) (lf 7896026214343152943150) (lf 6510338127) (lf 6510338127)) (node (lf 3162371) (lf 1062950677531951160) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 8707800026287440527368) (lf 2617368583)) (node (lf 97318390292621) (lf 116559171977280) (lf 1044936275599491110) (lf 97318390292621)) (node (lf 7181295691) (lf 1008893184392364062) (lf 7181295691) (lf 7181295691)) (node (lf 16577781959) (lf 9150503894947532996662) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828892453707908) (lf 3375473) (lf 7674521152677973508110) (lf 918828892453707908)) (node (lf 101716973740197) (lf 85766202163216) (lf 8707755016679445807160) (lf 101716973740197)) (node (lf 123709085556937) (lf 9150593953745941037086) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662547) (lf 8265096220299510841420) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 138549404860432) (lf 1062930883167961108) (lf 30238650327047)) (node (lf 516147) (lf 1135007169977434128) (lf 516147) (lf 516147)) (node (lf 8120868937) (lf 7896017206044386557996) (lf 8120868937) (lf 8120868937)) (node (lf 991349) (lf 828747553519894548) (lf 991349) (lf 991349))) (node (node (lf 1335331) (lf 109962102112296) (lf 9076734915458884042774) (lf 1335331)) (node (lf 117111747322053) (lf 6641611578635998052380) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958095056) (lf 8265060175009817395246) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178761) (lf 1108015258624950299) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 738665108229881864) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 94568939372588) (lf 1071953479344177188) (lf 1026919682631049378)) (node (lf 118210990497927) (lf 7896026204447548293148) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 954862082686713908) (lf 1925315) (lf 1925315))) (node (node (lf 9740205138888510980100) (lf 3162439) (lf 792723703766220812) (lf 9740205138888510980100)) (node (lf 11142112669538808283150) (lf 954873077803057187) (lf 1098992666072973350) (lf 11142112669538808283150)) (node (lf 130305886871693) (lf 7379508364282998194206) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 1135017065582231616) (lf 16040943787) (lf 16040943787))) (node (node (lf 95668115988614) (lf 3441021) (lf 1107963581577871374) (lf 95668115988614)) (node (lf 31339772796951) (lf 98959536488464) (lf 8560226107782356140102) (lf 31339772796951)) (node (lf 5704818709) (lf 100059853537320) (lf 5704818709) (lf 5704818709)) (node (lf 139104664576181) (lf 9298167937122211463254) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1515671) (lf 85767142006812) (lf 8707908119275567382548) (lf 1515671)) (node (lf 4362575901) (lf 1117004865827602448) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 900814488709169196) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 1044925283906158628) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1062924286098194440) (lf 1089541)) (node (lf 57727112241189) (lf 954862087988478004) (lf 9076680879959936892964) (lf 57727112241189)) (node (lf 57729259986953) (lf 8265042150715703230492) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1008905279020580916) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 1071953477733564428) (lf 7453250302387237781643)) (node (lf 11879694508) (lf 1135019269370642508) (lf 1044942877501489220) (lf 11879694508)) (node (lf 61028331806791) (lf 86866653610014) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135037413930598604) (lf 1008923970718318656) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161191059) (lf 94562496643088) (lf 8560181040999756775438) (lf 14161191059)) (node (lf 135802102669463) (lf 1008900880973791248) (lf 9076897092324469669996) (lf 135802102669463)) (node (lf 5839151175) (lf 109956397858856) (lf 5839151175) (lf 5839151175)) (node (lf 65428660084791) (lf 1107970729612066824) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 33537050976269) (lf 810734798842003486) (lf 882787994900414486) (lf 33537050976269)) (node (lf 4362592311) (lf 6346391615862070296604) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 9150548925446248644652) (lf 8389369885) (lf 8389369885)) (node (lf 16510599358) (lf 108863463579718) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 9002839845076273135624) (lf 11074117765)) (node (lf 11745452171) (lf 1008913531129298998) (lf 101166881374246) (lf 11745452171)) (node (lf 128106595147913) (lf 9150593952646429409308) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 1116992771199598646) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3162467) (lf 6051198666989325418510) (lf 95118293049483)) (node (lf 1482805) (lf 1135023667417153620) (lf 1099005864239333480) (lf 1482805)) (node (lf 44535523123217) (lf 954849988058923038) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449944145) (lf 8265096218100487585864) (lf 7449944145) (lf 7449944145))) (node (node (lf 12147990677) (lf 112163272884240) (lf 7305649324896429572116) (lf 12147990677)) (node (lf 66524816023605) (lf 963869282075574288) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568553951382) (lf 1135024762163740712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 85221680922638) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777399830) (lf 1008913529518686238) (lf 9076626829067826954262) (lf 10551960982613777399830)) (node (lf 614467) (lf 1008892084880736284) (lf 614467) (lf 614467)) (node (lf 6375989279) (lf 900815587818078254) (lf 6375989279) (lf 6375989279)) (node (lf 3260675) (lf 1044942876092203076) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 9003074032256896827400) (lf 4765048839)) (node (lf 97318390243469) (lf 117653516083264) (lf 1107986671322202150) (lf 97318390243469)) (node (lf 1679437) (lf 774706001621647390) (lf 1679437) (lf 1679437)) (node (lf 7047028777) (lf 1008906378532208694) (lf 7047028777) (lf 7047028777))) (node (node (lf 17043571204103) (lf 3391859) (lf 6789140487533087719438) (lf 17043571204103)) (node (lf 134702322573477) (lf 1008892084880637968) (lf 9002947957855609290808) (lf 134702322573477)) (node (lf 15034097868) (lf 819749693805658152) (lf 15034097868) (lf 15034097868)) (node (lf 16309182643) (lf 9150593979034708475980) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777044238822162438) (lf 711654507528044572) (lf 891809493175287828) (lf 10256777044238822162438)) (node (lf 417835) (lf 116553870213136) (lf 417835) (lf 417835)) (node (lf 1549304248956272724) (lf 7379517379178834346028) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121032761) (lf 85222217793558) (lf 8121032761) (lf 8121032761))) (node (node (lf 1400995) (lf 13086867496) (lf 96768029409316) (lf 1400995)) (node (lf 117111478853765) (lf 7527055294175667142684) (lf 117111478853765) (lf 117111478853765)) (node (lf 827427) (lf 963865983540903982) (lf 827427) (lf 827427)) (node (lf 3326217) (lf 7674476113383164837896) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 7305649318299359805448) (lf 1335429)) (node (lf 30239724216359) (lf 1116987276527599660) (lf 7305739405685070168100) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 900805692213428252) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1597603) (lf 1135006070465888308) (lf 1597603) (lf 1597603))) (node (node (lf 9740205152083120300036) (lf 3293511) (lf 7674584201973245181964) (lf 9740205152083120300036)) (node (lf 11142328850567594819598) (lf 1135017068199903304) (lf 1108013059601661990) (lf 11142328850567594819598)) (node (lf 130306960662733) (lf 9150395795362336374814) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 1008918473160097856) (lf 8389501005) (lf 8389501005))) (node (node (lf 44531361898505) (lf 3383707) (lf 936845489046421518) (lf 44531361898505)) (node (lf 65424767508519) (lf 112155286634512) (lf 9003056051943247773766) (lf 65424767508519)) (node (lf 117112149942421) (lf 954863182198259752) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205973) (lf 698139315229851656) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416360585) (lf 1008913529384468508) (lf 792723704437309462) (lf 12416360585)) (node (lf 8389107765) (lf 136347495546896) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 9150485875051465343020) (lf 1663131) (lf 1663131)) (node (lf 139104664527037) (lf 101165472088102) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 882802293115224072) (lf 4630585349)) (node (lf 31338833158153) (lf 1116991674574110772) (lf 8781541981979301953572) (lf 31338833158153)) (node (lf 7047028805) (lf 7822338307344378200092) (lf 7047028805) (lf 7047028805)) (node (lf 15638241445) (lf 9298113875234985246772) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 3211609) (lf 7305739392490930634764) (lf 24740957888523)) (node (lf 1450158) (lf 123158389325902) (lf 936857585956028486) (lf 1450158)) (node (lf 61028197523471) (lf 1116979577060065310) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 1135030259721961536) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 100059182293008) (lf 8707908115977032499214) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 95661806960656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839052823) (lf 954875276826345512) (lf 5839052823) (lf 5839052823)) (node (lf 113038991888536552793096246) (lf 85221546704908) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10478164998020038606860) (lf 86865915412510) (lf 1062931982679588886) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 7526983236581629083676) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 810743594733699118) (lf 15101304989) (lf 15101304989)) (node (lf 1024121) (lf 130853696135278) (lf 1024121) (lf 1024121)))) (node (node (node (lf 13221798021) (lf 3522863) (lf 8707745983091911983112) (lf 13221798021)) (node (lf 24741897609229) (lf 109962102112320) (lf 127555160834086) (lf 24741897609229)) (node (lf 128107132035209) (lf 810734797835272222) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798631) (lf 7822320307239519846454) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 3178857) (lf 7305577264003856629774) (lf 112710479093893)) (node (lf 31339638464533) (lf 1135030262339436640) (lf 7305793459875714990136) (lf 31339638464533)) (node (lf 5436448841) (lf 1134993975838097438) (lf 5436448841) (lf 5436448841)) (node (lf 893009) (lf 9298122893429356281928) (lf 893009) (lf 893009))) (node (node (lf 14295670933) (lf 116553870237712) (lf 9002749779680795328532) (lf 14295670933)) (node (lf 11511308769138242388008) (lf 100059853537296) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510272597) (lf 6715398563727063498796) (lf 6510272597) (lf 6510272597)) (node (lf 66528440393833) (lf 882790748645785614) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12819095695) (lf 1134996726899245086) (lf 8707745990788493377558) (lf 12819095695)) (node (lf 1663171) (lf 6641602571436743295004) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 963865983540789294) (lf 14967038111) (lf 14967038111)) (node (lf 3326211) (lf 1062958374113345606) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 6789041407241773760524) (lf 10134610055)) (node (lf 130304007577741) (lf 136350381572160) (lf 1062957271447273510) (lf 130304007577741)) (node (lf 59928820162573) (lf 7895981169550786134046) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425608) (lf 9150539923744552026166) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 43433863553039) (lf 3162487) (lf 8560027918612425900046) (lf 43433863553039)) (node (lf 134702591025317) (lf 774706000279355408) (lf 9076861034940148318264) (lf 134702591025317)) (node (lf 5839151123) (lf 819750793317302312) (lf 5839151123) (lf 5839151123)) (node (lf 66528305913909) (lf 1117009263874179150) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642899) (lf 783715955829489692) (lf 7231952420594004721684) (lf 14429642899)) (node (lf 1548459) (lf 138546787123216) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 8264961094718503436332) (lf 778333) (lf 778333)) (node (lf 136905775554745) (lf 1044920335768289302) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 24741763391493) (lf 123151745310760) (lf 936838887815561252) (lf 24741763391493)) (node (lf 7822338331541218279556) (lf 9297942725255005323292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 8265096203806836424750) (lf 942147) (lf 942147)) (node (lf 3211535) (lf 792711608869699592) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 9002749773083725561864) (lf 1335431)) (node (lf 30239724199943) (lf 107214061174830) (lf 9002839860469435924516) (lf 30239724199943)) (node (lf 4899528773) (lf 963856087936139292) (lf 4899528773) (lf 4899528773)) (node (lf 7852597349) (lf 8265042163909842763828) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3457357) (lf 882782497342275596) (lf 1138699)) (node (lf 131404458762415) (lf 112163272900684) (lf 936849889374634040) (lf 131404458762415)) (node (lf 121509793800333) (lf 819741998834958366) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824868412175078228012) (lf 117653516173376) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1225023080250851336) (lf 89620666875920) (lf 1107982274886811662) (lf 1225023080250851336)) (node (lf 93694038668630720082395158) (lf 138546786926608) (lf 8707908152260916215888) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 109955995140136) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 96767426232328) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 237595) (lf 1134996726765027356) (lf 7674584207470803320854) (lf 237595)) (node (lf 12685058221) (lf 1135023662652096528) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 7896125292435443646508) (lf 6510321741) (lf 6510321741)) (node (lf 139104597278908) (lf 127553751547942) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 1062946278210371592) (lf 2483200005)) (node (lf 10920940888539839889416) (lf 100060054945846) (lf 8707800041680603316260) (lf 10920940888539839889416)) (node (lf 5436416009) (lf 9298077833243826683932) (lf 5436416009) (lf 5436416009)) (node (lf 16443547845) (lf 9298167918430513791028) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740152582149) (lf 3342681) (lf 8560172032700990390284) (lf 24740152582149)) (node (lf 3557187603) (lf 138546787237955) (lf 1107994371796418630) (lf 3557187603)) (node (lf 100949364644900102929465358) (lf 7822320294045380313118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 7896125307828606435400) (lf 7449731119) (lf 7449731119))) (node (node (lf 29139004465157) (lf 4496818192) (lf 792716007721582612) (lf 29139004465157)) (node (lf 1515577) (lf 1116988373152940048) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 117653516173352) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 936825696562053132) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914386137229) (lf 918821190502998046) (lf 891809493309505558) (lf 103914386137229)) (node (lf 1564855) (lf 9297870667660967264284) (lf 1564855) (lf 1564855)) (node (lf 16980353229) (lf 819750793988456494) (lf 16980353229) (lf 16980353229)) (node (lf 991329) (lf 891813891691561016) (lf 991329) (lf 991329)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 8560181037701221892104) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 112155286855744) (lf 135251742343206) (lf 11068532857727317475340)) (node (lf 1044949476249747592) (lf 918821190502776862) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577798375) (lf 9298059833138968330294) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095354028164) (lf 3342697) (lf 675618011981463566) (lf 918820095354028164)) (node (lf 93089501971846011145191444) (lf 85764591550480) (lf 8781532985775163473976) (lf 93089501971846011145191444)) (node (lf 5436448785) (lf 9298113863140357341214) (lf 5436448785) (lf 5436448785)) (node (lf 7986913395) (lf 963882476215320652) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957683957892) (lf 123151745310736) (lf 882786895388786708) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 954863182198259728) (lf 16711622837) (lf 16711622837)) (node (lf 8120967255) (lf 6715425585324827770924) (lf 8120967255) (lf 8120967255)) (node (lf 8121147497) (lf 738675560972320788) (lf 8121147497) (lf 8121147497))) (node (node (lf 15100797085) (lf 95668450738216) (lf 8707754997987748134934) (lf 15100797085)) (node (lf 97926090784102505085681668) (lf 7895981168451274506268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321745) (lf 900815588220796974) (lf 6510321745) (lf 6510321745)) (node (lf 3482023) (lf 1062977065811017832) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3473729) (lf 8707529812508821061644) (lf 1122313)) (node (lf 8707655931444491223180) (lf 138549404860480) (lf 1044943972181000230) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 7379481342685233922078) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136355080093896) (lf 9298167919530025418806) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81604190059559036492267526) (lf 3309943) (lf 96766553014286) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 86866653331472) (lf 8707755023276515573828) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 1008901980485435432) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389300) (lf 1135024762163740750) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159239) (lf 89620667170844) (lf 8707691946493453205524) (lf 12282159239)) (node (lf 1564827) (lf 963880277192015888) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 918828887084367916) (lf 680011) (lf 680011)) (node (lf 1121531563521933496) (lf 90170355662884) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274414894044227608610) (lf 783720904101576748) (lf 1098968476816818212) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 7822230220953321111580) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 9298167915131978907694) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 8559955857719852957704) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p37588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x221c44587cb0f9a1f5443487f3106a0d5c066820126f50b9604188ef0a1a143c1b6836706c6020402f806300ba1e4c4538909121e13043f287dd0d7a22b4476885d0a7a1b8c172468186c60d9c1d784670cb61cc418986810f890b962b99377117a18bc3ea82e510d60d5a340c08308e223bc286850f0afe15f4040805f00c60034000862707c2221444387cb0f9a21a445b88e306ae15cc34f853d04b21a023e2c7310626020c238865b11de143c2bf857d0af20ebc1b5836300be018c3f181b5102e1f94456853d0ae61f1445c88fb12351f8e23883af06d20d8c08c80810106017c031805d001a001c00087e30fca211c3e289190f961fc444280cd07c218bc12e47e38afa3192398c3670afa15fc23884670cb61cc431586270af20eb41b683630232017c030806300ba23543c987e312112356238865b0106235447749d58b6a0e8c3d048ef801a00042ba937f07bd239e48388848e63020c02f806100c6003400083e1110a1f2c45b87310ae5235632d83af11ce1f2c48c87c48e632354398872f26ed239e287850d08e215f41d6836702320204041805f00c2018c02e800d00021fc444283e10c4e4e2c3f1c7e510be228c19284c10e561f8a340c2e50d0222b242cc3b7075e21642ea85d9196522c63ef88a89093243442448a786da0d8c041805f00c6228c45387e50fba242445887930a7a14349c148d5864a275429e48af8fba22c23f1c6bb0f59196e2ed846708e215fc2be857908c60edc1d783ad06d60da41b181190102020c058805f00c60174006800700021efc9c787e5102e211c3dc87e311ce0c4c457865b0a1a0f7c9c18885110e14f43e587cd116221a43f987dd06ae033445382d909821b2c12e48af87b6020c02f806300ba06d409c850f270614f445887dd114e130435d87b10b0a16342ec84ab0a46331a32dc3db115e0f6c1d6836d06ce017c030806300ba016c3d787b10d76198c26088a5114e1f6c3ee88ef11622354371853d270a13bc9c686d30c4e196c9bb538da62247941ea854908354e1625593870b82314c3a08c4c93ab22cc466886491cf0f6c02f806100c601741db83af10b222be2c285d9095632b242cc3ad06ce1ebc3d8872b0d760c9426088631206229a3f1c579271e1f943dc8847102e020c2be857f08e2119c3df836b06d20d9c1b1805f00c2003400380010d261f8c286862b07be4e0c44388890f9a1f443f988f30dfa1c142f9872f271a22cc3f08865064a0b6c16c81b504ba03323f1d38f0fca1ee44738859102e020c08c857d0afe11c43df83db076e0ebc1d6836d06d60d9c1b1805f00c60174006800900024e1418988af0272143c1ef9383111214f43e888b110161f740a188a70fc6130435d87b10b0a16342ec852319be331c3568c74915f0cfc2ed846708e215fc2be857902320204041805f00c6017403f800d000e00040da89d50aae14f41ef88af1162221444387db0fba1f2c3e688ef114e21a43f986e309820d5c06686bd05ca07ec9bb49d588e24e446568cb30baa1ebc3d887410e921d343438ceb13aa27443538618a7231a4c238846307b602c40068007000217643d886bb0d0e1b6c334862107c2221c3e687f3019a09549c884ef0d66118431c87871d814e462ec87b10d0e1ebc33181a727223ae49c9c7411d654e4635385bf26ba166425286eb09e2186422e853f14d94e1608c8471102e211c42c869311ce0d9c1b180810106018c02e800d00160024000938507be221c444888b0f9a1f443ea87f3101620d49c8938b90b2211c40b84710af20dac1b4836706c6001c00081b505c603349c5825ca70b1a4c238857906d60da41b38363001a001c000850f0aae06d4171938b04ba03343f987cd110e0f8431086db0d764e129c8c14502860b843f1862f04014e3e08c857d0102017c031805d18cb228c45684c10d7631929c6c08300be018c286862b27064ddc397853c98cb15fc2be83b7075a1eb43d8872b0baa176429e8c64a717003400580010c5e0f8410193899116232c41a53878b7e12aa9c2c3ad06d20d8c34987b904ba1ec42ea85d919ca31dc3568cc8a707003400083df270315c49bfc88526fb241c45b537b86d60d9c1b182e5036a4de642e890310354dde006800b00020f84467c5f9119e220a9bac00d000218841f0867126e7221448388d8a6e3069c0d581088fc7030499b811d0aee15e440287e309754ce634386b08d03245c42c467f8cfe17ec3404913a672244a0aec15d07e614aa474c7df11d14dbe1c082aca6db07bc0f883868fc71f8c455536b84920a029b4c46b0b314d9e1d386ad0f454d96038809d002604229b1c3af268d4d863ef880102394d7e43d8819921a2062401c7e11005216e43d890d10b54d761eb83d90b3125164a4894500594d6e2448598a6b303641038282a6af01ec20b535585864d429a9c391071e30ca9a8c249073e0e1a9a7c19f0b5e06d29a6cb7b01fa2bea9a5c39f26930adc1405347857a0c8a9a2c63f07f54d0e4179341920a20e2086c10d0036043a42bc7e310ad214e4758852909f245c427533f89f21492485c90d12154cf60388108a67721e4411c917104520ae466882a919f241446753398fc2207a99bc19f018206dc99ac11d2667206448687fca663183c30685fd0a2a140c00a83fc9b474cc46d180c316614cc606080c7171d) (ReplayFast.packedGroup 6 0x1f7a41bc6490c42002c00087310ce2031446f82010fb31f6441b40af835602ba454c27105711f6e88687b38a1e0332340c68107c5033600680010c4219243b987da800f001c3d980cd03c213ba3d9c1190102020c02f806100c646cc0c3818f0f6649f402d800d00020f5420a87df0a92191c330916325224a24287875f0c421f6e338937307c51ece1ed81190106018403f805b00120004230845b0cc20f5420d852d0a92458c93292910a1e1d8c325c571270622dc48380c31012050a066c007019a192c276805d00c6018402f91b10896437c02f8061054246e436691b48c9703340038187031e13bc0f185e50bc613b4030806300ba192c882829d05421ec2325c30b00b60f54225864b030a106c01181a90266181423685988c97016c030830b0f660f6c040808300ba15242a087850a4644048689109221e1dcc287864b018631223d9c29d05420424011818506d715243d940cd800e0c2c040808300be0184031805d00b6287c3ed84eb2356176c0f185e50bc6061c0c780cd222a45bc1b58109015a166428780c3004630ac27c8184819b016c1ea84150fbe198406647db80be01843ed91aa9147236c3f9c8e511751f6e1858187031e1fcc2f285e311720204041806100ba016c22580cd030a008c08490fe819b016c50f852d0a92150406680c30b3202b43ed40cd80b6287c0668599114602b605681088fe7001c27747dba1a644642878621001a002400083e3110a22243e587d1116e202c2b881430ee645aa066d17325424b4428787632705001e08c805f00c2017400380cd0fb646ca3eec3d508291f6e0ea9106819b0784278846f0102020c02f806100c6017406687db0102020c030806300ba016c0ea817d031e441488083d50896106c88486470ee64dd2172c7e108b9033602f806100ba243a003c46f07b60b9408c80830162017c031805d00b6001c12a80c10fba176c0f185b3019a12942c9846b0212439c0c3818f21b2148c892850f183a0d2447740cd89ce178c5da8c29034203323eec08101060ae43ee47dba362437c22582a1236a1f6c8dc47dd88de017c45987dd09e11f7e1ea84168fbb079402f8061235617040d2806100c601740c381c306e60ddc92982a70cca17040d2846f00b60f54225841b0a8e15242a0859908d60424456400787b60b9408c8081010602c4030805d00b6001c0f187dd17921f8c2738d588fbb16cc1ed80810106017c030806300ba016c9bb819f09ce178c6978c5d019b173c0e588290fbe03323e6c665054d0dae94e916f0ee2143c47740cd91520f0c1b5400788de0f6c08c80830162017c0308063001a001c00081e5034a06b42e080cd0fba1fcc3e6888707c218843178c65074a070c0c3937b26fa12b4138919ea6fb13c48d8844b23694dee02f8061235531960f281ad08de017c15c88b309e2017c45c8c650896061c8e15377894a35662358109220d319645c844b0a1e45ca50fd3711ea1246e2e485cf1b4d2466011818491db063c8d548e38976235645888289173018403192529167003400480012382061c8b8850f0286196c1ef48ada232228e88f864b8ebe192c9ba47db8eda1cc2172c1190102020c02f806100c6017402d82e5076e0ed41d783ad0fb6316a3f2c7b919711f6e05888b30fb6373c50d8a1f1ab207745f580c31ba21f941f588ad034e07540b9802d049622e23f2c8a3235d1f6e47187e50fb60f4c8d581d502fa105488a48b3818222cc3ed88e311a922ce0ee8c16915b46cc22291b09147075488147db8fca228c0ea87da9147470422291be8fcb444c0ea91bc8fb7445c222911486d7130435d87b085cb0edc1d7808105ca078462d42e585ca02041d78d2285cb22cc17283b7075e0464058806300ba0dac65a81e518de22b40d283a5196216f40a881c286d70b941ed83b5075e0db41b583630232018c02e89191bb2171c45681dd097637545f588a3114a030c2d187e50fb6374440b88c30b7223b248cc3ad00be0184031805d00b6238c487d0ff03aa46aa476c1b50b0604e4279852291c717640d387af0f62198c15081db220a05f43f048b385ca0edc1da83af0232020c05880c1018a017403188b307b60db41b58cb5195a2ecc2e388ad0b82069425d8cb1114a05443ed81c30a46230c1d484f3197216842c148b3916623560ee8bea9167176445948b988d602ba459c1a7075a017c030806300ba016c006800900020774610898312fe22b460e83df11121f4440581431166076c0c390d091670754081913d0296055401647dd801a001c00080cd0fba0f7a456c36d06d6171c2ce84bb114a1f6c46185070b05229e2dc852290cb199c3f0c3d508350b961ed83af010602c4231847105ca1f8474887e31d091f8617283af1d4211c417283af0162219423183db1d2236043dc87e11d49219606082e5076e0ebc65781dd18352166442890710d11f8e2d984e709491f8635693868edf1dbc36d47dd910e1f1647d87f28e6319249ba46e3834a170c0e146bd922e228a340c1450cb72224233c8e510150c4e372872285cb0b943b8831286cf16cc2524325a6fa2022189c2e50afe15f41b3811900be0184031805d0eba0c9443287e1116614f442c42e58e620c4c04184710cb623bc286850f08ce15fc2be8579075e0464040800d0016001c000868105ca189c34c83e1110a)) (q (ReplayFast.packedGroup 6 0x76a073c5d9078a1ec2071c0e30026039a882c4dd0239440e2ea87510f5d44060d083b901fa074286fc73b0f5d120e38e870d0c3111fe23f8579090543662df87a0a1a31e7c3d086e50c7218627cec1ed0092190417b82129ab301541fb490f8fd21f2e00787cb0f9122a6346846c8f6701ec3d948378e761ebc2c686f08f670f542a4866708351cc6950876325a1192e3b9875f2551146e1e187b4892f18d41fa436b8c6e19ea041c6230401001e003805f0106018c03091b085f70efc3d64083800e046402f80612366001c02f806100ba016c8d590df116646d404191b90cca0a8436386870da646da041c08300c2001c02f805b11661db48da408380c2001c02f805b116646d404191af088a436436491b68107017c03091ab0102020c398883708f2465445491b6815b112c33f40078232018403180ad24fa02b4030806300ba494c882800725060a8445c4007815a0184031864b000e1dc4931832f0eba4a1a003c0ad00c2018c02e910503aa016c003810e8017145428d8598800f02b40308063000e063c931400780c2018c05692530c96001c0408083001500362ed81e480170184031805d220a075402d8109004a004c1dd806300c23e6c0c39161001649fc00691f50c6e0daa006c02700260184031800d05ae243c938400b804a004c03080630f66002c93891f50c86084c030806300ba441414c83bb1f360b3c1618497070e144417d92848c9702b40308063031e498c3b880ad00c2018c02e910503aa494c00380810106016c0848013004600940c3818522c214b432592711a22114493f800b23ea190c10882710d924a02487c49708a218d428283fa86d708449aa8212864b18cc33c40cd80460422056c1190102020c030805d031e03341b5910724ca1dc40c7818722c602b419247db85960e1a20ac5b909510c960ea926507aa016c45c841b02120a7415085fb0c16199c330801300464a34944818500160cd48fb82c3042502b60c79265030e458c296864b24e615042a3852d03aa3e741ea805b1172042405682a100261664192928c86d7063c030805d00b60dac88084150ec61dcc88791090a92243a20ac05d00c20dac0c79101030e434420a87da921f0f54225866108311f6e02e80611e9e0f54040808300b622cc886841b2212440c33287da882b0174030836b030e43447a7808300b614b4325910d22050dae066818f07aa018402d88b911660a74150841506d6106c333890f24ce1d7c937490f8ee61d8c94b436b8a8e0daa20ac05b03aa042401280230026033445c82a1053a22cc0c7818707aa001c040808300c2243c20d8415030a17ec3338445066a0b0c1098d5924c2499c935883723e135668b48d5924ea459400691f8a2d349e48b4800d23f935666ac915f106e451a6acc00b0f6647ca487c05b1166063c2a4818311771e1468e486985860cd242cc5e509de17040f240cd831e061c1ea81190102020c030805d00b64954927915b1ab2143c45992570ee60334325925b0a5a243a17dc63f00ae09b417d82148fa32f2443446498fa222ec2b84497801200043248354801b18bc00680010a1e0b5c1f1885906a912466d18c3d018a2f8a003c11900be01840318007092246c402f80612366017c030805b235e11143ef8665237243648db806100be016c45986c92369124608c806100c6125c93e849700c2018c02e910511720184031849724a6001c248927089d70f4c0f6805700591246030806300ba441415092830922178c9ba92810d9249fc22884f089230c2c02d806100c6017488281d50212008c0c28013015a0a8494183d31f3613ac93f849109f21b24948928089d70f4c228863509d60fec632c4f90b31002e16b800a8c93051447a88688017002c00086490ee6188c6325375892613ba248c4910b314a4631d849307f912462f2849109dd4a3e2828570892f001c08c806100ba016c24b928f1172441a947c8b922063d3c886c44507aa1f7c20a85fb0c0a151c2a084eb0b321214236801307f113ae2f2849109d5125e00381190106018402e8187031e125c9399255220e458c93281d505424a347ce83d50616016c08480ad0026008c0c2852d0a8e15242a092910b321d8c192c32522164a2c3649289088e22b2885c63b093a0ff2192c5050a360c9416d928e892f018402e805b1ab2125c881844500c2017402d88b30fbe4424332910d0d92442c86cc49309d9125e1ea830b00b607541508109015a22cc9b88013004606142a38541092e11143ef85fb07f212442cc4497a4f249d42cc86c90bca125c93b4d5987aa49447ca90ff088a075408480ad0fbe105400985fb0a8e15041fc83fb0b721662192c00900020c9247ac90710111f563ea88f498cb19c41018c5d97922362624c4450fbd287e321805707f1125e24b84ee921f199420d4007800e0c2c08c805f00c2243c8d9811900c2018c0c3818f24fa0464041806100ba016c883916324ca07540838023030a14b42a4864b0ec64a42487c007121e017c03082b72355243e0c3818f121e22e450f464b8a1e0024000864a864b05141928570985322dc5e4c9071061287e030806300ba4412487c3d50102020c030805d00b6003400088b31172434488091090a1e18843b980cd07c6443444286650f96106c45b88ef8a5a15c245cc1d5021922ce22588ad8cc2) (q (ReplayFast.packedGroup 6 0x1cbc40492408e5f1a1c36346c1908250ca341d2310cb2018c1e6942324321a0c0199151273214dca1e46838cb207ac03183cd01224dec3f487ef0fda241c43b88cb11a22264420840b286608941439403248a1cbc2fc86830d824904a1fc65d0d8d500e32c81eb044a0a1c1e69402a84748c432c80632862467c9fe865903d6018c1e6809126f61fa43f787ed120e21dc46588d111322104a198225062e0a1c92294038cbe50bc30686dd0bf21b0436392408e6b500c3574123a47a48fca1183d523ee01840919219012a1fa448388f1287e50dc3bc877b248a490c36f87910dfa14142868511244a1cd48a854378fd2241c4429436a87f1fa448388850eaa50dea1b88ad088e48941e5803707c6143c9439151248a0c74a1ec18b233d4a1e1e59286a86f01840f587e90fda241c46588851082089c2fa8657248a22b42239225250f00dc1f194010a1e50e492182f922a1048e030866107aa02543f487ed120e232c44288f1108221ac3b88123250e0c5418b919f248a1524a1e528783d60f5411383550be6195c922877524861e4416d86fd22a2141428692250e6b111c31a928682471cd403080950fd2241c44287ed119621043b8886b0246467ca1b8317248a1524a23543780c207ac1138a5106aa397432b82cf088e4914a1c92248247018404a87e9120e22143f688cb0ee21f9c482880d10d60c541aa82cf02451cd603080950fd2241c44287ed119621043b8886b03d619841858735044e0d548cf85f50cae0b3c922943f288250e4a1b545386160c54a2394518a92467aa27c19522a151362868511244a4a1c8a8544b90322092a24c251070d511e33083d508321d4c22386e5244a50ec9215445a44a510e2238416a7074e0c442544187aa060c20c4739837e057a39ac30b00be02543f487ef0fda1f9c483887711962414442890110d620341aa82cf024650fc92285390e7217cc39a543f8cc20f543a3943d8eea10649218447244a50ee01b94008247017ca1d9225079600dc1f183e1287214142878479248a454484b8539009a05bc09181bb02bd50ee2238b82a87300dc1f194010a0a490c31993a8a86f111c912543583d6195c18e8226a86707ac32c8226a86307ac18a9429844e50a441c54258cbe5092a17c3cd03d61964113840b061650b62968752a7334e6420554258cb207ac1e687e90fde1fb448388771196234444c8841081608942968287284a1d4aa15d23100c649149cc9420a85324143f38094a84f225ca078224a847508c91854258c1a1b7436385f90d0a4902a11d1f70cb207ac03180950fda232c4208225050e0adc9045421879a195429a840aa83f01540cd53bf83d64efaa0ec76d0ce1506e32783150ee623ec9be9406a8331b4c91f54178fce024aa0ac187233d099e1398267070d504e1e5819522a214dc287840b07c650464738890a81f232c420540d8b1e128aa05c27701c211bc2509225006e0f82a04c0110036187491f862104ee489425080e0a80f187433853fd80664ff2a02c273037e4edaa01c60d0e4550061e5862b27ff14341f148098ca2018c3f487ef120e21dc4048899272212dc87a81d5030a061c09191510a2200cc16d8144a7fb061c8a853fb8d861862946c3cd038a22543f584070126025407a93ed0e6243d22a9c3d508924a322a8c5510b1a154a9fcc4f90a9d4fde372863f0c314fd60c99150a7e7143c1f1534587a64d129f8c05f02de000c04953ef863a23ea9f6c0350062425a9f5c3cd081605b49f4d3cf11294f9e32a853b08154f969e0806327c7237404993e191961fb219dc66700ea106219cc33906f60cea9efc6330ef619f29eec0650142003a8dbc1e9236d23ee0f593d8907b20f43fcc8fb0ff14f6e0f58231044a4e2c04953d98c9e01ac11353d78dca1ddc3a953d587aa104a9e9c1eb024a0c54113816f27a320fc9e7c8e510210c2603c8416860b0c241ba8304a79b11449e5c6350ced4f262c293c7877e1eba9e2c74305f51ae60f6804f04191ad635c85fd0d694f0e1b987b0909723ac42553c18c9a19c29dfc839111e089407b9394a77b090c14a53bb8c8608529dcc5170b314ede05380dc8e4b1b9439253b187760cca990d3b126424ec497653218ed64c829dad36d00593b8626a84e509be3b8261dc0c518754ece43b88de840307a401d825904014ec63b9876925dd4ebe0538106a75b029c07053aba6da0e1c37682cca7531b94393424b8216092c0538282a74f0f4c2d885b307f921d61b8888110e9218e4818862a74b09f4142824b01bd4e8e05380dea74306ac0d280dea73f13ec378539d920e23c2398c0a70211192e3258730a73707bc125802ca7334dd404a537b80c64dea9cbc317044d4e5632c9391879a102297cc7690ee64be29c7c83311e72394479538d85860e1a9c5d3410fcd4e1e1bc8598a70b0244418c8312707241c3f4537da682235a9bdc3cd08124dde0489375911e24143f340cd803a0332948c4b116f54a3602583faa50f01541fd52838cba19e293ec1e92712081293cc3cb07c110161e68404a4df2414447526b8b16165c252526583d20802219c3cb0c4210cc1f051fd8d8e09241c3426984d20e1a8dcc6e70b3146de16b8623007e080a8d9c621086e19c2433c355107224144335169849202ac083510f8e421e7a886c4650b3e11f22ebc17d0bae) (ReplayFast.packedGroup 6 0x24c0178003006e00cc468922522a2467c1e9812b280a4ed2943c317062a514492248f1a1ea4efc48287e711e1233e32c83cd00c2024c3f788771132102c29b888b9172467a405c1d5233d1a160c7919e8d0322142878907116e15d224fc49f0102021440590970226482487a91f703d608c490c94130cc2519491286810616222c9228657056e0a8492086850cf1222e118921903d64a1c44588cb10820adc14382a10452194c920480b893e021404091f7046248649049413101650e2342c3cb0c6618c4921923f0dbe500434288cea87347dc922865728ca48941e581eb0d020c2c15b8287045220ec483888507c6143ca27468187960d841678195031e45448cf81250a1e1a02405c49f28265194912866123ee48241189219010a3e34943888911ca202c33c82b90c66490c286946306c20b3c0ca818f22a250e48cf546386560cb41335413893e021404094132461517e33c867f28a718d422d5413a3ee19641e68231243206540c79151233e049429b94130816489444a863511ca20440b7831d285a4912a22c12502dd50e60928144893f127c02f805d000e467c87a9439212d127e24f9231288a50ae33083d52855511624f92310126519491286610fd2241c4429401064a490a9fec6090c1600b224fc063093e49148fb9447233e4ff4a22412383d61fb446588410245511624f8063288a024aa23c3cd063a4f9ca19940fa81e225aa22d2450fde21dc44c9460a8730754398449f8cbe4e6424f5437910a241c3f48092a84b0f543188051088e1b0625083f8893f47dc3609231284a0f5432f8f8d005e00dc9f692250c6a111c20c83f90a7e151424f848d0b3150960309437284a4862a1bc06101261fa43f6890711962214420886b0ee2514c1aac06103d6197c11383550bea0b3ca1c9431a8c64892a15c037288950a629f8598a84b50dc04946c1a3ee018491f86c100c223c490c928d832a024c019915091e30184049800311a24ff48cf48d18cb2018418a853702de4fac40888e525191b063f6942511960c2c36048098066513a091c225050e042a04ad23d024617a42f5861b012a20243aa88d1248a1a0c90c877b248647dc3158061244a50a433088f0a853018433d844711e351d491848d1901251a404a48098c3623c4312809523ee08c490c9231248a01842f585e9284214d444b888f1196241447f87e710124914030831d28be467a404c75d0e6d189630d942c812b17bc2f585e911a21d54312924523ee018440492190ef650ac92183d50cc2025431587ef244a21dc2238901083214b4399480980c20c5ca14462591a21d5430d865f0eea490c3158001244a1fbc43b88bf0c4a48c422394468c4b23443bc921900021fb446588410bd2189491f8775248647dc03085ef044e0c2ca18919f044a1fbc43b88990cbe17b4205852d10114e5e39d86188c4b23442f785e90c4a490c3ba877b248a486400087ed119621048fb8061272d51860319420a8071ba41c348d191a2500ca3094438c3619e2468d23f0c4e48941e988d10cc2510a468d23111a2518632f942a91a3018c91f8625248600043f788771132508492286e50fde1fb443b88cb11322104a1791f6824748f409188d10c6251ac34192190ef6490c8fb806128c24894a3b92310cc251e6223867aa8ef51aca348683243247dc922865700c21dec92186df0eaa51d6a10853528e7225c46588ff0e6551c602f9460a8d7234431888f128d551be43b8900a8d72344a3592450c6201fc91880630caa4e6430491f704624864904867f08b6508444b888f1196241442087e728de0d84047802f00664fb48a884a102ae0ff2a37c1eb061608a4a36c287056d09a635786b30f2e09a2a35c631285b197c33c48d1a47e23441ea8661285a1d54a34924523ee08c490c877b24861b7c3c894450dfb00dc28694010dfa1f563ea888aa8d31de4a33c683243150b6468866128ca489401b91f700c219e4319942d248551963309463888e4f2aa30c037285b50049c1808e91e3198433c48d1a47e48c4468875500c61a0c90c87790ef6491492191f70caa508429a86df0f22224444b8907119623c447f86fd0e6e144418e943d22a12346918923f0d0648648fb942d0c0e17ec32e865f24821a14922865903d6018c1e694211122223c483890511a21f9c2fc808f0dbe00dc0199243244a4544a2bc51f05f21c9aa16c063285a4914a10888f120a1f9ca30542da3ee1964a2b8063285a518604780370cf2516631a9224a85b0f343f7887711325164a16840aa8af0c2c0319457233e0cbc9229421111e24143f3945f811e00cca2ec18b22a1515e03183cd0a6e515c205545b814e042aa2cc5ff0cf1515e4478895120a23943f38811011e5156001816ea89b008c0724683846247da091d23d024618c434194030eaa513490c877b248647dc03080950fd21fbc4838877110a22fc9ff544da8061d5431880010fd21fbc3f6890710ee232c44288bf108247dc0f5806127fe490c3ba942324894ffe3309447088e48941e5803727fd511e1ea841911de1414a26544183d60184a11c657272d025e34386b2800302540008096a80719849ccc6310cf11a0e091923d24620f3403191f703d61964341942b0cbe1de43ba9219248650c48cf80950fde1fb443b88cb113221042059433044a14b41858809850e)))) (q (q (ReplayFast.packedGroup 6 0x25420e8f8d0872489431a83fb07f216e4209853f0a8a1cf42cc84690c31104e34f83d5247a025420e841291c3107420b480ba032025491e880b0c6a10e4912480b8d3e48f43308095083a19da3adc23100c2195c3ad94048feb1a7c04a841d115a48f234fc095083a48f491883cd0fea016c4088755101640640398071233e47dc87a86590d3e48643bc877b248a490c20f8537063a1b7c91287370c6a23f44728895081a12dc920886d8cba19ea34fd2310fea202c80c91f70cb207ac03890f500e6467c02d83cd247a0c54436865d0cbe4904922828d096e14ec34f486da462025420e923d083e21ae91286350cf5219e47b867a9023025420e867f2479202e918842d01291fd69188095083a10b420f90190d0a489234fc229281e1032342c04b013919f631585130e0517c618b886727690d5648287f4865b4f4c9fa4171922e21b41b84095a47a025402d868500f601d403c91f7233e406487a81eb06aa0cb43aa87790ef64914921831d0cae14e436f873711fa24044728877107e1fac40a822902de05c400180f3011d0cb61aa807921ea01d480c807b233e47dc330805b2412519491285f1081e0cb4922831d0a7219e41e5861b093e513a196cf8d0cf217fc9ff875302260cac196909704ce0ae22f8c67d27be18c4921923f0ece1e442868edd1da216ec3cd4355a3ee07ac03a901900f6467c02d80110042006c90c8231062a48241aa880b0be217a42fa8657248a1dd4921819b1022088c41d8839120e241447088850fce024c01b93ed281648940dd80dd247e18d422383f904aa1e44237869e902301ec03a91f720324864118805b00f243d41aa919f0042202c32b9245062a194c9208f8d0e861e943d381db1a2a03f462c44138cc2104a405c315046207ac3308227107220fc48288e50fce204404993f1006e14b4912844708250d568fb92190462467c18a880b0bd2195c9229465244a00dc04987e90fda241c4658885108221ac3b88354901708c418a81eb0cc2089c41c89050fce024c01b94308d0b025491e880b03321a12a21c125250f143c02081448d0b48f4342809491ff0a6c1c34685a46247dc32c901910164a1c3aa87790ef6491492194610a6a1b7c44b88cb11fe1cdc18e8684a50f202c0c791f71016016c8cf92310cb20f3429b840b112a2394408819522a204940b7831d248a197ca2f47f9896e1fe4a0a480ba462202c8fb8659243201cc8cf8315079a016c94348938a6e224aa1cc631012d505632884b72721202e80c92192462016ca0a807702f206040bf91f70462202c92294390eaa1dd40c39243243208c48a880330a220b6c04987ef0fda21dc46588bf10d615d43e18356a873486480c823121ea202c922865f0ea61b94921876b030e490c32c921904624544182803305b6325c9ed80f301fa4deaa15c60d0d8d224e1e68892a8470e8c17f5415a33e406490c9231079a016c29b91f7112708c444953ff8c6a18cc91294712485224e32c889311170c54a194095a47a025480c941311154f2e1e593fe9117025480c923d0332063490c92311116467ca0a853700da115491293cb27e9505618a91f69117222c90c809d008e4544025922500da14dc8fb831527971dc49e5541387aa19842278416a80b4ed436f87478e6e51bc421452b8e8e0ce2293c5270b0e14aa9ffc50f008215c445b88bd120e232c44288ff07c617ac39b480b80de202a9e5c1250a1e05bc2b893bf902a21dc45f52878a6e102c44a88e5102205bc09293f492330f4c1fd4893a81e102a3fcc1010ff2224a47bc5fd0d8d23c61c082a491a34ebc87a48cf808a0272445c18d233d1a0e1bb82a48c4b11549e5449f8082143c09283e302de220c053c9051019025691e8095014e198424f861b0d0618943bd92430c5651e491248099232041a341d2190d061894053942b0cc20f5424f85ef0bd247dc03080930fda232c42093b5044e491494387750832490c223862b24491b0629c87368c4b127c053866128850bce2f785e9021f0c5411340a7821e1d549188063014e1de43bd924527fe490a053d2190d064864053923082470f4c02886c0821f043c8fb8231243248c40318123248a508429a8195031e22548a8919f11ca049418e881102dd048e312849e821f48c408792191012048a174c2f305d20e1a091c063093e17bc2f685e901261fa43f787ed0fce241c43b88cb120a1f2444c8841081647dc9df8227044a43d41438123013e003c0b2888a821f043c001803322a247dc4689414821f127c2f785e9021e47da405d421281e4ed2087c06301264f6c3f687e7050e232c4828841277e089c87a83151016043a24fc49f0eaa23c404288f70ef6490c040940524621de492291f70d0a195c29c831d119d50163bc92450ef6490c3aa93ffa84214d44478905116a15c4288944e91ef519c47848cf8dbe1cdc47c88f7120e241444288b5119d23c624f875527fe23c490c87790ef6491492186df280a48c4a1580930fd21fbc4838877110a22fc4675405a84214d432a9472a7ff01848fb48f1814e48c4a15849f01261fb4465884111e249148fb93b583d6508a478c7ef10ee22fc3f48907110a50ac3aa87752486233e9ff940128b1029e904806323ee1964053909727da044c9ed90f5050e233a053c65900c623c432c80631f1a029ca2d8123053a) (ReplayFast.packedGroup 6 0x8160f4820483fb07a40fe420383d2080a0dbc19f036d06e60cf81b88367067c0d943df87960f7a1f2c3cb07c922061a0936283a706840e941cf8342073a0e6c1a1039908a60f58228844707ac111440b879a102a112c1eb0449101e1e68406881b0f342064877886e43d2416c881105920864408820900b220440247d790ee1f5a3f7c8770fdd1f4e46587d2917b232c45e48139196204a44fc8eb113d2006475880090bb240c42e484592062112437c90d10dd1f3e48687ce913b243444e4871922e21c2094c9170251217e48b885e9183239447e47f1920e1fc23e3c9050f8d17e646985f88b0723242c14873918a160a438c8c10b0521be461858286e321cc1b8480790e20dc23e7c86f06e104a64038128801f1f3c00747c78f8e003a3e9c7d3001d1f5e3eb800ea47f1964037923189624e42912c66527a948660349414a41301bca19433b87aa0cea8fbc42d28c10c261ea83088c5307b49dd42018c5208028dbc06f2729467e2e993c28baf069c2eb48a987ae22a2880c5cf2201442e11c91b69ab30f4c6ac510387a6442a24bc3d3092d04de0d4813684a707bc129446d87ae11b20e1c1a5038508560f68214842707b4109420f83da083a108c1ed04210fde1e983f687fb0f4c1fe441987aa1062166c1f10599140e1ec8502841b07b410641db834e076a1fcc3d307f10fd61e983f48a7f199c29f4a1f877e440a46fc3d3143d231e2df9366912f47d4911864f05092056034806f21d51d8624a83f8812b13e42a54005800a063404a473382e600b2142c4370ec1089e32781eb0e66089a13fc27f06ee0a1204ac8150129223ea00937f0ae9210e0e281088fdb160c1b88897118d154e03581eb288a4f449ec432d886e223a04ac005233e47dc03587ed012a193c90c85530466107419683d5241200122a9d19f0fda0f54002809524321dcc8fb81eb0c9e08cc18a93d9108621dc45f88df236619c4912861b0892154c2828571241314b429c833b2489454603a87dea1eb0104447509780ea406633287de9f1b1a1c3574901a8224e42091c63b0245234615b9351057123361dd9354903f207c1b88897919a21ca442c8771085043e119810e8fdb00140c987ec907311ac25443e1807a03141f047ed8fda20560cc80048e6f0c7439b480d8baa146a3f6d151012a48c4326921923ee08cc3f6818d00091fb68cf853727a51f261e986c327ed1d8602091b326e6223a39bc16f0e6e51bc40a475b84661d849da8733a6fa19c2204c7cb11210fee9df816e800b001480c8095046a47da002d019012a110c80c91f700c250241fd9151287a0fec8a89019281247dc7c680950c9e48249f19225000a19c4a03861b0c3e48fc92193f127da024c3f688cb10824fbc92287770eb500161fd9151012a406420491f71f1a193c9f1922500aa07ac29688d911ae237448389051196221440688390fda08940498001050e001400193ed11a205b21fdd01908120fec8fb8f8d012a193c29688e10fde21dc46f89010ce217ac3e4919f0a921ccc92247c9a412406420483fb23ee3e3404a864f27c6489447087ef10ee237c338861b0a5a501c91f93f1212e07ac3f688cb1082089414385ed0fce241440687e9120e1f240198125001e05b49ee809f038a43d403c8106911f0f2c31093f287f75024204852d20320254334923108be0f3432680630816225c44788cb120a23743f38ed111c2490c8a8928d278246cc30d922507a601541fd528d91c2454404a87550ebe49143ad9225248300dc049441b838a0792204d409251a062c9469019081249148a893d7246201ec1ea80950836199492053f1812a09dc25093f10d654f5e031942126ea2382204d28d28125174a04928d065e3e3480c8095081248c433393d7248647dc30f864f00c219c420988e08813018c470840923ed4a368cf940923ee3e3480c805f28324a32a13d35f0791506604a864f0fde1fb443b88cb11be210433893ef0c3e4914921809523ee193c3f787ed10ee232c44c884111f60c2c9eb8667246221ae1e6886aa81350240c39418a7c700dc9f191b2a83340648fb8061012a193c90c920922a200cca3693daa81746e42cc81330a05502680c9219012a48248cf805f23ee043ca0d8839247e24143f3809327da501613b82b8a7ff04bc2cc53b98a3a4ee29f8c68724831b34920440983d6025432683cd0fde1fb443b88cb1132237c4208409280e089491f828727e10f8e1e583e2a47b07ac113410f83d6193c08748d1a47a071407988d0a7eb07aca0a828d284d4fc635f92412767198c39753578226024291ed2092032025400d9409281650627c6c76d01293b4630f876927812386019809290d714dc205481180f21f823adc6e50c7e515a34fc6890b3109ae135838688274ecc3f740958d3e025420e923d0cc20f543ad8413247a20443bd92430ef2491436f91f70cae1d540358539063a1cdc4808877102a51148a8886b032e4062435d23d0d3e198404a841d087221aa405c54528511fd61ea88e08eb74d5c8cf453f87aa01ec2a48418882f01ac9e944138d3e48f43308095083a0f542098075082d104e8fb92190d3e0f5404a841d247a406403082310fea004403d919f062a104c92286570a7210e43ad93d3244a490c8a8863507f7147c1fd44138fea007c008880b203248f434f866107aa)) (q (ReplayFast.packedGroup 6 0x10740c680a50326486c8d0831522a603e609280410a1e4fbc1e5806703d622dc45a88e70f96029c9a083e302d617a407c8228814b0014051841d05e6112468c818d00ce07ac119819323323e0c7c383cb2296049402088770a1e220c44487c708ce1fcc05280a12886050c2ba8571072a168c0db85dd0a623b5643888168d031a0443b4d19a44e08cc90a42f383320bca2efd19b062a4852179c0a300ce07ac224841d000a177c0c68d190db2486c91391a107960c540c99153024a01042878ed504460bcc07693d107c53b5641d883f0f964f3c075816a9a332c7436c921b23420c543a18b108bbf019c224841d0bbe4884925922f0c9e089c14293db031245622efc449083a06342ef8339063a14e468c4ebf8ee243ba72cc5b10a4538762d984a2844f18843b982269b8b00f49b34a918c560f8a547c53924250cf61b9833c912f012c3d4c63507f105b632786592465028ea04816d031a028c86e90f30a6e01b40c98199219e43bc87583150cb251149f4840a8eb70c54a2240a3831a05b4a0480a30326066444b80050eb6028c002818d02da50240c98199112e12c489d9199232a48fc44888e711ca21b48d28d2f051a1ea41a38e8491cb18d4319919b234e0104a004897800a467490b91f5062a225c4369237051a503c3d4ce551bbe0eec3d44897a42e453c31a86332446149c1828e1d2471123629a91a881470664a04816d014606340c9848d21ba433c87790f721d6504487944cb8a6e105a246c005091a46643ad9216891b123444b84b12466453c8fa82330995225e76288970a6e47d244bc065062a225c119923322a648fc29b8895279e511244bc31526fa48cc8a784cb8ee623949dd8896891b467489d91a1232a1dcc119864f247e0a14937919b11ae048ca0391a282db00140b68005091a4fec03a90f5272912360518123008a06340029409221a18d448c83f90b72123427184ca950b37bc0b48dc48f532a1415645158b1a179a265c00503324fac0c98515060a14942c685e70f52132c2588b51229e0b6c91c47a9972615745ca45158a2a4fb42e993f5221a18d4436910d27ce197c46587750dca1ea43488753150b0e041994901859204da188d3372405028e051818d000a05b4188907321e2437423a890121e614dc75f8193219e143c5488ecc920301d487a8e5921ed0c4600280a302da063418893f70326240403280050eb6488c84a914f079600f40508475024a143c1ef88830f8e2a145478a918b72148c2c984a4920342048ce811525210c4600280a302da063418889010332064c3ad922324664254a0c914f242e00f49b3850f0ee622243f984d10ae9240684091a1233a466c32684b100d200f448093668eb712c429b8ec4893f14dc29c923a86230014051816d031a0cec0c981990672177c032875b093e0454849909121360c44846475ba49647e418e9428893f1d6c90a914b244247c41e58621063a127a3adc75b23e6451c90083cb0c420c6424fc539093d1d6e18a8b588bbf46848cc919b2352465431080670eb50c46310875a82db491403a90f52785028e0c6941521ba41cc9ee8005014643dc31a93f721e614dc762886d21f1028e86e8f491e9a012c72c90f3079a01b429b864d1522102c4488895279e1fcc76a85dd0bbe064c0cc90cf21de049401c94450ee605b43e583110ae2028c0e885098a1220b42c14ed58ae615b43b4850521f5396686e833b21fa43ac18e85390ebe396476a835d067150569ee818d000a506c25894151d89506ea0d863527ee4f740029095022a2dec436940ea85314e472c541ba8124f740c68005033250a40f0942f0962506aa17d19d2466425490b81150ee62bec5bf8b8302d214e45ac8743247550a6a0493dd031a0014a0d84b1212a04542688b80a8373b14a0c9415a82a14dc8405419a12a505608a8b7aa82308cc18a85370aa517b60f58315021e08cc113883b0bda1f2aa07c4b3096248daa05c51f2689502603a87dca7df17842ba53dd800a4f749f793f727f7109487953f780ea43d29f7c68500ea4f7431a818d10da00149fb8115032606649f793e70cbe1dd431253f7884a42529f3d3e7084a48dc91d84b30a722e4a9fac951099625729f9c5d903b54fc62e985e6a7df4fac1828425212a453c91b9239022a12cc16d8b4aa7db10949f153eb884a485a9f3c42523394f7600293dd00ea44329f2c46b015d4f8e7c58598801f4f3c00753dd800a1f7488653db862a0c5c8d453d98fa621029ebc47524f14f4e318867aa7a31f1c44153c3887a10c491353bf8152123445453bb824648d29cac43d21ed4df68db940f24114d9e23a84329c3b143c16d8e1ca6c74d8c8db50fb923218fc87d50f9896212bc87c483d820220f4112536391324d564428224a66f482c946c23323dd491621884252445490e233800ea21b10f42129232a1eb198420c4ed180de50ba134c63904d1245e9ae940a921b198c9fd47c98cc61f22483c06d27d51bf621c86fc920b01849ed4903885e4f9247ec399266d0f861e583e08eb7193c3ad48eb8ca24fd2449c06f11252396119941a8ec30f4c3b048d388563b42179c06b05e5232e1e993f6919301bca2348c5879a4f9a445c06f1115020e0f4808291871314886415d8b7205720dac19f0369072e0d081ca83a306840e847938f121e4a0ffc1e903fd) (q (ReplayFast.packedGroup 6 0x41c408980a1266e19841139071006218dc1088255019611bc9ed930d08ea4c8c225867aa7b7111c1fc539da7764e7499453bb844e4eec83853cb844e41c491d9139273a4f0e99493bb846a4a629cec22720e23fa496a9299045a08c492692f70c6e084c108826d04ca0b9c1c3829d056d48ee018811324754e563288063006212bc08c9367a46e4e42922c22720e2491499bd24d251f08b494c5159844e41c420e84290846456291dc05d247549161139071253208d496a9329248709bc8d1523ba43248de9ba808ea45f01ac18a923ca4430124900c641042531760218421040631749e051a98b0a153a8d3c5fb0fbd46960bb8136a34718dc1085199808618bc3e882d7111a1f6410147d18a1e0f8a1abc7d106ad089e11392d4a2b34c8c98691578c6a1d828a7c537084a102a87ac6430425089e11392988bdb115c33d400f824a003c0b7440d84de0842113c18d044e4ca48f6840d2636132e03a9412881b064c8c9840d099644e4033865910d614dc44a93cf288a0c5487a4227881a064c8c984cb0c9e17b4119822f25ee49347ce8049265e1da42888227263606448f6914b90d614dc324c649112917de09280a100721022113c075013a11241134409879a102443545ed8c9e1034265913900ce064c8c9914b249a01242fb92f70ee60a149868643042209bc86680a1007206348f681250bd917de26591390326464c206914b249a0124327806703d63e7499787690a22187c1428671261a2364321939d0422084c13782cf219a1c0c05080390bee1f2c092819123d9452e3278067007e188c342808304aa507446b90fda682089414382ae8d0b193c5e488d92839103620e840d265210ac21b931b261a01d4342440d883a132c89c806703d6064c8c9840d261a107c98d80750cc2027433d8049008a18cc92690cd265e0b7405090fd228f01041e581252486510a206d14726461074265913900ce07ac0c99193009618d489d876110da19ec03a8073219a4cb4323931b23da028401c83cd096e049429b87d7113210328a3c41d087a1094994931b221b01d445644cb80e2132c886930d22764ca40cc914b25ed443687a84cb228e49348869329229708cc94c510d8092452c20e844f08ae18dc94c931b2646084432c826f219a11d4886819323254436848910d1105452e2658071013a0124926819925ee451e1159298a1f7119c41944cb80e2064c8c984cb265244ec986804121f60124926862f03324bdc16b82031066119ca2190fca1f701c404e841d21f544ee02584550139132e87a913b0326464c3b98285261a01c4025809d08924c6c2659298a1f701c487d932925320274227931b099719640cc818d03264bdc8f684cb232544ee3279298a1f743ec36c9322a1f743ec98d8071089a027287dc64d21f64436937886b21fb06348f650fb8c42220c46b88772782464c3b9819725ed43e623a8b16844f4c3487c913900ce193c0cc92f70ee6089c1428315232606248f650f9846643d60cc92f6a1e7193c11a8224a1df1fa43f38bc92682080c9328225247a0e4c16a8243076a1f3c4308322895b018411a88e0894f129c2c484aca13714dc32a8319213542460209090a1bb2e8c5d385571739123629b848c90d701b443550cf8e0e186284dc7632795425629b9198a11b212c4034ebf8d9e483a483c2c305fd239612886188bbf1c6c38c83fc893f147c1fe44078c0a1aba07cc49f2339029632e93988147029405181991d7d028e05280a3083a001407c844f08aa177c8fa91f3096201a40c691950a6e101c448889511ea4f3c0cc819323e2451ca2183452889205629b91948bbf03e40528067014610740028815096248fc448889511ce4f3c3f980a308aa10740cc818d0326177c4838755000a2394272856d0a1a143c8a591570ec618cca169158920f1d545c988e58a6e123489d865f11ca19e240ac0a3089e1dc40cc921681d719641e6806703d6049402087cb01d6241a07cc0a503321db43b8921a814b028c20e80a5089e115407c90eb21e643c440a8659031a437429b840b112a1fcc0c985710a1e433a7a4c57526fe0f7a07cc0a3014a1154227841d000a03e48fa91f3096201a40c691950a6e101c44a87f3032615c4287914681f3028c052841d000a03e4846818d032648fc44a87f3212a14dc7a45095a276143c9f750918a1e0f7a846c0a3083a001491f8895279e019c22a85df833206340c985df2336453429b9444a10318cc3adc65f0bbb1dd433c40f981460294227845524461074002818d233a06640c99217229e0c5407c416d877e0e1a052c0a5014610743ad90eb21ee43cc0b68815031a437429b840b1132221408785dca0e71fcc44a42f3a84214d4179475b8146029422c804b083a00143ad91f923ea12c4034864d272222543f986d523f618ec0c691950a6e41cc08a908d09424a3c1fe50739a3247d23adc1990eb53e1e2da879a9f072104114475b814a028c20e80051e9a486c919923f112a4f3c033818d032646848a985370eb53d3636c80049e9317842b94d198a6e2e4a179c8950fe615ca052c0a523f2028c22491f3000a10741798193228d0bce2f08680814b028c22480a521ee43c417985dd833243ba298c6650fc10bce327823323660a1446b90cf2682062486e814380d6043a052c199014611241798d19000a) (ReplayFast.packedGroup 6 0x1fc45e4934111ba442c879810f247a49341438289051647b418682b504aa09bc86680a1022603240d7880711d21fd498d876f12051fd6056866500f61fd43b98670a1fb023499192d52326089c83880fb25ee4a641188033227243f43f39341056e0a1c9fa50fd844e41c402e90fd0126044c20e915721994fd694c822720e208c489c805d044a088c32c8315263647b42258b14811b089c838843f01f64bdc94c822720e208c48c980332272017408b808d0fce1fa49fa9329015a197493788e7247e4c6c3e8930d286318d4a3c53f5844e41c48c98033253203ec97b82312272017408b808d0fce4d0487993dda8da4b5207dc22720e2464c07d932925aa4a6422184ad227201743f3934128da43ca9e1c61b0c46187c926932f00ae4fea8dbc64327e903ee94c822720e24f74926822d006644e402e80fb2786024a07dd3c3015a1f9c93793410fd2239c94c822720e24f74926822d0cba0cfc01981eb227201747f38feb28624c6c1e68659247e46dc1129323050e03ec36387cb0bfa04948ac90ef0c5e4c32a18c22720e200cca19861b0c6a50c2a19c0ad0cba4a0c33d877b088e4cbca00930ca7bb02b432e822720e200cc89c805d0c6e4b549ee92830eaa1dec99785112866023c3f487eb11ce1fcca008575261a17848ac9322a867089c8388113219a09bc15c54318fa24c32a17c053248950a61c3941b8dd20b32918c22720e2017420e844724624c6a39cc04d0e715066029864105fa084aa0bc05107ed5056113800120e15046321805707f9094e347825282db0b0c0b6412f825e140aa07c60d0bfa1c9a9abc03100ba4d5aa03c00700014fee17b8212a7eb015c48c535b844e110c838532d890a166287dd0fb0405126624c935a815b4cb405686cd26514eb6317927924ca11bc12a93aca7df18d422893e8a7db0154a0553e980a21d829f3c4f5273b120444f8872a51f1f9c04652458c6e490e17a8212815b02b496a509185b2424287ec227011a41c258ac07b11590ca63179278849719849ce416b8ca600c40898328815b089c83880ad219a092c991811902d610fc9218b14a12318b4101424b844e41c4848822720e202b4866803127da05ac996824b261a18d48ac86470cc24c6c94c88eb248a44e21f0c7bb1a69092e1139071015a433401893ed02d650dc12542738fde024a125c273249a18bc921822720e202b4866803127da05aca00824b265e1fa43198bc90cf6499433083e121fa4c6a921c273249a490c9479322a48710741139071015a433401893ed02d64cb408c80910fd2239c9dd924326194eee31793d6a51f10749474273844e41c405690cd00624fb40b5932d27ce09cc323866126364a64475913927da089c922907084e718dc33d827326464f9c947c22720e202b4866803127da05ac996844b2636194487e811322724a64922d417268249bc112886b050e22e48f650fda65a19441139071015a433401893ed02d602449bd87e726824a6435f822484e743f4986822720e202b4866816b098609ca87ed3e70c6e02b4866816b265a089c83890fd22b24c8c08c8b152487111c98d922f8ca248ba8acc4510cf543f631b805704264f9c87e826d015a43349f6816b265a089c83886470cc24c6c94c88eb227248bc991845111be24642dc9158a45f00c408c84af26f5456633f871b06be491403b81d522b2055c181515985860b14176933f03091a462348690a1fb4a6431b821100ae4cb4329930d015a43349f6816b049643f43f34273894e046487c424b844e41c40188093011a1074211811326364a3c89c40ad844e41c4056802f006a490c92640ada7764fb40b5932d044e41c494c8653015a1f9c049841d22b24c6c33083090cf644e431b828d249a4fa411240ada65a194c05692f727da05ac9a0922f044a47b4143828d056644e4137827300ee092a9f6c22720e2018494c53c3844e41c4848d3dd08724242056c19523260ae49e1826f249a09541139071006605ac05681250ef64cbc316851105ba499487dd0fb028902b6113907100be4eec0b5932d015a19fc98d841d0ca2024c9f5d37510d54fa61139071006a21049f08093083a455e21c930d00a2455a8acc22720e24564211805126194eee99186d126594d8e0ea80770e614cde1439362a51f01e44565245a5ee47b419c8d11862a344291dc227087e41c2848c6352619210e3298061022e0ca61468091271608920b5d32d044e41c492293bb26524a3c0b590cd009e4cda14ec439261905ae96a93bb265200bc0088013044e41c494c822d0ca608c492692f700ae014c986919321224c6c0b5929921224c6c329822720e2018491d808f22721fa43f388e726825004997877b05ee042c143822906160d820b5c22720e208b492680532326015c986863704624bdc030802f002200540098fe9022644e415b82b9050e0a74124820704da0e1c9f48607059a0c2c194822923da20fc09293cf108605aa9f4c6790ef64cbca00888324de21ac9e1c18f23d9424611390710cc2424408c8113264644e49cec44b06114246113907100c2023c3f488e711664c8c23a9090a48b4cb41139071248a43349ce93c3251f4a3c92693e78c6e4f7620e822720e210b498d93cb8cc219ea947c227251e41c29cec22720e200c49e5931b273a44e402e8113011e1fa43f893c3044e))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c2558f391f6a11e423b8379070a0a0402c80531ec60f6c2c585951b3901662c5859707b612ac79c8fb508f211dc1bc83850502363402c81951e3e3e0423c8fa9046e33c2a5ec8ad1f5d36367c080471ec6363416b81991f5136361bc838329792f765948bdd01863632a60d3711eb952fe16792868003107400054bd9aca066417f4d9d8a46143c6ce4f899f12015c0258f1a9f133c8c0248f88941b017ca22498b8356069c088494f82223d4223bc379070a0a042cb81a90b1606ac7da8f39129e3e0412c8477095212ac1e9802d1f2a182c30189dd045e45647d944779f0209640d481ab297a11dc23c8fb11f5a0f4c01686031f2a0fe42298f1f045a27724a7cf391f6a0de41c282810b2e06a40d2858b035607b4275802d09563eb423c8a0d131603044a754bd835206ac5058a0d0059443e2dd83a3221d192629a8649284152ee17b820ea973031c0db54b187b20f542a644c5898a167c06381b725aa52c2a5bc63b0c72148243ec86310f952d63468598a96707bc15254b18b3e519aa57c70f0e3e1862a56c6070bf61c9aa55c46108b619843f054a98b465282a53c08b0241529631f93ed1232528e06b81c284c7164c2c7854e84bf098c1b2825ea9430e6406081b6a93f13c4253549da53610e481a549b8b7a1c4ca4cc3a90f3d51a62e19468a92f053c1825495871a51aaa49d01d248e08d48fd549187860aae3a085d50f5d0aa6155837d0551523e27a8870a91b0544291548b8ba652261e187b0a90f213c14754858c820842a41c6fb05c552062c3854ea8ff2174170547d8c7a084297bc29525ee12faa3dc6eb0a0551e63768fea908f05c4423825ca8ef51bc14a54758c7a083aa39c7430f5d51c635f8294a8df20ac42a546d8c8218f43d1546b84860982a34c3a90f41519e2328480a8c71c543cf54618c72025aa2fc7d30bf1517634386390d5d50562da83a70ba60efc3d087af0f621a8ca0a545b85860c0aa2cc713288d515e2c784a8a8a318ec48c544f8b2612a2a23c3a7287b16d43cf543788ca11eaa19c1570a4950ae4318826a82b198c868540b89fa04daa03c22d24ad4fde2e780fd03a54fd60a78302a7bb13e42a653db842e0c829e1c465097d4e0646a84bea6eb199c9ea535b870209f2997c4f90a414ca62be8480a6470af40b8531ba5aa11f2986c14103714bde42b88aaa5ab227c40e52998cce4542926c46d0b31491645884baa47718dc107523780f61f72882c0c501e607448829231900220a28f6c061085a196404993750815464e28785750fe6010444487d0a2af143c020938107c544e631b8049042143f622793f6a19b18cc31a930a838301340af81a503821662838c65904493fae09682cc901301dc40447f58c4600d43f487e717924d04041820321e60e4c12187f4952320d49f08807a80e024a3fac64f00c243cc91e82bd076a0a5442988068ecb0f142ec87ae8d0b174c3d7451d80f240621b5c65d06d50cb601988e127060cb228bc77b0cf1089e2898a90821f1d9448140ad897e22c4439408d811a02b496a82a1056d0236113907125320234087822d0a3a014c926410f811a0654087429d8c9e1dcc8d9410fa5ee0a7411390712272017428b930d006e043c04887e726824a6434291ed062a4f741114685830e0232087c10f2272089c838829d0a2e4c3401b808d253201740ca818703c2024c97b91ed06721f9c18a9341044603dc0798c9e821f089c8389139022e4c8c046829d0a2e4c3401b929900ba024c3f39341032a061c97b91ed1126043c98d9329089613c214ec22720e20a7428bc08d00aa147428b45718c4600d4327805d0fd21f9c5e493410106080c879923d057a0e4c144828b02e2211c130451d811a4a641139071045a08c411a924d25ee491499445178a2e433489c822720e215c499493ef2646045c91d851c8ae3145c866808d2532089c8389139088615c428e811725aa4c8c0dd849501c60954137924d006a1a14041451d8a3a50522b8c517219a023402a861b0c46187c926932f05fa085413792d48a3b4a641139071227201743f393410ae24ca4327851d247a4f0c3fa92f68ae31fac3f987e724de145c866808d00aa4a6489c80ad0cba18d49f79323247648fc98d844728162464997850527aa14b43b385708a3b4f8446e9299044e41c432784432839145e0468055253244e411390710a2e4ca411a864f0a3a502c997861f08861da49ab84130ce1147694c822720e2145c994864f227208d420e93570fce4d0402e923d0fea147497b4fe78c0e50aa3fad299011a0c540c391ec8a3b4a6411390712272145c994864f046a4d5c9f088dd2786507228bd139044e41c408980312532017428b931b0cb210b428e8451264648dc918451d8c6a21b405645178c6a0234056865d00aa111c48c85170a3a163c45693d500f6153a28ec08d0c6a015422389190a3a4f6c056865d01623fa425493b927aa174427847f1806610e43e8430d8c82083a07dc64300ae0842064c04f0421023604685e92326089c83880fb25ee4a6401992d5019251b448241fd85ae07f2064c08d0c3602b420e935b10da4ca2046d193044e41c407d92f7253208c4019913900ba43f4994808d0886024a046d29921fa4ca4327808d25aa464c113907101f64bdc11880332272017405686bb1fce3fac3f487e727c2) (ReplayFast.packedGroup 6 0x4f5c36c8fdea99b162c2ca80570c8650449fd821329970bd429253d78cca1de4a1886791fa2186c9eb54c99f4200c402e94cb087e4d5c3f487e711ce49bc91f8fd7299a4d0491e830b299153362f4864f0cae3f7c7f4853f088e4f5c7e854c98fce49bc02e81a9034e48fc7eb807b030a152404693b5299120f61468653096620f2a65cfa1046253260c78fc6a98f197433d8355883a023a0b1c59106fe0a347f192830ef21eba07fc1eb06aa4d04112822301fe17d40b187c6a98b08bc7c854c39f4208d47ef54bf80e24dc2a5ec2a7021950fe2c8837f0f6150867d884af1f5d3f6625984b11fb150766d18af0a82706949fec1a703c94f7e7ca82351f654f36332872ea6ef12dc6f753438e82152a8f6c53723d94a463bc942c99a3196420b440980b20e142c8837f0b2a3ce42048f5102263c7c03980751ee20a947d7854d0a6e06644494c85990a03dc66848939f2a3dc41bf8383034e3ea41998315194603cc6e3440980b600440d285910b2a01c403c80771e3e3ebc7ca8f71023200c40f586591f624a442a6842d0a6e224c6168fa90166065420481251ec54a46018841d0cb221ac29b8893112247b47d488f5046a08b40ca8fb31f023d8c31b845104260494a5f8fac9f973f2c21b92909f973f2c2158fcea523107c7ea44778c76012c2298476a33314dc563515781ea3cc279ac687287d30de0d481ab07a6012c0164b2996f22ba40638b2896432b7c58b80c71615253e1c2837f129d2a4e0f680490059279e38386f093171c1c3cf494f854e262a48ed3430449235e01a80311e69201e031937723ed1bf621c842d1f950bf60638b20812f18ec24980968223018c20540b785fa057a02ccf3902223ecc05b8fa900b23c7c018823d0886201c9f088dd0ee61bf47d6829d1f291bf60d481ab09d63e0431186710c9e3e5202cc1111f6602dc7d487731e7201641c28379129e2a4c0f6827b1f023e5401d86230472193c48e89e70ce2277446c88d7018e239c37e92791f5e11247d64a9382223ecc05b8fa900b2253c5498773035206ac01683d307aa3eb47d78621032606347b18f710a6e455a549c04b0092011c7d68f811ec608e48cc494f886e30dc948491d834a07b44b9822f1f01079e1e983d508b902de9e681111f6601644a79291031e3dc40d481ab0332065478f8f6300be049405b802d07a60f547d7845d0a6e2a4a05bcf391e3e00c47d9838506f206940f681e704f63e047ca822f095a25cc4ee891d016d4f3679c81111f6601644a79291031e3dc41c281a906f206942c881ab296200b40f681e704f63e047ca803b045e01ac0cc81951e3e3d8c403897313ba247409280b78fd202dc3e5494f82223ecc4a78f94a523107421b843d1b3b3eb47d88d8d8c7611da4a7c94f088610dc78f8c3780963eb24a7cd8d0c9e253c79c941d005e236446e88e727c230dc4038f1e9b1b08bc11a8f8100923c7a61bc04b008e3eb443b8f62929f18843118fad00ae3e0223bc49307f1044679c85970352162c0d5811108ee00b41e98fad129e3ec425284751f6216442c585e70bc22a924a7cf39035606a40888477005a0fac02c8631129d2e263bc86789523018c11b8092929f19ec33c83d51f5e115c78f806307a63eb420f803d0356069c36e808f022604247a847f98462024a312c7130f3d11de23b8f1f0c4a504c7d7462582220fac02c86310c4a107433d462588ee3c7c79c81ed1f0200ec7ca8379070a09ec08883eb00b218c437e88830ff208ac7d486251f5a4eeca008fb11f72115c9ef462587d6162c2ca862508aa1dec48c81970a491fe62cb81a50b1627744b989e7018e115422b84a513d11bf67ca806f0cb207b47c081a9034e4d04937886b2842102c7b88fbb0a5a0614197830b1f5208ac90444779e7207b47c08f9506f20e1413d81a5045a27744b980c112510fae0d481ab27f9044602c8f390032005c1f58a9102223c7c7d6843908ed1b7621c87e90fce239c937943b23ee3ee43ba8fba88ef18c42c8837f08ee19ec33c844b1f5e4dc40318f510142044c36e868721be186236ecf511f6e1fe41468f9488ef0e141bf865d0cc23edc7ca82a71f5e018423b898b1ea2028414687f882230fac7d68a911e3e005c00c80590c6249ac088894f0d0e029430c86af0eaa1b743c787071f7218ac37e494f9f6e1b447d8411195220fac33081111f5e116c4a74111870a0dfc0d581a70cba0a9c0884a9180b20fac7d68049008e3d8c1bc838504f63ce40d2858b0b2a143c2918a911f6249ac23a8d8d186e03045c44a918c6216442ca84570cf6198432f8faf1f76152c20f85351d990fae02c8f39070a0de402b804b04f63e0478f94bd07d5253e7d88f1f08523ce408c92911ea111de0d581a70226253a1f5c04b1e3e00bc1f584770cc2197c7ca8faf1f7614d48f643eb80963c7c318841d07d611442238fb11f5e4e5404b8fb688ef012c78f80550b16165423b8493279a125c35a87130a4911de7d88119087e3ec42c8858b0bc2179c5c0405988ee3ed479c80591f5a012c78f8a91083a10b42218d9c9523012c78f80571f0200bca5e8a91040152f61168f9480b33ce47da8477005e165c0d2858b0b2a0f6c31384790956016412c8f810092014c78f8f630a4610e43f8850f111a30dc3f780c1011e01847ca4d9da97a3eca02cc58b0b2e)) (q (ReplayFast.packedGroup 6 0x1dd4768427381960f6c1bc858b0b2a06543d08f6b0a46143c74387bb1da504060b080cb06fe0e0c7e3833304623442065c0cb08723caa065c03b00ea107c7eb403b81963f7c01d8fd1086e09cc7a180cb1fbe00ec7e8810126e23d740508621007a0f2c2c5859709560e141bc81a507e63cac0898b2915d2250c1418053040e3dac5a3814102760f8c02e93d087e7040401d8fd10b16165c13984ab1e860e141bc81a50b2a011c02485231ed60a0c2878c2b1d7a031c6c84101a6e200ec7e882731e86032c7ef838503520de40d58f5d086a108421d8fd71e560f5480c802d02020a0c1f9443584e63d0c0d481ab128a044c04e8f2a807709cc7a180cb1fbe0e140d48379034a06ac1e984eb050600ec016937107e640647eb842b128a26140608a0887e73d747d08385034a0dfc7f182ad051a24c44bb80c113fd00ee1398f43035606a42758f9101963f7c0d2804b00aa3cac7b5823b086a0fcc9b88f5d0886017408980a1007607a49ab894715d22df43f4813d0f9510d60258f2b070a09cc1bc81ab035213ac1418f4301963f7c0d293711eba044c2218b28884f2c8c0638b4884e7032c7ef82731fae40643668fe284e7032c7ef80b91fba0acc7e88621034a06ac7da8427086a11bc13980dd04aa09bc7c88043065222343ec92650476233c7954273884e02e47ee82b31fa218840178045009e49e47958f91111a018c11d8272886b109c05c8fdd05663f440d281ab01be0114027804d1e563e447b5806304760cb2159c0510565109e05c8fdd085e10847958fd1008a0ace24a93a082c70e141bc81a50356037c071804f04f9032e05c8fdd056622cc7eb81ab034e058c0658fd10c6a456432e8fe3096e04247ae40cb81723f742cb858b07b6032a0b1c0b91fba0acc0b18f2b11663f5c2c8837f0b1616549f78fd108464dc47ae84b71fc6197433f867b0c6618dc3d78fe51f2214843bc850d1f8e08dc69842b39f6a02e47ee81631e5622cc7eb81a903564dc427682b327de3f442118a89151a00b406c82b88567165c1c281a906f20dfc2c581ab095613ac31a91590506197415682b282c7165c2c588cf2276032e25584ec817312bc0b18f5d01723f5c2588435070a0dfc7d080cb1fbe18d44368fe3055a0a342128dde81973e8425781631eba02e47eb84b101963e44213822f1a5d12be0b18f5d01723f5c2588591095e10d40658f910b2a11547ef8571186e01cc7d08f790a9a08bc29b8d3e8ae310740b18f5d01723f5c2588069095e10d422a8fdf0c9a4e4444c888501963e440d3895113863e84079822f044902e621a80b91e860144257844900ea0fac3ef44af9e5610fc21a80b90fea3e8479584af02c63d7402e811701963e4401a8f15033a024442185711fc63f7c33294308feb058c7ae8f2b00ba045c0658f91006a3f5c258842926ce1f1632c8fa08d9f011406f44af819611063678f90886b130c2c5859709463f440b18f5d01963e4405c8f4308824e8412a80451e56045c21a805d095e1b3e1168fa0895f18bc021938524c9058e0658f9101723d0c26185970b1606ac0d38fb508820954257807902c6041c7e884a3050e0a84021862f27423f8c7d080450ca63cac1168061123a4992257c0cb1f224dc40388f2b1f4208b47da81a7095e12ce150810c895f3f5c32c806f26e201c47958429034e3f8c25793370219058e05c8f4300a23ed40d581a700f2041c1f582a11fc650c40b144418b2e06942c581ab01c6037402884a2819702e47a1804f034a06ac7da826f01b902e64048fa109663cac0308441006204640658f5d017208c4a618fc70c6e1b3c03c80771fae3de404793950fce3f8c937865d118a19e43bc8fe88d9f032ca6040b9888212cc795811901963d7426185970b1602c425481a9035602e427590f91fa102e6018806101221f9c93793410fd207ac2cb858b016212a40d281a700f201dc7eb8f79079a1964904840b02d2059462f8bad01721f2a220c4b31e5600c408c80cb1e2a06747c887c51fbe110411d8fa100c21b3c3fa80908f8b3e847c887c51fa220241c280b106f20a0c2598f2b045a1fda404c4b3087e3caa3fbc4b31e560184018811901963d7426185970b1602c425481a501221f9c9a0926f1652069c2238fd70cb248248a7840b044a0c2c7bc852d050e20223e2c4b31e5600c408c8435277622343f78fa100c208b404844b3819652fc7ae4101835206ac54940cb8986165c2c580b1095206a40d580a1022a04047958fa10fee12cc2588fe31fae0f543328075107a1f7c7e8844f007a11d47ef8dc5110e1f14065825511f6252c01648fb834a0124a628b20907b01d40258c370892180c1fc47f782023cac08a85910b2a1fdc03a80731fae3de42a68d188fef040479581150986165c2c580b109521fdc7e88475170d1fde058838503520de40d281ab186e13ac4c68a9b0506031c50741638d9e3f7a080c03100ba045405084c30b2e162c05884a91f4207aca648f79107a08c4a61822d1f8e3e44a1786371ed6058c09288fb0f961fa43fb94c7020212cc7f148fb879653347e8483d887e4d5c9c580a1022a01747d0883d1fc653247bc80310986165c2c580b109520dfc1c193570fd21f9c473926f247e3f5c33294cf247a23ec32b8fdf011a4f5c19994311a2611d47e854cf80620c5418e8fc7011a) (q (ReplayFast.packedGroup 6 0x115c2268fdf1fae193402382391f8e06447bc886b1122239c3e881971ed5011e00780b91fba02dc795844d1fae115c7ef864d00763f440478f910c5e1074023888311ce49bc46c886b27823de43b981911f8d011e00780b91fba02dc795844d1fae115c7ef803b1fa2023c7c8862f008610740d481a507c61f442828f6b008e057c0cb82cf1f8e1dcc62e40b7816e3f5c01d8fd1011e3e443178043001e10740658f790a6e03fc5488fc70f8a044444888e70fe206547b540ff801e01fc05b803b08ba3f5c7e8808f1f2218bc021841d06f2162c3f487e711ce49bca1d83e323ee3f942828fe90c661b943ba810e8197032c0478440819702dc7eb806300763f440478f910c5e010c007841d030e3dac3e880bba706238205bc03b1fa2023c7c88043001e107405c8fdd08963f7c11d80b7012602dc0658f6b011e3e4405c8fdd001e112c7ef823b00763f44317804303d20f2c20e8f150b2e06a40ce81a50b2216540d387e911ce2f241f192790406020c28285a50a0e0b3c1c9815f038200447a18257018a11c406380bb0f960afc9b88f5d15ba03fc0c38f7881ff071c0e487ec8197023c7c880b91fba003c2258fdf047600ec7e8841d065a02de02d805d2981023e01d8fd1001e107405c8fdd016e01240298f2b1ed6023c7eb844b1fbe21dc44687ef095a3e82047c0b700923cac0318011009e3d0c017800f083a032c04781132981032e05b800f00920ffc01d845d0c6e3f440298f6b0a1e3cac031802f083a1fa43f388e724de089c8fb8fe51fd203fca1640b781965064007841d016e3f7c05c8fdd08963f5c22b8f2b00c6032c7b5803b1fa2143c07f85950b16148c31b837904260bdc7e381011fd21b94087c7a10e4504063b1864881ff1d543ba86490119032e05c8fdd001e02dc7ef84571e56112c7eb803b1fa218dc20e837907063f94a1d888324de47dc7f4865f0196084c5c483028197003c05c8fdd08963f5c22b8f2b083a00ec7e88fe5287622343f78063006e50bc7e387f91f4102de0f6803b1fa2003c05c8fdd035216442c58595035602dc795844d1fae032c7f285210a1a03fc04c8189005a3de4a58919881ff02e47ee800f016e3cac065803b1fa211347eb864d0c4207b420e81a906f20e0c0d58f6b00821f44441926f10d63de4039802d0c02084c0c883028197003c05c8fdd016e3cac2268fd70c9a00ec7e88f9d1f8e1dcca0c8f6b050a08cc7d040b780763f44310866903da003c20e81a9034a06ac01b80cb1fae0f5401694c300b60cb47b580930fd2239c1f1943b0a0a02dc7f240cb807601fc334800f07fe1172043c64127f500ee05c8fdd095e02e47ee800f08a63cac22894c301723f7400784531e56021c7b5803b1f2206ac0d484eb006211147eb8063079a11447ef864d083a3c540ce81a5034e024c3f487e7268249bc088886b2722172c2978f7900ee3d747d08113014212d40f59209044a1f2c160828b051203f456e81b1035e1fb2043c03b1f22015c05c8fdd001e114c7958031088a3f5c03184511fbe10740d481a5010e024c9f088dd11a63f9428f80b6810f190c02b80b91fba003c2298f2b08a23f7c11e821305ea3f1a01dc0b91fba003c2298f2b006200ec7b5805501723f7400784531e5600c42288fdf0476188c2228fd7010e043c7f2408780763dac05c8fdd001e114c79584511fbe08ec31184451fae06a40d2851f02be0be47e38773120500ee05c8fdd001e114c79584511fbe08ec31184451fae018c326841d1e2a067447089030fce1dcc3af926f10d643bc7d0400f807604040078f5d00f201c41f940398c5a0b7487d400f820200ec0078f7900e601ec1f9400f81963f4401d801101723f7400780391e5600d40188f911e86190c3b04039801e03fc08080cb1fa202e47ee808705663cac7a1803904e503fe01d80751fae05847d0859106fe0e0c2ca81990a9a3f1c1998537062a2d82007c03b01fe3cac03a8fd7079a3e840f580cb1fa2016c05c8fdd05663d0c050819903263f1c7b58537062a003a07fc0cb1fa202e47ee80ff022612be1598f4281ff058401d80e900fe01f40658fd101fe530c21ac661286103fe01d8fa101963f4402d80b91fba0acc7a180a1086a03fc9474435834e2bd407e8b1887e73f5c2168f2a82030fcc795810101963f4401d80b91fba3e8421a8f5d00f201dc1598fd71ef23d0c01891ec886b3e841f98f2b0202069c0658fd10076016c05c8fdd086a3de403d8fd70cb20acc7a1803102264d5c9bd8afb0fce03f49a08224886b3e841f98f2b0202032c7e8803b00b602e47ee81a705663d0c018811326ae02843f3934d01fd0fce08081a70076016c2c8859500e201d40398f5d1f423f5c7bc854d0cb214dc4358cc116fe226407993548203032c7e8803b00b602e47ee81011e5601c403a80731eba3e847eb8f790566064c0f586591e8617dc7b5410187e604047ef43f381963f4401d80110b16165411d823d1f223f1c321821327f6532c48c410181963f4405c8fdd0b220dfc31a915901d7197432f87b48197032c01d85910b2a0404795807100ea01cc7ae8fa11fae3de42a686590a6e21ac5bf889101d609ce0c98f6a82033e8401b80cb0076016c1398fc7020208c43fc8f790fd21f9c9f0807b11ce4d0493788dd1fae50ec9da829d1fca3fa47ef865f0dca) (ReplayFast.packedGroup 6 0x239c5e48fad04f24eb47c042c18cbe007c01086310d0e186439d8676835f00c40d78f38856749e49c4926481233eec04881171ea201dc7ca88c91ee102467dd865500c602449bd87e7096249bc7a8807705650a2e1428fb1001e095c0728faf02d60674318807f00760de42c8858b08b60f4c145805908123ce400f8031245e201c7db8fbb0d0e197430c88cb1f7243442f387670d5e0f9c3a4873b21b90a2e007825705810a16007825701ca3ebc0b5819d0c6200ec0e08fad021e00dc7d780630812024440386dd285a3eea0e0c4511b1905ae20e842308523672072c257001e039421f84391f6209cc7d640e581ca01e47a8837f070a0a947ca8061033a198401d800f03823ce40b58284838303941bf838500f20a947ca8061033a1984007803b035e024c3f3934103820a163978fb681cb0f5412b8f9500c2067401d800f035206940d58059005a06bca1281ed1f5a3e04317843901261fa44738bc90652499423780e484af004402c80511f5a10e417a8faf00220164017819d0076003c12b8f951f620a2c7db8843050a3d42145c66100220a2c02c42f580220164007819d0c6200ec03182f51f2a3edc4a788eb1ea10a2e318868705150bd6343865d05170bd4343801700320de42c5828a85eb1abc06c86b084af198422593d2833b095c2218257033a003c20e812308723f3a12bc2571f650b0625093a084af067412b801100a2013401d8fad1ec60a147a8805d06590a160d3873084af067416082f5001e06940d580dd04ae4e2414242f5a7420672160c19d035e003a15fc27901b90a16237849b09423ec42198fac84af00ec007825504f2020c7c041af834a06ac0d740e584aa03920d7c02f006e00d47d68f81094209e4072419d80760164204805b033a095c03b81af1f660a1479b8f9b1ede00c432693eb01210a1612b819d050a016403b803b1f5e47b47b842b39ee223147dd4257833a095c7d7428ba1a2089a12bcfb304ae0a160188f3884af3d44217805900b6102401d80910fce49bc1bf8385054a003c90c8fb70d0e011c4038fba835f10b42218fd4833b06bc02c819d06fe01e41c282a5002200ec00793cd04e6095c7ca4273888a363212bcfb711ae016402d8409038221049f080911f6610ec7d641c18ca608941468f50833b0dfc02c8079070a0a9402d803b001e06bc9e6819d1f6e3eb47ca8f511f663ce421d816a833b11140ce41af9f661b647d8419d8926237a03ec6650d8d00ee007803b00fa4f7c05c8f1e80fb01f405c8f1f031e06ba03ec19d0202016405c838506fe069c0e086610cba52f403e41c1833a040402c80110c62084c0e0835f0cf1070605c8f1f035f3e541188fa88203013c080419d81723e547c0822d1e3d00ee00781af044e18c405c865f252219e40ce87750076014c0e0422786fe16443d741c982c2066a0e3c0570075070605c8379070606741818271247506be00780b90352069c0d781b103e618f401d827100a652ec008802f00ae083c16781c11f123ca478b8f2d0c4210dc3e8850f0ed2222423387f311e6510c33e8f190dbe3cbc19788ef030907060e081c7031e3dda0e3c235031e3dba0e0c1c11ed23f847e7862b038d070611a84431ec23e947cc81c12875071e3f881c18cb6510a0d8c0b9032d06be05c811182223ca478e82331e4106760d88f1b1e3a08ac7904197835e065c7944111822206720d8c1b1046e08c47bf41b19f2e08b47c241af835e3e7c1168f8e835f08d411d8f7e833b3f1411a8f96832f3c741178f1a822308f41188f9e820318f413c8210817306340c98111017206640cb810108aa113c2c885950a9a06641bf8383066606bc0ce83150456070429b8099036107062cb85910b1616547d780cb27c506c60d481ab1492292c016419d8b2a162c29181a903563d847cd819d1f3104060cc80b9032e18c41bc85910706165404e807100ea15340d781011ec23d3c7cd85371f2a032c43682ff1efe3e8c16b84b71c5904060d785910b2a15340cc838306fe0ccc1c28315045604041528faf1ea214dc4498b60820318c41c2837f034e032c4368f8b1e960ab40808f92835f3dbc1158f7101963db20cbc1af032e3e5a0d7cf671ee606a42c8858b0b2a06ac22a844f0a463ef42a68fbf033b143c29b8ac71586026401641979ee601ac0f58f670b22165404e807100ea3d4c2a68fbf0a6e19640cb847702463f0479d84250bed065e7b3858b0b2a148c7de850f083e3b3205cc1990096065c7b98f671f7a3e5c035850f013602e49e9867f1f7e197c3aa841f0c923f220cbc5950b16012c291804506f20e0c0cc804905fe01fc2cb859106fe0ccc0cb8f6d1ebe3dfc7c4850f062a026c05c8e57083e4f8a0cbc5950b16148c0d281a703d208ac7b78f611f323cdc16b850f1c062d345ff8c9102ce02cc8a34111833204447e28fb301963e3c1158f9e822306640888f9504663ea2088c1990196044411c822f1f2d04467c282331efd043e24d93a082030a3425b8a85190103fe2c8838506fe0ab42ca854d1e8e3dbc7ba8f7b1efa14d414693768197012401d40b98c624f2a05bc1a90356183c308802c811f16440b085950aaa0dfc1c282a51f623d447d78f951f6e3eec7ec828d0a7637ba023c6630d8d00ee138947c801f02e47ee800f083a00ec7e8808f1f22010c31780b71e56)))) (q (q (ReplayFast.packedGroup 6 0x3a842e780f509aa074441488b109820ffc5398a750cb61edc03f8eb5086619d4795861888671e0c1f484329e3b1b0c5398a751e3a3dca042c853078634fc20e80850f5908760d482c526a1021665a8ea101ea39341db85cf03a2209c43184d50e560f0c1438d290cb60214a4485910baa4d4475782bb02d20c9c191821d1209214e7268d3f196a376475080f3076e1afc880882910a60a5c7bdc2171a513de634986690db534fe69f8f77858617da78ecf1d085134fe69f80e70d8a29cc53a81a7078a4d4416386c30c323c747b94f37820a3cda7bac20702a60c1269fc765078a039c72681a7073e011c343824d070e37641cf8d29056e085c92c827d05de34fa7b9c7b71d6905660ac94a2929f03cc1dc894e9ee3212c40e4f6f81d2108a7b6c8e118213d7e7b68f5f1aa13db61a983471cf93dae9ed836f051d399660884411cc9379e5f984411bcd1a7634e80c521593d9e9518791254d3d8e08584229ec3227c5254f5f8692346a6d3c3a110d6053c0e182ff01ae521248ecc79123a369a7aec0f511f93d4e2fd88f69a7339946f38f4f1a713d4612083869e9f085c7a1c347249d0e161c08377070a239279dc4d5023d0fa622e83e908bd3ce61c0837706013cde081802c9e5f369c07a8c788de30b1c3784f2d8d323682795c2c70e1620da790c39f07863c64214838303da0c02406c74110193c7638c89849e370b1401641798bb205e40ed4f178bb23c5a78cc39f26a24db416386189e2f061c0ed4c5d98ba25da78ac21721fd3b4688083b928ed3b3644e87fc9d7b17040e14e5782ae2322542c74f150937c661b801100961f8422f4ddf87861d3c3a588e49b8b014423048e5a6da23941c34d9d87660ebc6524d91809e468a0cec10d190e0672698c3b11a6124761d9891c9b1b085c92c8d3f8f224972698c3af1b9134be0c784229a330b1c1c34c47988e11047734cd38bfe17ec3a94ac7873e2b1a643ccd31be203d46434d119a7211045e74cd381e603dc6694cc199fe34e46a08d4d08ca03dc26485cb097d324699d83c8990301441fe4c5d8f76317224dc49b09dd31763db835f1d6930de230845900ea1f82615c7652766039a1f4c3e909dd2ffe07a85cf03a12dfe3b2804701cd2b1e13e82e7070d2b0e35d8a938bb20f143da415b82b6070a548c51b15131b1430c4a858e961862525c4c928cd224e34e8892949303cc4a74a09818a04724ffc24d0d2126163c387810cea10a24bbc9431c7d253e2e681d0928b17044a2494b8d861a424a2c3a501b606540e149438f76384a48ec0f503a11036027840c91f705a4477c5cd039d128e2c984a291d7055c29348e18b5e528246bc3e90c8923261f38526918b0e04141489784fe0a0c12482b6912703141304891829e0e840e14887877244123f6c5bf0fd913161cc84c49107107c84d4681886e1a0236ec63f0db921ae1d093f4853b08cc14e44ad888612b20fec03f03f9068e036914e8253068c094484384724a3241ec3990fa115c61d185708a0f0e7428342bf80ea0afa404c06f20e1201e31890cc8ebf10e4a1d43eb8ebe4be2178c63d07d504b6178812c851718fc14547f98b8652623fbc455112d18a602b86288feb06941d487a30d4e1a842cc84ff0c311fb62498485270e1e823e8c5ad29711f162d6942729711d861d181570e420c0a39cc5d3278d1cd61c683c88dbb0fd42e094a48cfb16a4a5044418b5a110232dc1d12462047a32ac4650b4a160a328c5850b1a192638d94328bef05ec1de83328ae31c543ce453b873e4d6c18045078b5e06da275c1e3182d0fce5b483c507863a146558dcf220220a442980f3077e0eb435f829707e6347a25bc7410f0112d62d680c3095f04743fd87fd1046227499481d0893f01549dc9450893b16f4a46448b8d5a4362238c1510385110606181b688671c2c30c442f8b9e1ebc3d583ad0d764e040e844298e7e4e5a211c3c527e50fce6e782171c850fae027827904290cb6245849d0b31075e0eb83c302190ca62e788e303990bd601a8623120506fe02681bf289a1ce2096c12d28350b0603090f2857f1134467428b80aa127a12bc455221906767fb9119046a43fa0b5d0ed21fe08b47fb410f8c721cd207fc0110fbd03964a489bb01ea2a32048c74126e9023e0488f1f0516003c047841d01ca01649d0816b0942095a072c099011f003c2c88595011e0164204807500e615340728fb31f5e3dc407f853716fd03fe7e58477087a3ec2072c08f00b200ec00780e506fe0e1403882a500ea06747ca408f8516003c0878123057e0fac03a807100e60b047e5865d0cbe023c07f42c1801e05ac12b42bf801e0a2c09182bf05820272142c62f05090b06145800f02d601d47e58256857f003c14593a10356069406e86ab0cf50ace0c6854e851700440228058850b010c15942579f023eb40218328835f010c3179264833b3ebc7db80711ea212dc1468cfc82d706940d582be81cb007c01086310d0e197430c86770b220dfc86f409184ae067401d800f01ca3ebc0b582851f620a2c0d782f51f6e0cb402c82c101210cb6007828b035e095c0728faf02d6048c7d683298076003c0d281ab01be0374237825504f23e0431782b285eb003c0d7828b050a3ec412b80e51f5e05ac031803b034a06ac3289421245e4dec9c88f39022e224409180dd1ea2) (q (ReplayFast.packedGroup 6 0x161c2b887f9221e0d7c7ba86a91bbe3c844ca8ac915a22a9455b819f071e135427a80c3088211942e58f3f1da913ee47b817d06be1eec1e184fb058634e43a1833702f6079227dc7bb1cfe0ebc27d83a1029e2a446d98c2b1e0613540ee8e7d19d12a4627d814f07421eec73f83af11ee3af40ee8ef119d23c0c5ff80f508ca13242e78829100222c408e84bf01621aec0e18585291113ee3dd8e7f075e23dc0be8c51071e3e4c27d887b07920d1c6a944fb9b66030456c8ad706be20644248de7088219f4a508ef11e16166c38d86510a4e1494182864309f607cc12f825b0d2609044a5842915213e6e362851a9f271eec47b8ad915ae05f40f28df7878608741af8f930e323dfc7ba8df69f270f0c0d38f1981ce265e36286c31e3123de0be835f11ee0b0c1df843291ef05f447b89971e871c543fc4997932e05f2615c0b1018a070c2e08ef0932f1eec73f835f056e354c7cf8f4291ef23dc0be8571185607924cac997132a10a43d5877f0de2197430c4ddf84f2037c1808025004e0dec21487ae91ef05f43dd8c5111ee36cc06081e51bfe0e3c6ef48f78f7637fc628838f11ee02c462881e51bbf039c3b286bb0e823c3c78180f709aa172c08e87fb0ffa1af440c84bf0af206da47bcd310f7631441c78ad915ae3e6c6ef881710463eb407387651f26198c47b4f9b8f762b6456b835f1efe07947c9c0e70eca10a4784c24d0d0e4d2a6efc13902ae06d42d48f0a9a730b0c0d283a10776053c1ac82ff10d6190456c8ddf066905f678482c302fa0d640a783a105fe1eec69c85c303860404a344f098ec205f40a781dd0742170c0e18d9d01623c243e08f011ebf135473e4f098f82339a73ecbff01ea2132257c4df0b4a12ba6d1c10d2221351e3b6912682fb05f41ac82c3121b17dc0f24783a896110218dc78319fd05f63dd831b1a8e34e40be8f9b07860ae488783a3067e0e3c6d187a10f3e1a4c387871f011e4db44868d9d07921f0443d8db11e12206433e4da38b7e368a6fed35d21a105f63dd831b1a8e34e40f283c30746069c07387650bb24d4436286c305d60b1c3ce87530d5205f4a588f189b47038c2778ee10f82368c8544d478f760c6c6a38d391f360f0c88783a303ca039c3b286c51bfa175c78b8753058e1c3c1814dfd81d21f046d88f091e0216a426a88fc921b039c3b285d926ba24326fbcf371e2d379e09c8157036a06cc2d480c11b551cce2ec817908464d743994d479ebe0e7c18d87610916351c6f1c4ef1dc24a7a6a3d3fd07864d4416381e51f26039a4bbd42708811d863dd8d3886371eec698831b0ec20cfc7d488791a8e25dc6084d4786361eec3b08d471a711d866988d391bc61d847cd4de38f8237f23b0c3a30ec2207442587c11b620304a4a86930d3643647774761a21e1d846f183491b6219f47844de39aee19f473a4761871e3ea443c87c10ec125de5f98977179d351e698833f1f5221fc400887b10320e3c6a38cff1bce3574060867d036637dc09c8e7d1bc6138ca534d479a620cfc7d4887b1032351c2df85bb1f49351e1c78d31067e3ea443d8849103221e41d18d4712ee35dc060867d28d63e8473a49779a6225dc0f24d47874633cc06082430cfa09847d08d4692ef213c10b818f084603a44bb4fa18d263e823b0c19f1b6219f4a5082431e1215ec3b081709cfb1c84464476185761d8218dc39f0f760c6c19f8d39091639f47cd431b86363e6e3e08c4e9e27030c99a4e7d871e34c41e4887b10321f047cd4d398f823c4a18dc38f1a621eec7af82b70792079443c887b1032110469c924f0f820c6c7cf8e7c9f6b135408e431b9ebe0adc2ec81a7071e067c2df88c726ba1c8418d80b1036e16a46fb8e751a8e3ece10b924e86371ab415b8fab109e0e7c698828104fe090410381711f6603a418d8dc928e239ba7d9c3c502f2108c0b9939a86370754927831b23753ec61be82829f5f21e44118bfe9f5b33a45ff8f029f530f2439a838f17c13e961c78c47088219f46d04fa3871e11027d0c7210f453e7e6a982171bfd3e762d481b692ef0a5c4bb86bb0e562a4a7cdcc4f08823bba63cc3b317fd24760c0840f0aa1246e63c891b12393e662c3859309553dae0ab82c51ed53e5e2c294569f271d9436282a10bae1d4a466d41311993e4612683869f1f0e7c104871906013e2e038809c9d7b036c75e4f8983260c127c2c39f070e0bfc103939a9eff082438c8304909b4d8441448039006213278ecf1d080215fc29e4f7d9aba23845f94f6d9eda35da7b5c17328153c762678401097534fe04584cf0cb5261699d81ce92ef217c4278217068e3daa3c1cc67129e3532042c7bb12ee31743c1808490d31d0c434480d87720742042ca7314ea393469f83c3010a1b1436187b71d6a3cac4c287190c3102167268d3f078602146c3869901ce32d41db8f73101a3abc2e68169039e2094429824105720a9a69fc0851b0e1a646ec82b504860ed4429882510a2224c69f8765196934fe1da80f303960a3c18e83152551224e0428d870d323764121885310a2224c35d8295149303dc75048938d3237641218853104a3dcc0738741196a292475748538736206442488e104c2224c61080b11d2e0e840a78ebc810b02143c1c2c3077e3dcc219c7430669021669f8cb51c9a0edc42983c3010a1aec36286c31e3a) (ReplayFast.packedGroup 6 0x311c1e280e726da1a1c4634c4782fa05e46ec8d87196a090c0798c471d4122462e188908b3705f42cd4fc1877e51ca7bac2ff0c820c0a2cdca4903ba37645248cb5077203cc0bc8d871d6e1a6412182cf029e02144298e8b0ffa209427181cb023e05842cd4f198486311a504c4c9141131762d586970f250dc64158370959315dc3c94a499f823c6462e83a31492443c3ce879f0d2616fc5648f749ea33d447e14ac9873203041218ac91fbb3dc41304c5d98ba3f027ecc63d26713f1e110821f28bd3f0e1cc8301060607cc09c890d036529265248fc182fa3082524cc5d1eea05f46ec87211d5216a45248f9d9f4223f27bac17902fa361a78cc17d1bb123de47088f698bb05e4167817d1d6e37646c385af010a3a2c52488fd099e3a82623c6bf1da12b261cc867d188d243e4878092921b3dc412d48438472495a40fc82110851e567fb9111046e43b2371cdb301823142356d025201e08e4816466d833e207a289c81d1096097a285c801024113ee26480f7023912be999812084f30e3c7ce417982fa05e20e4c1c92416501c81e426b81d204720e4cc5d046a08ec8f7417984f234a40bc81c9073e065413584af0d5a09c413b86e31d2e137c0cc8c21018613bc7f78005045a4282257c1c9073e12bc0d285c30f460bac1e19350895f07241cf81e5034e0f049a882eb0f3909ae25781e5034a0f0c13544af86be3ad412481a707823a849a88fc109aa0bac35684ef0ece4b1a13cc2b7039205e46ec839f06b2065472683b515923a5c13c869309f6170c0ee81c3196a02c407984af221e3aa227dc6a30d5234a46ec835f1d6a19b47268217073e079427d925d24ae1d64948925e89f734a4349803b14e61e5213ccd291bb205e41ac8e4d042e0ed40ca81c9073e3a5c13c84df0b8607740e187a3196a02c417b80f304fa047412094870ff509e66948dd906b2393410b8195073e09e43d185bb1d52456c288925c84f334a46ec83591c9a085c0ca839f0e420bdc754827f274a01448ad850f24a108761db865a82f309e40e481790586144c4864179839209e40be8fd91a520e7c7268fdd02f2170c0ee88cd029e13ec65a8e9703861c54390871f03420edc26f80d51d6a3aa41fe834b0b4a3a8427785cf17fe11948bd8fc325b22094285886e82f305f40e4821d049229cc53a839f03ca3c647ba8f371e2e05e41828fc704e209bc05785890f453c660e481a714ea1c7c78c4fdd856e09e27ecc37b0a2607941e082b68a270e7c2e1814f038609bc17f42ef82fe4ec213cc17d14e629d428981c904f208741248fd902fa0724289827914ea092438f82ef034a265c15342ef94e609240e4839f03ca4ff49a882ef04fa1a8c3cac795118d3f6627d8f7503ca3cdc15242798a2607241cf837b078209e2463c76501ce17643318dfc8a273f640e4817d1a5237642898e4d042e493c1a58eb50e2a231c74b84df09de49527ecc37b03920e7c7ec83bd04f307942e1814f03860bfc13c94689fb30df41cf81c90cde122c887884506f605f46948dd91c9a085c7ec8fdd0e2a3ad41a5924e9fbb0e7c2458e97221e3aa43fc8301184209e406190b10a1a42927ecd469078a07927e0c39f158e09f42c582f70f4509ae1cf85c30ff251a417c82eb04d6070a62ed011045e408a422c3fd2822014413d47ffa49e0a34952466f873e1c7c354879c896b137c25a423f873a11020e4c1c9078608fa26cc0f51d4108fe1678f9f18ba05f40e48d29078a07940be81c91f3e0b3c0428e8b1bb20efc72682171f820f1465a80f306f60e7c466814f1d2e0bfc26c81f3023e1ffc422866f047d3e561ce934e9e771754a444df781ce0a8469748cd873e053c75e41c9839205f46fb88cd1c9937de0be8df7196a34a47cf82cf076e3cea6fbc1c902fa3e7c7b98a7314ea37da79dcf95105220047e08ea101ea3cea7cacbff1d413e161618332839307247bbcf9f059e3172449c2172045210e48a8792839305f40e48e4d0a270b0c1998a751eee07940bf8175034a3e120e4c17d1bb20adc1cf8d29042e210c65a81e501e6053c87f8ebd22b6144c03b8071039246aa289cf95073e45a49d7838704f6056c1778ea9282249742899250908705f46948dd9042e0adc927834b1d6a3e541da8a7314ea0e7c3b288431f223e3c214484382fa34a47cf88430eea197c92e879124b218c4449867a9087493c92b884305de1e1a7ebcff720ea046488b4fc99fee3f248884fd19fee3fb408a903a9f971c8c1804fc9847a44626d1cc871b453f1e1cf83050606081c78d4fc1811602147454fbf8cf24a0c32f87ac9f7b01c404e8013020d3eee22b867e9f73140c2cc4fb78a6a13027d6c791209d3e9628194b49f4313547504f9f82fa3ada7c2c39f070e3e140a9939a864f50ac1934f93883a19c24cbc3c3132d3c863a187649bcf379c7374ed582c2108a73ec0e70d760a520adc5bd02b5379e07b84cf023d377e07a85cf0cb51c0e9c787029a733e7c73f4c2b81ce3c5c35d80e9052913ee0a783a309f52b261d1848a954b0e3c4bb4a919db6529c2678f02932b1c6c0ab830491ef19f478548c5873e231417f459b80fe066a27dc5c3292e070c13c87a282fb05f447b84fb07461c541af85710f3e16142df94890b3650e43c3459b8e2a0e8c3cf85bf0b0a522427783c30f5e1d0436186c50b36))) (q (ReplayFast.packedGroup 6 0x1f047a442678ec2250c12e839b009a1c1447f826711ed14a6278800484cf01341d5827506f20dd41b9826703ca0e2461d876501ce1cac15086c31e2e108c0b0881b047e1b8c29483af10bb21f4440452994ea29cc74b8ea908520fc438b852890371cac15e88171036217c42e888114ea29cc2148a911d521c5c3c386350a4d2a460a0948295131c5c384808491ff09740f288ff0735250e3dd8c2091ff01343828c3b07561d94073873b0f7629d45398ea1010a135494f84ef09e21aac33a92a30da64a8247dc6330e5123de0268942873709741c4804d03ca1c141cd8e3f1bfe39fc69c8eb7076a0af41e48879109e217c9ed872b1e0603dc561829690fb21f41e4439b856e0e6a42dc7170f0d0e6e026839b0ec31eec72647339f863502371c3950b5205040da40d9834e02c406c80d3023a03a4399466d876e23ea24cc0f51c5d0976448825d009a216c0f287050cda314473f8eb7071e0ebc1e4887b10fe206440084411de212646d986e311ee06cc09c88c915211266026817304923adc56c8ad70782069c0268705070e3c0c2ec80e70eca1d8436186ed0852135416686ab253e04d424c936a8cdb013438281e510b6097447f81731ece51d4336894291ff01340f2885b04ba2a240b9c3c111fe039c3b282a10dda108c0b982cc951309241e081a7009a1c147b38c3b26da0e1c07387650d861cec166802b002a10a415286ab0c7a4e8c13d48e198ca38ba42dc04d03ca1c1442d8e3f1bfe314473f8eb7057a0ed41c783c910f2217c9ed872b0ec9216e026870504ba216c7028dc9182239341cb8d31079221ec43f8819100239949a78139028239d44648e5b0116379a42dc04d056e0e6a390c05721e90e6e3828fb305c31eec6ec42df9036217416f42af82d21734191942b039d0a3e00a82cc84bb1bcc12e82af19e6354c1478bce855f097437982af1aee39fc1478c10855f013412e830d055e1bcc0f28705073638fc6d98eb7057a07d41c983af0792216c170439b809a1c14379839b151219b690181f50f76361a1cdc04d1c7e300c6b4828f81821a6414742af84ba1bcc026839b055e1c149278d390cda3db472688191a6221ec7d4466d809a085c6de82bd0e410e6e0268d0919e633fc6a98d1b179e0af4121839b11c20ed43c4866c8e430e5c6ae8f7d03ea51fc40d425d809a07943908a89009a0972544c3c111fe1764073941b02620a840ed425d878209240d381bb0c720e1c374812d283604d40988729002a007490082a5033609ec04e825d27451c8615b81e50e422246694881f8f76354a390c04d0e0a1d949278d3915921dd49508235045e40d491092028e0b1c14702834d1c991c161a183471c250b8e9bc82e28e03008c00e8f628bd71c5c30c428f8b5e0e7440f850683770a0413e804f240105f6012801701bd05e62c784a482bb16fc27740c98e0a17ac38040858d862a22026c17d02f202141d1804d03ba224406481039c9a02c448a8cb481930b0c1ac80c8809b05f46108a7502f2361c14781e5078202141d181a726da01340c78ea109aa108c0748103020a23f42d485ad1d523a5c3908f6b02ba00b2026c17902fa361c61080c114ea0a3c0f283c1010a0e8c0d3936d05723bec0bc817d051e021472682b91a52361c61080c103ca0f041d181a726da013475a834b21462154071404d87820e8c38a879f009a16fc0dd4efb85863beca2494af1ea13e7e81d86d920793dde2778ee101c63dce12990a89df70b0c7c2833503aa198c1544ab7821200b488889cf01ea2ada763d09d062a420a0ecc1d926ba3cda0ddc4ef1dc242a2064c1bb019114a62dc84ab0b2614a26d3c4d509c63b1a564c7611ee524566328ea092233c8461d48ff834e23fc073486b875e0f22429c0e1038502160bc82b90109211e3188fbe8d6f18dc31983048d3b3f0c47d8efa810b3ddc042421d8b9e03d426a821c8c1b03d4780430f8c1a18143a9425d87ce229a042cf9f02fa2454042828f02f2361c1d083bb034a0b0ca24814f1eea0bfc6d38fd10d6e3a5c027869c810b3e7c12e8fe3122a0a3c0bc82cf02fa361c34c830f292e021474584e310a63f64423485387020a9a187c17902fa361c34c8381051e0b3c0428e8b09c60a9c361830f108f13c4961430f8c721ac212ec28f122a0e847f181a528921e240bc817d03ba21ac0a78d871c9a32d43798f7505fe0e6c0d083b70d321ac40f992a3070e0904429825d108e2094425830f12222b240e74fe387860a3a6d3c5c11b4d3f869d8807705513f7ea15831e9faf0424a594fd185fe3dd41084f9d80e21cc248ac17d02f2361c61080c1051e07941e089151f3a3f5c3418fd09faf0a3c1e088f09fa3069c7a84f9d82f205f46c38eb70b5e03a47ce491582f205f46c38eb71842238441089150b5e0e6c37986990f25319607a84d5109a3f0a026c04d18c93f0e1db8bfe809b0134027830498cb4edc06e824f0549311e1d1946298771d847b98eb6905716e4632425390562f840618da0815702ac129459ba6da166a524cfd11fae044c08b90a88b37170c0d29469118e1a1c073428f949205e42cd817d03ba0d6414748558b7e436435088c69057030461d41598b820e840ac428f9bb2361c65a8e4d1a52090c07983b9042e0a3c42a882b22023a82064cf7501920bfa2cdca49074206942cd85c328d2) (q (ReplayFast.packedGroup 6 0xaac790870501b21e3c1d38e6515ae0a3c08287790dd104169278e392405036608f80e70eca198c790804d078a0aac0b980d91a5e1de437481ed03321bb436181050fc2200c56c81e707d210a256ccedb0f763a2a376c0470bfa084c168c01305a11ba60cc81c88c272b64124878f04fa1a4c35486a3054e00ec36283870c26186437686e90f5e16143cf428f851e3bbc2144df79bee4dac31e82131d6b004c00881089bef013c3988213003a17fc16648038116200a610cf91008d0a3e2fe8f91051e084a0b9c1731bee0ada0b9c17303c90d461a683511d6912d61dc80f3096905ce0ae82b7184205ca6fbcdf703c93bbe00c82129d6f148c3944ce9809a38fc6748eb69dab1d8448a88e10f7633a20b9c04d01b20e9c0b94e658d521c443ce43ab83ea480a129cf37008d05760f2811f009a057438282b907561d941e2825306c2493c428874f1cc9094e08f804d05563b543bc819903921ae41078bf304a53b569278e391ccb480c91d820d00924a8411a90349c7308bc11692a1206a43f43ba818d03264a7495391bb22d614dc16e8e3882bb05740f24ac3861a51d43cd474f83ea2b0c6c3462981820b4e1d98f5e82bb0efc50f811f057201341d5876501ce3c843a782d31a5e066475485fd008e04143f0815d03920fa4a3a86b90c52369c27884a71ee5057631980a51cca05743cd4ea9841e3efc0e4425384a642747f682352155399633f94531f7d0b4e1df83ab1cca0b4c42ac1a726da2152732c2b91eed24463b6920a855f0edc1a182bd055d04c60988e7c8757079408f804d078a039c3b281a70572244406c8d2f03320d843bc80ab039239941d593aa9cfb1bb41664e75857a39be1db82ae9ccb00541064e4d872a16a49864e3d8b7614826e4c3a51d7912be06184af088136f6319879c9a9b08bc8324d1181e6196a5e7c8d511ed27de18694750f3927ce15e8dfe91ff09dc0e1481f8e7a13fc2a54803a07a10ac81c479387ba4b62245c24307261f3a190c3970f250906401826082cb0594778869b1b65059634b8f2c823f34a408f8c6707662f3c1c782411a822ffc41288191a2234c440f411f9a5231442458d4109aa34a45e7838f13e6013468489f707860a1c07387651e420aac35d872b1a3635341d782bd0682172c42e83c902c2059443c887f08461af442f880101d21304190811f023a00c405988fe8f071e0c5ff498b874e262a674c38b1b3a3c0c674876117fe36c61a08c9095b3009400f8fd695af4db41d38ad68c272b643098cff874e0e1a245c1e50482122c1d38890891734a467f83b1179e0134684839504821eec6a9848b1a2220646d8887b1b92346a42ec34110b916e62dc84ab1b7a12a2717c63f0e4d36c61c783b1103221ec1e4834f103a20047908eef018636c23b0c7611cfd381613d86870c7a1aba6ffc39505c61b8a083c025003e041a6f3c6a30d522a12463c3c5034e4db446387a09bb3008c00e810a9b930d041e44dbd87ce13c2463c6a3118d36c627d8f009aef0ed49914d5d8ea24fe2548c3950dc64de454846138c2600ac1664d31874e122a652d35f0dc518962dd862491ef119426484be85c70504171433785920cda120c24119e50b5634d8f611039090612081e4852b208c47b4241979e0304694804d1a120a541e082b9194a346c1d783410e6a21ec43f82d5100209046a084d5023a03a41524ca59a523c84628c7c11aa1206e43c83411035313e5f98428920b10b432c890491c301344708c94985732947af8e6e922b32d448a8e4c97e716fc5f9485190a2384a26cc4d91969308607382a1182305ec211473390461cca601c5ad149504a609d8128852b0a540f24bf38d4e1c443cd4ac98b7e43643cf86a10d4e433a14ac29519e52b0e3e08db091031c4c3c348618e261e6a14ac04d056a0a546018bf31842090c1d888810e6a218443c8d2f109e03a473e4881869e0d046278f211821218661083b10486013460183931f4e3eac39a887910f605c415e888118210a5602682951a1121463e08e3c852b33fc14a8d2f01d221441d88d2890a30cfc12180c107320b543fe887b023a0f247d042d581822064561857b29410a5615a829511210b46008810a852b0e640d3829507620ed45398e4d05a2110474b885505a70dd42fb42d1852a0ec41da8e4d048603041cc881d1002212c13086d702f63dbc08e42958eca1cac07386bb048603041cc819f05a252840d9857b15862144430887b052a03a4211816102f60b4c1e493471c990b4612183c5102e2074427884b1856096c16882d705aa3eac0b842d385ae0b4c846825a85a345ac7b2839305a11f46a358f710fa12b0e1cc819f103221243e781b312870b5412d48ff80de4f6440448f790f21cd2147c6ed051d220612183b10f9e0aec2fb487d85420ad240dc3af0e6902ae15180aa85a3205c40e817110960dbc168825a8f2b04ec09f87d6873709249b5832384fa013c31b8212852f1c249cf42938e864f143d7829b0b220e1c16580850f0218cc3c242678f2a48ec7e4425d852e0da414940d9912209741c48373009a0e6c0f287050756099c71f8e7f1d6e0af41d783c910f2217c06c876501ce1cac1508ed5064503666288eb71cfe0ebc1e4887b10321104778804d1c7e1b8c78585b910fe200456b8f0309aa4a7c06c84f1214610741f380bd2536) (ReplayFast.packedGroup 6 0x47c21a8c351070a08ac11b86ac870b499c116904a86a3486c8fc823120350cae195924f24ae08f4811432b865640f41199034865708d411892a085330a6475885651d4d0c6e76390a2861b030c5ed42f18cda2d5a165c3a1034a4db478d838680ef07b40f882ca80e301dc038819a859718543018fca85930d4c1a38ca68547316c65b834b19350a662af85571d550a4e371828fa89619b2133c01d0022057a081c3b90342040a106c7090bd5082e1e2885483cf16ec43041bb818e1a6c289883c833b031c34d87d0820b069c08281da82f71fe4a30946882cb18e4359415d8b76120c3cf411f8dee37fa081c82310be05c40e58289063d0366026815d01b2040c1b983bf07860adc0f38da3021a321c1b0811f0b861fe4a34877b2232321c08682b7032a1b6447f81c2823f057408183c3077e0adc0868c8702f643fa081c165041a06ec382820b02060d84147410382ba08340dd820b01b205941d282ab020625140ca8199031e3b8427791c1023e170c3fc946903861dec08086130339047e3b0811f065633a2081c20b02ba08340dd870501b205941d281a51b4609241c381030c26170c3fc946905e250640e14103849203641d2815d04ce33a46fb87bb020609ea105c15d041a06ec38280d902ca0e940d282b7053209241c3820b04ce0aac61d426782ba036413389451dc213bc0c78761023e33a43dd8cb509b205a4873420b8ff204b4105426782ba03641d28761023e33a43dd8cb51d4213640b484d521c644940c38ebd09dd06ee10680d902ca0e9413381bb06a20a3c0ca8c3b0b8651a40e1884702021ba2147cc3b1a62378a0ddc35d278a1d0c133815d041a03640d28165074a4db4147824902fe0e1c16482cb0376273c0428027003229d451a834d156d06ee124839b03761dfa147d3c50e8603640b283a502ba043464384330b361e141c086730f021cbc0dd426781b205941d281a5056e09241c382cb04ce30ec3fc94690d52200c393426781b205943a1826704160654259426786ba0adc7e0858d0e864f2406c81a502ca0e94124838705964db419c8293030e0f4c3008eb70f0108360b2815d01b234a46338d0907160ecc1068d1b06820f243998878841b34a44fc81a5074a4db450f820d06361eec4148d53116251a46988de705f61aec660420d9a5227e49b68249142a0e1c3dd93c50596354c732808482cb036413383a911220a3c1518361055605920dec1f51c25059606c83a9057222441518165037a063c0cc830d01f6083ca3a923b041a527c2fd845d00221f82186c2b902ba1bb43b08ce9023e1eec65a8e1302d207d48cb42a38e0a0ae40ae86ed19d21eec34c8e13254607d4a3a9202851f036413383a918760d7406c8267075230ec1338375086505fe0bf833884cf0ae40ae828f0c1a1c141338361187621444fb874f2405099e0ae82b9051e220c06c81a526da0aac133830d05461ebc2c282b90c1a1c140ca818f038602c435c89151b3a30ac470838b079221e4411891b0d3a07d46708a8f232d0a8e36286c3057203643d2885302ca1704151430d84ce0aac0ae82b9051e220c06c87ad29121cac39f873b0b0a0e4c1f482a382ba03640ca81c301623b52133c2ab02ba0ae4147860d0e0a220c06c81a526da0e1436186c5149e0c3424c826705461e02527c15d01b21cac3d2885319d2047c3b087bb196a39d4709438585561eb4952872b0e7e1cec36586cd07260a9c95192a10c620e12441c60d0e0a04346438da3033205ac91d819c8c1b34a46338d0919e6346c6a08d9d06820a547e1428f910628541478199057203647548c3b0ff218e4a34428f82ba285415c828f0c1a2b5a147c2b902ba28545278ad11876214414789f70e9e0c4256bc35122212b461538381049e3f840844a4f82ba368c1a8c35110a128566288d289107057406c8743279228540ae82b906ba1d0c18684992792287c06c8a4f04cd126626c84991e5e0d341d5430d861a48ec3bf42678572447c2cd91110f0a099c22a8193031a43f488990d321c2220c88a4a4f867205fc0c38731038528561ae8d2918ce35041d98f5f0162070c259c18706710a6608684b3053203349d587ac939f18c431c877e90a7069442942a3819a0a8ca14460d89b21f0430648ff8936445a429c5c31bf9200e0a8820a895b1b143a942c185824e2c256449989323252306c60d19cd1e3e3b88d468ddb361c3dd8db28b3713c46d3911689ef14dc88a43e9834a0ea42e187f90e224db456488e51cfa04b4011801510a50e4e4e78a1514ea293c5688a35076605a41c9885c866313dc29e42e1a26a0b848924105820a0e1a195c1690f7632d2170c317220d082e1d285c311fe51a20f3c7051a3634241a08d2882f71d8469c82e10f763dea0b9c3c5034a0ea42cd41658d6a05942778ee1258505760ee80d88263376473e411f9d5e1eec7874105866204c206cc1e5023e05cc026815d034e1d9407383c50cc6036461d878f074e2b5c147810506c20cac374874b1f22079c00c820b0c3104161e281a70f1e2b5c1d381050e0a493c0bd92a0851f3efc0528dbc82f708bc11a9203206a01240f341059a620e9c073876502f617dc2118381051e09f40528104851f0e9c0f38019009e379c14041e7a402084c31e879c820b072413d8045274503663b283c5034e047c0b9804d02ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7dc0df86350eea0f1c4fb8eac878f15649c9427f85b2410a0fbc1bd037e18d4318877903ee0f1c13f82bf068e1d0c6bd42bfa93a4a6c26b841f11664a7213fc3c7037a06fc31a86310c6e1de43ba853b04fe13a4285949d25360afc20f929c8a1718c41e387750c6e1de429d850a89d313a426bd2a30dae4a7a1e3c1bd037e18d431887790eea0ae41e386b70f8614843c984e309ae2ea44708b908f274b6421c90488a430d341a387930a4221743a18741156d217671b8c871cf11e4e71f8c871cfd1ade1e381bd037e18d431b87790eea1e4c0c986b70a4e38dc1a68527173e138c00292ef05ba45ea3c9c7790c6218d40df81bd078e1f0c3ea88e1142a078c0c9850b0f2638a45c88c3f09c605048bd479389ae1e4a285c1bd09d30d341a387431c0d0f1e3ba87790cea18dc3188635037e06f415c84e9078e06f431b87790eea1f0c3ea850b10b9285631b87790eea3e2242ec07f037e1de439587430e8207840f181930d6e285442e8ab78ab239ea42ec38b075e21741e4887b10321b8c6268169177d28567198c9916aa0874703450b869a0d1c3a18f891c0d0f1e2618091142a0d341a383c70e86381c1828f39073e525c09c8283182a02c42d481b516ce2074045850a89d31de433a86370c6a06fc0de84e901222ada56bc741176d2ade50a834d156e022c56b8a4e956f2d543d28b9e942b285456c44e98eea1de431a81bf037a1f0c15b84e90faa27dc5cf87430e820f0c2e98e791e0e3be43d8834708020a8489180f503c2337a3eac0d9175113a633a910c846f010c10241f7837e18d4318863704aa13a455b82b9037e18d4318861b0ef21dd43aa81f7254608ac92c41f783ee07d434d8259046e314436b92c70faa4ab211bd49d046e40dc82187d587ca1f540644c5198a24a6c115925098a3107c1f2888911e6032495e82bf21612ade15c920d240a1b5c20f8439000a481c80888b380ea22ca274c2550c6a18dc3ba84e9156e0ae49024ab78a1a223c90844e98eea1de431a8ab7046e18dc2748305111e064c81b850d20852ade275888f84aa0ae2275d2a70a1a4a6a274c7750ef218dc31a8ab7037a06fc3a085591c7506f60df86350c6218dc33a87790eea51a42b881e7101a2fcc3cd85b5037a13a427587c3111e2ade1a68ca4911f38941ee869b05724ac2275c4eb0f8638d2275c34d03ea487434d87c31dcd13a627487c31b5513a627487c31b4113a6274834d0f8635a2274c3dd09ae13a496c41bd837a360c2b18d86837b06f47078e93183a13860fa81ba837b06f434d8e0b1d2e07d427084e9000906f60de83dd0ac63a5a0ded2290ac606f20dfc6310c6e19d43ba84eb111e3a3c68f94690ae2079c406879d17e6305c7048e871afa3a0c0a081f5018e1a6c8aa81bf2131223e27586310cea1dd44478d350f3616d43e18d32911f1dd43bc86750c6e18c431a84eb111e0d3464a87c3196a31440fa8ab7101a1e6c2da8d94996b1dd433a863109d61f0c64a8ab703ce1e6c2da8ece992b1dd43bc86750c6e18c431a84eb111e1f0c1a68c9503ce20343cd85b51d9e3654652c1f518a1325676d82bd069a1cac3a08ed71cde3292447c7c30e86325465a8571111e34d265ace211f0e387a447c3470e821d542b883051db63b5c3d28ed318a2223c0b48ca583c23312628d21f0a1a4852447cca503123144116803524da223c9304ca5a38e14348e64c959cbe15c470044eb8c6e19d43bc877509d61eec7048d1f0e561ee474587430e82390c7448343057a07847378caa89d70c1409c87bb0e86390c3dc8e8b0e823a2464a84eb19560edc0b485cd10d132563dc81e11d15321e1618f8e946b28d4914823720ad319e63382d90f2248a2640d2e118cf1e4496e4c51a08a14348274c4f994a0f22615d277083e4a025dbd375149e2b6456bc22b15ad2b66822841f208d2b5e814841f204d2b4609c8526956f1d0c72f4a4fa02a107c80b4a358f224164916823725c1285621c842d25ae08dc91149f98ba24f72290c5b10a2a14824fbc1930a4d233e3a788ce939f24544e78237046247ea4e7d21d045a49a24cac791209e407c1159030929749f41f24945a5ba08ac93b491b806e223a48ad01d209a08ac817488f8a1a223a1abc357040523fe9c780c891c316cca0685e6910716c499f469fa96e1a7c35748699f2a512c0e7486183ce1d943508c4e90bf168c3e18ae690ab0f0c3d648538cc24f52428c6a10d21106e2ed841a908f0e540da435b86b621a217ac23b05e920361d38e64900709444a547f58b861fd23e8c30127da0bfa3e2c399036d1e961af899489b3052426c46998c6a1a623bfc63f07f91d86079880c8e9f006c00880dc89433ab42ab8eb2859312841644733847608b494447058e32082432246ed87461e8a070c023002a038235cc5c30f45056e1d0815a8d5b13f40c2469d8b4623f234cc0511231136628084d88c2740ec11892548c1b18d448c45eb87321f12163c3a3295e1e8a162c2c5058e3ee22cdcaf715ba20f457e458d81862eba2b4ce890ad23ac2289c66d14d9136616291a4896713fc3a4854e893339443368eb28867206441e43e98c760fd2164c63b19010a8e15182c918d20d2462c439b80ea012404e4393818a03045db438580923e2a1a8c35107260e14117823b0d590e4e1a8823d04661ab21c2d013046a) (ReplayFast.packedGroup 6 0xd6e15e83450e5a39ba142c7270ff1076600c8a7503b22a0c1ec8a6b0aae25120ecc7b9003202e606c8960805723dc35e8816804f1c6c4754021877e0d6a00cc021003200ac2da86090c020f5c1bf859106f21e7c2ee87ae8043267400cc01912d61eec4a040198dfa00ac01080b90ba6183c3008019004e179c2d986af01be07645468a99150e261c26a8697018643220ecc0190172009c37e802b0042174c2f385b301be183c30086af0b620f541e9845b03b22b044d18aaf159e135406190bd0a1e064c83e41d98032009c06f828503b2135434b90c90f76030c4c142858032009c06f8991153e039634b80c309be4322010c0b90c1e180401083d726e203945468ac109ce1abc54f8697001d039630486010cf6069c30786010032009c27386af01be003c30b89db155e03d479880c3134502e60d285b7129500ae1ea83d30056116405c80e5124606941eb40e587a60f54015845908ba178c05c83d700fe069c0d294bf12e226440cc80f50f1e25f205cc3d307aa00ac22c85e508ba139c37e860f0c02008401381ad0d9e03941eb81a706f252fc02c87a10d66032c05c825513de24ac4d39157034e0f4c06189c11eae0a147a540e587a60f54015845907ae0f4c1ea802b08b2139c22e8027035a1b3c072860f0c021abc00786178d2e07663dd8a6081cb183c30086af155e25ac06183d7001e1b4c7a0402b8dfa296c37e8c5100560f5c0d380e480571bf4628802b07aa0f4c1eb8f571eb23d6c32686210eda06941eb81a713760ecc01585db130e0e3c5468987034e26ec1ea8f5907a63d5c4a48bff232620947a28819030e06d47a385a9229500ae2f286170056008400c802702164dc40ec810898a31bf43dd8a99133b16d49f8497d933a25c44c88fc1043a25f24e0ca9f01ea2702615c5d10a992ede95d920704b2429a56cc6bf01ee447256bc5b5156f17442f346fd8dfa10740108019013929c6216844308724bf2527c5d50b31285620f842b20a90f6638983d8857f010c15f43d987a60f6471e46fd883a1bf24a2ca710baa285237ec94509e20f4c4a286fd083e10b479183d6946b10dc82f46fd928a0f5437e8f2507ad1bf64a283d307aa1bf41ebc3d707b217942f18598928b25141ea83d3146a41442129052946b10c420f905c928b10e44a24a1587aa0f649a1499581864c6a4a5c5d326b925161ea83d3087e10b497d4915808a371247fc5fb0c0a1aca479c04b268922ce22a885d8c6a21b2404c66711951e4e38d87868d6f50049b986b68e4b014c92146ff8462510235bc769236519c63db8e8e8be710ec9204545a36e139ca0845218c7e220a285c8a1104220f2176c2ed1fd513a6327867089af1dd4392410387660e2c15e83c9020621e21e3c0fd1e310d5e32f867a85b30e8c2da9462857f18bc4a54205807e18b41024223873e4d447c886c6840315149ba41f785b206fe2888d04837b278c4f2834113c106be13780fa819309bc6c8406780ce07dc0648091037e18d431887790eea1b5c15c880d035e0f1c20f8c80835f02440de81bf0c6a1dd43a08d4f0ab20802033c4e903ee032404881bd037e18d431b877500ce06bc15f82b904460b6c0c9914c857f1dd431b8635037a024406481f709d206fc03381af05b20ae4111c1f70eea18dc31a81bf037a024406484e900ce06bc3c88356835f48b498082b7057249ec1438255101220ec5e481fd03264622033c6cb083e0afc91c931d056e0ae494282870542095489881af00ce20bc9a08223062a06348f042bf8a1a1e4415c880d040327dc6a541f7819202440de81bf0c6a18c431b861b0ef21dd40fb92dd24524c2c16c84d725fe0adc15c828704aa07fc4179341101230aa0fbc091037a06fc31886370ef21dd43aa841f09d24b9c91a931905b2142c3dd8a151a0503260df86350c6213a406492b1083e4aea064c4e9012206f40df86350c6218dc33a861b0ef21dd43aa82bf0a42481495a879105b20324902820103fe429412a81f68a43107c90392bd0f22142a274c65f012219d48a84357901a285468641f7919e51a4a4b8d0c812306f40df86350c6218dc33a861b0ef21dd432f875503ee0d5c274841f0a4217cc285809115b117ce0488a4e8a430244831450b8086143416c88ff212113a632f87750ef2186c33a86370c6a06fc0de863103ee1d541ab9045202a416416c903709d2032641988f3019215643a08d070ae2353a274c88f03fd0d5e216843909d2142c1ab809125ad142e048930089d3024491143578eaa00d416c8203105e20cc9a088f30dfe17cc04892ab056e0a1c9388061044907de3aa81f706ae413482b87bb083e41843a1853f1a1e403418a902e86af10e4640922926161eec01a8c6706ad07de0fb842d08721e44980874127a907de3c890590e82107c9ba9062837b06fc31a86310c6e1de43ba81bd03ee13a451a8439132a2452274c1f7037a18d431886370ef21dd4274850b128a48a2285c791245a08ac93d44e9837a07dc0df86370eea107c27487910a1648e411592848a1719d432f915089d306fc20f81f70c6218dc26b923504564a0226bc74121f907de3ba87790cea18dc3188635037a06fc640843903ee107c218865f078e454497343c78f224bbc45992e883ef3eb448a41bd837a06fc31a86370cea1de40fb83c715ae022c5bb43c7837a)) (q (ReplayFast.packedGroup 6 0x37e4bf893d0c22180c00b80250b66179406f8a5d0d5e039239ac1c114721eec513452b8c16007c624451387861b1a284c5b10bcd07060f181c0891b25d406289888903139c2f3429583ce1c4c249852683830704305860303c2144c0be829512da26d4492839509020d740ca89a513620ebc1e4887b10321b8c7d189c7137a18940f387e30c4214aa240c1c103c20a544b68925136a05f4289860b003e270c24089bd1a6226a406084d5214642e415a84e707860aac4dc87df1396100485b448192da005c01480c31f4616b423284c9103a227c240869303ce271c0af814120f50a560f085130382123414a891f0a1225420bec017004a0374698817c8a130e2c284892d288e25ec52d89388a13173c1d983c7079224c443c882314b60f0c0e78939055605a44ac4295803e00940f081090382144c4bb848d07660e2c00b85091a6203744408735131a25d414a8bfe91030ecc31281e711020dcc34986690ba61ec44ce86bb09860f2443f88e90db51cd600b802902be1cd407a8ab1141e0504060907a8e6b41dc86a80c102822842284c01f004a078408481c10a2625dc24683b3002e00a4517815f0a1228c44c4450987660e2c0d089930b4a1cd44c68cc10b9e2ffc2328f550a12435239ac3b3071627ac4d687830e6a283a4c9c9930f062ac2518c38b189e2a82517c6110c0618940f383a70d6525de1ae848d07660e2c2da81e1003e00940848977123e24e44a8897b0f3e511c1b983c910f2208c15c9101296624c24bdc6f30e2627cc4aa497786ba12341d9838b12ee28bc4bd898d19223f0a517c3b307160f244f5c3b310f221ec411881917fe3e8c54d49ad87660e2ca238713079221e443d882310322ffc3718ab092ef007c01281e1021206643058603002e34c406e82b912ee292465a84e70a5719ec29549778332182c30182b91492139c33d852b13c631944f5452b83da1ba2246c1e1002e07b4012897f127a0e54246835d13ca28f41db8a631f861e0c4128a5d103234c44bc80dd140a18940f381f501821884847448d927a25fc00b801f004a042453180f5091a34c406f8a5d018641da246c93d12fe005c01280dd140a030483b40f9891a03e2289c1c10a2626d41a689a48a2707044bb85d314b60aac3d886bb135a144c1a083b30a5526b64ce84c314b60cfc4128829103223a44d681e71ef22202515c343069a28f24bbc1c1133a0dcc3128615005225dc28185b50f420dfc30880250bc61664243846c8a27144c51e497786e6189419f828f135a205c4118976935b25e41a0897b0dc629124bcc97f0dc6299a4bbc33f051e0eb42958341127a2ffc531452b92722ffc520428f830614aa0e0c1c1145e078c4bc81e1144e26b449a83b3051e28ac40b428f926a19f47d18ce8838325dc19f801703e21894a4d81c106e60e241d38979027228040f08187135a24d41398333018228c4512828f0365339e389933e92ef25dc0f089ac92ef078c5138979126a0ecc1c78ce7140234c44bb8a2899d328046988a28838316d40f387130a4e1e1c29281c10a29339e0f089ad126a0ecc39a88791457208c5ff8a2a99c306941d4936c9983263407a896c996b27740608972994b26640608a1699330d0473a42fb92fa0bea64ac74d151127ce1a089f2990f131c9e14c8187160d341e44c67942a4142628c6191382197422c4c47862227725e7c01b0022037a567c2c327611f8e2d883e70fc6164c2914ac982ae220a015c02b08812b0689f853722dd21461288850955f1cfc3628854839705840e543138c660c4a54fc74d0e92186254cc5c90ec12a360608fdd29512a262ea87aa82cb170ca3487f914c20592139c5b50ba2179c0f3871311064cbc9ee805504e52a1e1d1879e950b174c2da87af12961ec2541c319062a497a53dd1c5062e46aa53ac9670f7624f2535c0d912b90296459865d0c6217b405241798136026401640a58d0e3cd41e180a50c6205e431086b10eea1c1c3d780850b224db2358c79f0b0a162c3d7936d085105e635786b104ea09dc935936d08521ebc2c281788c4309d415c44e98c42018411a85f3082613a2448c8910f861ee46964a61874e262c40687a10d4618624a5c6630f421a1c4a54a5b8e861ce24f7c65d27a5276e03c87dc93831a1c3328618937746e40058728934f03d423284c906511d4e2e8809482db05b43a949a380a20b241fe863f0f45218634480a908d9006600c8860858f006416342538032094a165c0190595057600c815c841b0064106499780322b22042c0190109264600c8a88930f006479b49838032265a472c01911c925f600c8a848853006421447f580321fd24b8c019295d25ae00c941492c300649cd44838032120a4a5c01921a1186600c8618805b006401649498fbe181423649458baa1d043d547f18092084a05dc0bb0fe1250602583f69257193c20b492380c610b417948f787020ddc17f40918cfe197c048867a91d71c54a4b48438ba61eaa37ec3bf0f610c4618886fd0456210a37ed24f045e4a820eccbcf17fd06760fa908e81730e640ce4019803202e40ec86fc8f1f21340e8472d8d36131237ec7c30f7e29ea0ecc7c303b11b3e1d387a08c2f0f14155460f8d7a1aec25f460981ee23da300c3b91a211776277845a87b3090c07e8ed087af131ca3343d58752070a1e9c5bf188d) (q (ReplayFast.packedGroup 6 0x256449641b18e860c6a012c38b036100861a685ea802f24944a88a6b056e522c15083c3124a180c00b81ef003e00a4012893114b6037c1558285059600844bf893d14fe298c53685af09aa07840c289b501ea05a47a388fd130628124aeca6b12a31ee43e18a7e926324c453f87b714ed24e64fe87bd125a27d249ac7b901b124b60f18020821301dc0844925924a25644964925926a504c49282b707824db249ac3a7057124b603b89630f8224f2492c1e519c20f0c15b48c78326247a170c1ed05c1221e2de81e48f4716fc3d147258c861c92430c445061100e6092803890b7019c42d47ff8b761fc235cc3a90d711fc631986310f35060e2ea818285a7134c16947e3885a28520c1c1831ab91e662d88ab6851f0d74147475b8b76339a39ac5b1265d08de317823689af18cc26b420585ba0812247c48f10c1185631b87f08c231a944ff45f7889a425a275c1eb1f8d12362e58f1c858b0e0c16243d5874e231a1dec5d50a36214454f43ab8baa2a7c3d7433582a2372218dc1f106690c2e1e18386850b24e451e41b1876636c4336417d8de627ca084c7c30f8225744ac8962820f030c426407780ee0e9c0be892d02120f0c53584e5036202c43e18106836301dc1d38109078607bc0f682b704f5042603b83a7125a05f467081e4820f286c42689b480ef005c012807701ba041c67083c302fa04243e18a6a820f0ad400b802500ee03741e18ce080ef05f453587c300ee05f4539810712fe06c414242d381ee1a72142ca050c22182c0f7869d078a039c07486c7037b0ae415241b182fa29cc2698a62820f05cc03bc17d03ca247c0a78151030e06540c983a919c201dc2df86030c2a1e7c39380d9050a041c3e183bf1479041e0f6830b11021dd40e483c30f4e06f408381b113bd0a1667083c3056901de15c807684d3172444341419456289c1a38a2480ef05040c9819904d20a14169891f00ed0b4e0f6908f213a08ac851428583da27744f489e1018a423c83c82d7214509a60f881ed284505060be8017005207b413485c30b7601dc0f2873513ba27c449683a30f32057c0a0892484d305f40f781ed04d20f5403b81e520f2423c39a89f513ca27744f4897309ba1a74074892d06e60e8c15289e113be0b5c4a8426982fa09a40ca8187050a278c4ee89e9018a0c6a142c603002e07b439a831100ee053c0a883fd050a031452e8a29126a0eaa142ca13140a28445008a03126a159427588810eea285a134c17d03e209a40f281950bed09a60be8ce107760ef40838a49029e06540a8818709860ce413482850eea1fe2142c1ed03921f8c4fa89a513be27a4062884c84d3180c30a828483631ffc888417d83c606c44bf848d12b229dc0be826905a5123606080c3140a34c452e42d38c061d743b3876d216642c43ad90aa84d306c40be85b50c2207bc0f881ed056e279415c83a71a620a0c3cf869300760f0c134407780ee12320d8c17d12b2182c30181ef03e207b44b383c305a60e9c14183870cf206c44bc42d392b207843e089d1194a0b4c55c496783c22564305860303da259c69882b50cf21ba44bcc7c113f5259e4ac89670f82288c4e88aa712ef03cc4bac4df12db3c4c7d149678f822662374c6e90621256616c80de909b2a64079884c92ab40a4117905e926b0d340de433586ba0cd2180c93514650706a4085e6804324c401085d102171d040e040778182030c50540218f76008406f893080432b544aa8959073e24b44eb83b30b9a042c1808817104619b40e78a5302c2008403b430195563e8c4b3410b92b20e7c4b385b3125a174c305801f03e207b44988a5b06be294c2f3830105fe042c3f081c109ce1dd49f68a71152d256650c8ad50ba625540f6893114b61e945298acd0b5225b4555883d102e208c336895892db16cc0f085e7157a275c2618f5d12cd25660f089d692ab1eec4cf407783e207b41ac8f8506e60bfc0ab8076925b069c4964951876217aa49cc7bb14a524d63de8a3892631eec3e08ada925b0f149b64925a29241e412c9174923f170c1ea48819102247c53d91ba923f0c74541924e91034aa454191c48fc707b4623473583da14ae84e8fed045a423a291d21124ba08b48214513846247ba170d203206a08b4927414193c205044b941c18c22182c3d785130f55042e17089d68213286c308860b003e009408586c715b2298a06fc1c101be0cfc291893512ce04240f1818f06ba065448f893d12720af454889550a5621e4411866d12b2174439a452b8766320449445238a461eec29547358b6213e499f87770a9d14ae29180df067e070451c81e106ba0e2c4eb8a5307660f2443c88231f862af2291c1c114fe037c19f8a27072e078c0f0835d032a25fc4da89e5147a0af41db8a9114ce298c07a85cf17fe1e0c4128a5d1032141c05887e31a7e295a06fc1c114ea037c0f1818703c204e439a81c10a56148c0e080df0272078c0f081870f7614ae0f88a7f12fe26d47ca88171046298c5ff8fc3075a0ccc51e40df8e6a070406f8a7f12ce0784291c9d70766148c1c583c90682296c529452390f2208c5ff8abc85c3087455e410983c2249206fc73503821eec00f8029004a24f40f181e1136a037c0848a6301ea135452d8a3d043a3f0c03f8825033620640c2897909f21d0429182e10a561d4a072c0f51f69) (ReplayFast.packedGroup 6 0x420422f40d181a2035c016493f927e27224a8ca790aca29a2269c7b9099e526c540896903ba134c4ec49478f862a0249fc56513a524f649e8ad30aca2b1249ec55f0aae2b2a49dc9cd0aae272249cca6f0aae29a2499c05527da514435c492d85921ae2439c7c31301175e1e285d68d7b16742cf8aa289a70ecc55f84d3127908fe0c1823e899f1f0c3df8a788977134453243d18752170c4d1891f00aa0a2c1fe863b0d710a160259450847f03644af4183897624fc0f089b7030624b42d4819f099e0f420c1c4bb050a12ec53485b1030629bc11f8a59127e158453c8a5b27e228fc26186bc899f12ec11f8a59099e29920c1c9330976060c4c081df127e26dc53281d1076e287c51f4183897624cc0cf81e1127e26dc0c18a690b520f46532836d87a20f341e781d101ea173c1b688728307060c51f86bd8d7a2992499c4bb047e29642668a64924f0c742a9492188d2037a35ec3b703a112ee3e084ba8b0717449fc44bb83c208fc25d8a9513a625942718939157512ee11f83cd079e12ec49389470766254c26685cf1266174c7e083c3291224ec15586bb1242256a25dc1e30976160c4a886bd10f125461c789c5076608fc4a883c90f7624f42e98fc105b2290c1a08a2c8d7b078c25d86bd14b6290a35ec1e309762714411866d156a213c4a282ab0d760f0c51080f304ba085c4f644bb847e25441e683cf0ba63f0449c896f13660e3c4ac88790d7a12ec2e589cd128a0aac35d83c3097a03dc4d54959875e0f243dd834113b20b644d744bb879a0f3c25d84b901ee1aeca4489aa92a3138c26a8a8a929b4f543ee85fb00220fe24a5c3f90e6924ce4a98871126524f64ec81d1157d24e61d981d0925f0fdc1fa8011234d074607a81d0924312e446a866c90e303f40e845a589da267223ec37f06f210a2219c3c3085108fe0f0847d09ce130c219823f124e26fc4e285a50f7627622d2c23f086621c44b783cb079a0f3c1d4946908521a4c1e189ab01ee1afc25e88a5113a11ec2d287c11392189449048e38b6a179a23ec8e3125e24e4219823f03c226fc23e8870927316cc9f8492f847e174c2f385b703c225ba490c9d303be266a471c23f03c2249a23ec4c9138910ce11f828583c226da11fc1a1047e10cc49f88e30986139c52f8a650b9e0a1407a8a1d03a20f0c1b6842908fa0ea44c048e3933a08fa219c23f079a0f3c4ce84c309ce238c49c894d12a6173c14289330786522c21486bb07520e9c25c8921125e10cc452493981ea03cc54e8a2110e20f0c4c78931875210a2471c3b303a22a744a9858310e30f2c1e78fa30b5a26520e8c3cd079e173c47181d088fb0f2c1e883cf0b5a030c438889b09be11f22c1c1e3131d073e0d083d1079e160c41681ce847f24e43dd893d0b4e1e240d083d1079e24b449f85d3126221c440b823f0902297a49eca690b6224c49f884e7127a252c26384d51299252e54e84df12a524f652f878903420f2c1e883cf0b5621c444d869708f524e655f85d303c625a44d08a8107660e3c3c18aad090316cc24049318b9e2992439d24510e524b60f1898092530efc21442858b9e03f41e683cf098612ec455882d2201076e14281da924b1a8406f48cb8f6e3092404c5b50fea1e843cd8373074618fc9d486848feb124c1f447c98b5a23f23dec5390a6a472239bc7210e3646da156c24905591c0e1bd936e8dd3472429a91ce8d83197c2f680671f75080e16e820287571b7c3ac86c084071c0c1014017802e0eaa1dec01707790bee00b82fa82f3005c0bc4619802e2702305c017153d180e00b8c508a47005c4a54483802e29820b2c01702c910a600b8a848623005c4044019802e0062163c017058d094e00b825282bb005c0ae420d802e0832180c017132d021600b808485c3005c4c84285802e261a0f8c01712f907be00b842883db005c3fa41b1802e25c20c8c01712d5050600b87c88217005c4654109802e120a06fc0170c3100b600b802c80ef01aca1a4029a8061e7a00fc057010d005e00f8109002d007e00b80771279005e49880170baa042a00bc1410c16007c3f081ef0322037c498895d124a005c00f802903da296c0c28285068e29b429b9197045646aa06fc0df124a005c0d841ef83c225720d8c19305c10646492801703da481c929822b253905060ca80df924a005c00f802903da037c0f781b103e20dcc15581850eca05040c8877903910506492801703da0c443ba83050282480c180916a83e306c400b892503e205040c7818d05c107c60f881ed0a2f0d7c17f41ef81be249400b860b0c0607b40c786790621037e06f892503da005c37440df924a005c0f680df2292456c116822b1ff606648b540df802e07b428b919701be07bc908877b125107be092860b0c061d9c5c481ed002e47bc0358a8f2426195c36f873681bf07b400b920303de1dc4182921105b6037a28bc51703de0c060f683050a460b743b380df8602037c51b41ef802e24a43ba8339110228f452981ef0f7a2932494c60b0c0619e2291c925002e497411592a68a2f249400b860b0c0607b40cc89290a2e148a494c60b0c060b7433c892906be07bc180492986be289a180c301144d00e6288803f007124964928077125106c61df81b0924b24e44f2431ba9260c6c949822d20d10c6e11d822f205d0b2e1d1872683df)))) (q (q (ReplayFast.packedGroup 6 0x296c30187511dbe388c731834103c20f247d78cc88ea307843a8897517e2310414a8bba8e5b078c0834695874e18922eec17105aa17743e08c4b1bf225dc67145dd85aa076408385b50f82312c6fc80b907aa36ba16ac10703b205c474a85dd05aa32cc74f80f50ba610cca44838907521aec4398c1e85ab17740b88e95020e07640ef8c1f0b5a030c2da843307aa0e246c28e9f05aa11022eecdd70bba3a5436e8cb28bbb375c74a810703b216d40b983d5183e02e46c245c79dd636bc6258efd19c603d43e4448b901a07ba187c0f70055097e0f7885483f721241c583b10486250c24540d581aa00b2083c1070fa507e61c7838b1801059634a81fb04bd04b60fc81fb0bf1041e3e1817103b204b408384e5183e3a7c3df85a31d6205946c288fd0e5a03d474a85dd196505960ec816503c9041e3e18c1f1bae041c6c282d31d3d041e6eb8c1f020e34c40d383c501ce1d9474a86bb061e3a7c70885c701ee0e5401545dd81ce1d945f9895682cb203407389570ec900660038018825b1f0c0b240e192b20f0c1d481a51e8617743fc94690e0e1c4447f808511ca4f1409682cd01c2247a2eec3a90ff22fcc18087070bb92566406848313161776042873f10a905960ec81dd075205c465985c90f7e1fe4a348eb10e0e1c440b28d850bba375c0428e9f278a2154725873f06023a540628c648bbb0f1c74f41659a621a8c74a81ef1d3e17740b28dd692af1cec0424261818a1a6c13049538d7e4ef2375c6eb0266140a4a8c6a90d46037a083cdd7183e32cc0838d311d29216e35f8c86903f216c0f744dd842e09720ecc81f1d6613741e18951103e05c40f18c4d071e1f04a4586851e221b0c77f874303c207bc73d854d19ca019c0ec8bff043a3bb4411887110f23b5c9ba83c914e20cfc0a0878689bb207c6fd817112a23acc0f08ce501e6078c62687c11e22296c73d89751dda21c476b890f1dfe173c35f9101043a20a4458842d098106de1ca81b6820f13740834951903e3c3c3e18eb2928f1e043c386c1012124ee63b80f51b49207e49d89470f76207a4a3c17103c607843dd8a5b1d3e392c60f839d19660edc3c1821d1d2a21c44a38e88922b24549d149478116349a1a7cc01069e312a3e9c0d902e1180e1d886028bf31f4c2fc493f8b8e3a7a3a8c751190924f649e80c501862f7a49ecd9f018230e249dc93502e107662e994891dfe1aec07a85cf03b124e607a8cd892672ffc6d2492d97762ffc62042ed878609246e480db074a069417682830bfe3464029821285db06941d280db1b920e1c17682828a9b0ecc2a6490f89c61354762450b8a16246200cc019121d1e5600c879489d7006427547d780321f5a3e3c0190f8d17e600c85f88fa700643e947cb80321f2a463c0c30d7921ce2e7802a8b4f173c07a802a8643169c37d832090e316cc27393f0903f1edc758475181e603d46f746f188b2199c61b46dd852a3a7a35ec0f3023a1fec3fe8823113a4ca43b04603875e371a2facd1902d917867c881051bb20b322a6c3af194505c60b88ba30f822dc214ac5cf0bb905c60b881e30a9905c65b881710bea2cec14a85e1169d17d62a687bb07862e9425dc3a708510a565b8854d14b62d841a08aed071e0ebc0f08b0309760f220b8cb2d15da153452d8b6116e20ebc2e985e1169e0d040b88b3b0f760f0ca4586c3174a1ebc0f78bf30bd62e2a0b8cb710a9a296c5b08341057a0e3c0cf83af048617ac1e48b8b10f221ec0b888190f1215ec3718847174a2e6c09c8295133917865b8854d05b21eec5d2454d8a9a2e822eec6bf01fa440446a8c868a9b1f0c5b8450b802a140a267c35f1efd0c3e331872f008e088c2b882c3061d12ee43c882322022e4a23dc6670bb90f3e29186190a9508fe2ea823e8797175427c85bb0f361e8438e823f86e60de400b94b50f61060e31f83f480330064267823e813316ec084879a8033153400c82ab0bc20eb41e184bb143a21c453240198a9a08fc3dc8019013206b40c181e48033026411f85a307960f3c54084bb127216ec0f3801907aa1a4c52f8a070a1611ea25dc4bb047d178630b89b68bbb1f843d9859d80f2108a2a6c7c3047d134e0f787ae882f1d1439e80de87a323fc39743cd8b761e7c3cd83750d4e1a840f882fb273e02121b6c4ff0de1074615e8345023d026604c823e839f14e49814165810a215204cc09910e5034638d8e5681331ee4269894701a2026206bc94528d2199406b40d181a224f40b987f928d224ec31c87070c324f140b285e1039e291c1db81d112ad073e0d0859d0aae0db44ad4165956a155c55940d787522514180868702c90346a3487f90c72133c03e8687128901f6305801715120f0c03e409981321f0c49c4099813203441d489330dba24b448f40d181ae0f2c1e680d081af02640c184f081a3178497d409981a217540c1809907a2035c40f87f928d22514388868709de180a06bc3cd0796034404c83d11f9a1af429681830bea25440ee893f0b920ecc0e781610aa21d442ee8199032649c496b9181062a105c1a98a5081a3175428081770a99026604c874101a2154204cc5d5013203442a685510b26035a068c18101a207b60c3891e81af06942ea85c30b3213fc3a681ed01ae231c24a908108b9231e48f814f0e4e1a9c31f8f988133026406888c681af) (q (ReplayFast.packedGroup 6 0x122a18fc4f911990b6e042948882770e743c482bd02761bd416d86f90f9e0c7c12384ea815b172c0564207840e00b24afc5cb291d25761d184288ec3512c3b045258b6214924adc3b112870d1c1e4490d818e243441e493d8b5a1a6c063883d25aa0f5a49dd3050872419249cca7118cd231e2d688c68aef15dc3c74933834a0e94185492d8e82210a495c7c3183123ae3e18e948c5b1f0c47542038c5a080a48ecb5b018235c248dc7b91849243e3dc8eb28e8b1d1460d48fb86c61102443c7b91b151ac61cf87150ae2203435186b0854f1b1415343818cc617d2127c24f110d0c0e1c083770605014e3e1805291d71ee474d48e58c2e036a466c5bb296e0f2a461c38d07162c8a27fc4ff13cd221e1dd938c90ff2b740638af690e72b940628bd890371f1c3f3472d8b8651a447f872c90031f5c44647d3907a031c7ee458d818a16323e4c6970d3635ea3d3caeb107a2caa17ec2fd018603145ea42fd85fa2b822b1c5630cfd0d36272834c8eff0d7c47540db81b630ea1a7c38b069d1dbe06a810686271dd418947518c7e26ea081c34102051d261cc8a8c817710e405d46b7886e1ada3a2c83d1b011cb61d181b10f3d1ae605883db118519f614a8ea28cdf1efc6ed44e985a6362210ac7bf1d45014e3df8e98809f0854029804f123d10ee21d84e884cb2cfc07e8b968413099410493aa805351a42e180288c530b6c2888e028c2708cc4954397872e37cc07a8c88857f11e415f402980522542204d0ed223208bc87f4163a23240f408990aa811f023c204869302c5183e07b8c6089a303cc268432386460a02303c613253d17fe3c384590aaa117a20bc785082e1e1a2b1c74500ce19ea2aac04b0efd152e58a854a8a3715e430744078bf6101a269c5ff0c0e19ea268c0f51be9123e07b8cce882f190420b427b850218f413d442fa37223ea1e7c1d116890e5e07b80f319a90d3e1cb839518490a5e221843720a5035606a829705a31f0c3df8b74852f03541298d310f862dac30b9491051f2be459b827d852a2db2135c46501fa10ba129c7c301af1ee45bb40d581aa34c406b80db8f86158a06bc5db0c2e035406d81e481ab035427c87c301ae158c2ea83a702ef16ec1e5879f0d461aa43868109079e325206bc0d509f2176c2ea861729221d0415589450a960dec1b9837d06fe199414b80d701be221ca5a40d78e2e1df43188637056e09f206ac5db0f8603542b180d70cde05dc12981e482ef158c33785d509ca06940b994690d46146c30584d90f7e3a8c74c8629196d035e3e180d5143e158c27280d70f7e3a8c7558e4f1c2a13446118e4d102e207441188011f8632dc13585d681af0d3c1d385d5034a170ca3484d30b321aa403e860b091e15540c381c281ab1f0c2ed86170556079406a83f301ae0b4206ac2ab06e625143a094910baa247406a818f02ee1e140678673051d094e0d380e71306094a314c465085d158e3df87b91d710b463dc85631d59094e07385d704a60b449d18f0889b318a426c8cae8c5303d407b8c7c8c1f0e7c9ac451b8baa1a8c35489830c16146a251c5870945180e1d783b11669177603387868b43182c54442538bae1d940738dd905a2094a163c5bf058d159604283bc8a9f16842d18c2489b303cc6e9426784ce066a1a7c3a70b0e13fc3cf834f0f41134674c80c318450e461c8838f15e50d3626884db170d0c2e124830a829b0e9401680cf029a070a16ac34d05aa2c3a1a6c34d068e2d0a147c7af0e5e0df49a441818bf617fc2fe82cd23f9035e0c080d683db03cc07a8dec81ab1d042ea83a5034a171c2a7826301aa13fc28080cf038605340168961015e075c1c3828f1fd506060c08177019e07b2269c6a3281e1ae224fcddb0aca37520a3c0470f61036e0ee8a1f0baa0e940d285c101b63724466814d028e061c24f83c329121b0c17687af0d56182a24fca1f0baa043426984d906fa17743d3891d04c6127a2eeca89192a1d242bc934889b31ebc3d89479184103561d2814f09b203522e3c587235115e635586a501bd134e269802c893f13c4252849f09510be63be82f90f09076e1e081da8a9b13fc2a744d392c24f92011c0230a02493206ac1c3019f033c06a434f8d521c9a06bc74101ae154216ac341162109861ca878283f313bc85440e18b860382083c34f0e5a0b540b88261020e076469881f90f921f0477e8ce30c5236ba1c4c0c11ebd07e669885d305b22fcc4388a5b03f2243c2a683890b8e0f242bc862503ce0dcc35084d28b8f15342e380c10bba3d7c64983411945177671683411cd9171e6b383411ae915e643c887b10fe208c40c88010af2030433e811d12723bd22bcc93318ed0e262a68bdf125a3004607882310350d3e0f0810685ab1cb460f8261020e07640b885d31a6236140608e9f09aa07846598f5f0b9e03d407283ad11fa1fec3d885790c1d098616a86030ea2076408385d30e5a0b540b8860309be1774219948907120e8c1d386bb0fa609841a78fa312ea207447481e10b8e24ec34d876e84c30f241b487c1189609846d747d390f620647d187c98f82312a3a8c7c11dd5180e08385d303b205c416a872d0c060f0c3d794890d8607bc3888f870c76019c2da8959127a038c3aa85db27e21e1c2768199083a0ae48588fed12364292130cfa31ee20982301c2d903f2) (ReplayFast.packedGroup 6 0xa40b980f101ce1aec3e187bf1bb60a642dd83d51b121a7407680e91822393a014c5db01b600343fc94690c7204a41e18029002e041a014c1290786176c06d800d28d20b3c3df87c3025a02c4027824904ee0a9c014404f8f863a8c16885db01b651a434987151b1202ac7af8053009e2432096c5db01b6247c2ab8151127502ae2cf80c505bd013e2ed80db009e0b4438a8ea301ea0f0c3fc94690c720ea40d282fb03e21c9c42a87db1a560ae47df80ab081104a62ed80db0e2a1efc3e1867d1bb503c63e1872881db0ed415e8395033e52a40608243102e20746bb884f109616043c5878d277a0a4412d80e901da03c40f58221084604b40b0812885bf292c76680e4859b0f1c5cb41f3872a0b3c0f9872115a20b7a0fac243107a0b3440b81f51046440458c4327857a0edc193493581ee3c52439c7850f0e19040f742d38a5a0b4a435c5571ba90b4e49a855707260b4c60e485190a221ca25bcb37096e2be2187cc071c8a0c3c72347a5871621aa2e3c6a70d42182a0d4c2ab06f606a41b98741128a1be42e387110f3d19463e18938804300840fa836905990b7e16f884685b7242419040278786009c3d28f2b0ca2190c16d495f927a35b246ac93d18dd1b861e38be282a7054c46a86e08c570d0c31548878f86221a386c7c30e19246e3e1891a8c570ee4315447b88f61d924accbdb17f207d45e3493f8f723a3a49dc7bf1d5512e62bf84b892731ee470b49359d3e155c74e40179e761b0c00b490d876e0ecc727414986b2052227fc3b300410b361cc890c80530e94014421986f208620d4c73d09fd05661678158826b04d4166401980620062014c1a50051008e0d48022840700fc101487390e6302a490cc5f02d2344a48ec195123d243e4538cb891d71ee475648cd818e2c921b8c2bd06e219b2453cea5078e3772448c15f03524ffa248c49128391d163a28e9083b70b8407341559f32229a0a5c18702aa052c0ed486f8cce204242dd1c10a6e4ada401d1e70a6e4c4a1a2c0e716fe1a1c0f342e3818e0af41a282e28e17171449f44ad8dca12b22c6cf4303c90f0675981691ca10e4e6c185571b090c0e2c6839318e5052616182ef0292093e0d5824e837b1c2c1af83c10846061c18181bc8e171c2c4014851818624723e2c3991fba1f1241bc69707ad1f8e49c8a710fc628d2401c719010a039a3e9c587289d1e8e3e187e48eff1efc6c447158f861efc65b46dd81fa03cc5cc44b781fa2db20acc66f01ae1f4c3e18159121e32cc1e986dd11d505663dc87c302b21c5425b862d052a3a9225bc35f096d1c561af87e5096f1c5425b41598f860f4c3f280d50bb6200c1d187150f4607943bf815928f9200e2b487b9078e362a3e9c66f01ae176c06d87c30f7e32dc33ec7d30cfa014a3e9cd311b120f1c75147ad81fa049a3a4c3c716d919be33787c31b6d19be3dc80d70bb607943378f430f863772337c7c30cdd1bbe26c8b3681af035c3e18db70cde1ee46ee83a30c4a185c6ea86b18aae041a303c7b91bb913a62ec81a70d61035e06b87c3168a13a406b87650f86176c2fa8f210e7624d470b83a70c0d13a606b87c3168a035c3e181dd09d10b3637782cc8e27030c0608d648c0f17641e285e1834e2dfc12685e08beb1efc70a44e99ac22fe41698e0c87a311ec2988a9281af035c3e1874909d20f44376825287a30f4488784e507a2055c3a485db09d20d7c38d8027099e0adc44880e70eca1e1c331867b08aa114430343d187a21d24274c39f0be90f463a481070dda176c2ab8b6f126a3ab206bc7c309d207741e8856901ae1ee4389474981aa185c274c1dd0e521efc27447298f7e308a274cb7509d23a8a34ec4e50d3917d61e281a701ce1d940238663049a17d2389cc2505a6362a386c7b91ca115a63dc8ea48abf15a42af855d1d191c1e23293e68d6316fc0fd8bf301ce1d940f78fe71f490f461d183c50e2a1ac43ce80e704160f4237bc2430e911bb61e286b08dc30ee49fb4337846a43aa0bac3bf0e860d740ba83368c570af410b866d02d23f7a20ac4a7082a0fc449045f98bf2407c924823523fd0cf61ba833c802b005400881848bf317e4117823b206117e694a822d20d5170e2e185f9046608f481745f9a52608c483442978bf20a5c49d45f9886210f421f90548b874bc4826823524d11646832842b20b9162e02a83f88af73f9c7a98728879b198c06f42198b16164410c943e877b0e643e9436d89f2293a193c169064e19b21b2c75d24250bee1b283cd0d421a9c386808505f50d9640183cd01321c7436282fa83f72fcc312871303ce0dd41b988370d4207bc06f87ad0cba1df20d9c8190f8a06cc2bd81fa858f0b1c35086a70aca182c387836c858f16fc3768803058e1c7c36283bc84bf51bc9de421b87862fcc10d830106ea091c042885101bd091e383883684371814362825e83e31a8435381f08433148c3d7404f8752170ca36804e83a711944af41278d7e131c23286970b561e240d085cf0772321c97b88a511560d941228247113a242c437882d10ae0f5ca1b8c5d03a6097401e862b0dc2049c10c821b0bf10b8e1ca8e4d0dee0b8a3e7c4c7286d1be62a885c70c321e820a9c0fd10b505260a4815300591bd69e2874306ba0b843c0448b8ae21c541af86a309161e02275c3c312b21614a4487af0d86))) (q (ReplayFast.packedGroup 6 0x2fa2076c1e301d905d62e9816d0ff205ec3ba87aa81db19d40ac87bb056e21c4339817505b205b410780ed19f633b45e1893d19f903b607183af068e03b45f78be717aa0bf40ce40ed871e0f2443d8819088236ec0768d5a82eb0ebc6808bf71bd60d1c552415982b2056a0b6c5b50905056e1e1868482b3255ca454155801a2dcc5b1834116a105469ea93750cc21e120a7c1990f0d05360a683eb25e61d8c995414d8de61d641f5876b25e9047624a941681b3003408e80d90f762ea20a5c3bb11e20bba094c1e3025105263db87c11a5904a608e87bb001a05243ea80e10251052600680d9001a2dcc09dc00d02750136006804c82771f045d3412983ba04a2049c41d012504a609d87bb025104ee0f1811c826300345b941298252078c00687d4825304a40f1800d01b22cf2094c1e3001a04a406c8b04825304a4096c00d01b104a60068b95052a0f1c5c68d31165d047600680d916e503c65af80f51cd503a61788af881af0e7c1ac824f02920b0c48382ef040d02ae1e28f21074e13ac3b2873b015503560948b0081a32c240138c8a8033134400c40cf89b212da055c5d90bc1014e1da813a804f03dc0798cd6801b1f0c068800d004e014c05581731e863232055c02701a207743f2405381a2176c06d81730e29009e02980cf004e03a488780ab292213ac1c940ab804e0354029800d01ae02aa067c0d500a6034400685db04aa009c27280e907a6038c067892b1766031406b80e7037a0a840fc40cf804e014c07485710d26035400685db0dee19bc06781e481d3009c02980d1001a323406780d6804f014c068800d0bb619443f280d711ca009a06ac05301a2176c129813115f2217c57383d3221e15c43768617033e2dac5b78693164e038c083870b09b613bc5b680c71e7e1c1a029c0d1001a176c06d811d0e2a03c41d1910f01ae039c10586c30d8a014c0d8879d0d26085426280d481a30344272812d038a176c129858d026103463e180e9025a07142ed858d01a203a4096841b029a003433781590aae23ac0ad80b1109903a63e1800d0ca2034409681c50156038420d40d181a204b412981311e86122c07440d18f86052c09683d304a6003406883a10b82053c0e180b102a103460a5812d07a6246c0aa88870ede155c2ae88eb01a224fa0aac14b025a0f4c129800d01820546426866f029b5244013c0270d6223aa0a5c12d038a0034328821b02621f0c0554131801a1f0c5a2412d85a213943e1812d0bb6036c006811d221e106c09880d58efe035414c41318bb6036c006811d0ff21c3ca3481a500a60e8c168825504d21cb40bd88ff0cde094479d816d10a904b63e185db01b6003408e83a321b21a4c698910f05a21dfc09880f1029e247c058884d025a19ba098c6f7093e04b61638298823b1f0c2fa4105861a35fa076c0c1033900ae29c9003234208d48ca402986821e9200cc6dd16810036014801900560034067c4eb04365244083876501ce1cec04280670e2211ec06781d510fa176c277834d10b5003601480190056038400640e98f8602d65b68b2715ce24f45b5402b8f86006401482cf016a00aa067c423017f063c3c340b58156185c0838f2102e60f1407387650bb2069c5bf83450d1e02d41d38cff0262041205ac2d310d502be0738b7f0d1a1d9439f872f068a185c2ec81a70b7e13a43cd89170e0102ae2ed84e509b204340f280ab056e445a055d469075213bc278849b0602247439f86730f0900ae00c8029166e2db40158af90c2e0d14083855716dd00ae14a83c716d634c459340198052176c00c80d50ede02bc3b280e71e421cfc39d81dd1236168c015808508f6019c3e187b9094239440ed82bd01320cfc0cc81f30156157422f893e815713bc278857911ad00ae00c80af03ba246c1a780d504a61f0c27287b9094200a430385a3015e039c35d87650e7e00643b785c504a6176c5bf872f0ad21a3407b802b0c5a16e405880aa815f006406a8029059e1e8c05f87c30f7215a40678933015e04d424c8825113a0e9406a80b50941033e05f87c30ad21ee41298029155e1e8c00c876f01aa246c1a7854f0aae23ac37a870d09320edc41287831032157431681b7108e24fc058813907ce23240aa86a5041902d619a80b5093a1ae431640af874a069412483c3278a3f043a1835d02ea1f6c0bf85850b1e0214067814d04f60a8405740bf8f46006406a82530f8613943dc8607109a02c400683a5094202d62de8470803300a400c80b503ba1ee412987c30bb62394073888712361a7407480bf094102d63e1802900323c843dc8e5104a6221c07386bb016902fe211818f013102d630380ed03ba246a00cc88704a600a43d185c90f8613943dc8a7d025a1c340a582872922041c24c83c10ad220a4413811d01ea087445888af017e02d400c872b10aa1aec7db401981ea17242468e75055e0c9c00c89050661052e3d188870f721f0c453412d8f861ee44438a1f121e1bd42504129891e320a08ec0f5023a48c40e640aba66a06da04cc6c305c2207c3c0404f83420dc2014c5db01b60b44014817301e2168c02781070ede175c07487c309ca1efc47e8d88809f176c06d802902e603c43b280e70cc61764296804f0d861f0c3df8ea3053216ec04c810907aa1a4c6c484c500a6157c0a588c8809f14b416885db01b6) (q (ReplayFast.packedGroup 6 0x1aec6be8243020d05ae0f082d902d62d1c64780f312ea38646988e1b078e358a0b5c1e114b604ec1a087a510f62064371816b15f62df4012824d020d05ae52d813b06821e9443d88190dc621e441183b503c206cc0b5802501e6070c083416b997e51646384155839a055461985b502d630c416c8bfb03622ed460b8ae90766296c9f8813b036e0d043d2802517da21e461680f31046070e0e581a8836f086c27641b183c207320b5c7c1182d05563dd8c168277390c09d87bb1cbd04ee0aa8d6f0f82397409d8dc1043603847298c09127a395209dc1551ade04ec64e83c71ca9055609d8c9d03e21f0472e8b591a6205b44068e5309be174c0ac873f1b8209ac72a413b83c207c2098c3f90a420fda057c12d02d502ae098813b015e02ac0f240d986be08fa055c0d90dda02aa057c1e51e4206dc10781db03ca070c0988155075e1eec0d885eb041a086c05741b78386076c09887bb036e06c2187c6e312260c8203cc0790a610c3660d87bb188906ce0cf838b018206ca183d29d0a6e46ea180c12903c90bf675f920a85e309541788b290182309a179c2f312950416062810501823062179c73500aa220a178cb29018b030c062810282bb143c0ae42ef8d4e249216fc04b283d0b4e3dd8bd282931eec77941278292049c6aa42d185a23fe4884822d21ed0b461688ff5045e3fca168c23b066d0b0e161927f045a48ca161c23b046a47d215fc0050e66353481542bd857a10fc21e842520bd0af62c88443085a4c3a158c3e11a3d0a9ea5a807c85331ef49754291a4da08bc0ba427b86e63ec2110d411060e18ec11042739baa0ee465842698f821eec675425f8f6e3a6212ec7b7196d096e1d78942849b09cc0c3875a828f174c1be8249049a051c3424253a7aa4dd4332884284a316d454341d58f761f0476e410382062ebc0f081d482072f6c08187c117c5040e1288be517b6075416c8bd714b62f641a0802517be52440d48bd5056a05840c78fab020509463dd8bda836f0f4c106893d036d093e26f84ae84830da41204243877203cc12f894e847f1c642ee8780844301541fe421f88aa012c48c42178ee60852103c259057d081628882051852081a0aec43710ee4dfc105409589f216d42e8847d07960c7c2cc8689047e182c0ae88430cca0252006c00d124508560068680841f00345b1420d801a2e32105c00d0ad9081e006856e83f300342b941f5801a15aa0f9c00d0ae907c60068e5a83bf003466d41dd801a3a2a0edc00d165d07560068be0839b003461741c3801a2bba0dec00d1aa106de0068b94836300345d441a1801a3b620b5c00d1701054e0a9816b045e472c29b92e482f708e411991fe82eb4a54924822b25e5036ea4580da82d7498c29b91ac82a7425490b41278f7634aa07bc7bb0f82314a076c2491c0a4daa05dc5cf02a502063a68f9a804307840104027963e1eec5894021804e008433a8871010102d63dd8ee48103056452d80b5010202ec58c829515e902ee05d8b090f762be205dca5b0102043405d8217056e43fc00c80fd0f762db205dc93716ce1eb45ae40b582b22d043dd8b368103043458b8b5b170e2bf410b80fd056e43fa013c02114b619cc33a815910e20b640b6899d02ea0ac4071820f08ae02d446182d50c060f2443c887b104620642cd80270a56020488082fd167102063d38b86804f2c3c56f8b17161607d458640218ce619d40ac88710042009c16c816d0b6a26740ba82b901c6083c22b808109b20434876907502d605ec4ac40818eca039c3ba8f350f35009e010867502b221c4013808103be1d9430b80e70eea076435d8f8d08f60adc05d80ed1a42363474d40ed824e03dc2e5860901da22ac5e3885709b9049e7528d230d2e085c92c40ed818616b407b85cb0c122294455889d10ae292c34b825d042e34b205dc2b71ba237746e98beb09be1a5c3c485ab08ca172c0cf80c3257614bc9ce40818102008433a815910e2174c08682b719f213646e88ddd21fe137c34b91172236115c79a8ff70f5608c43bc91108103009c010867502b2020408682b718b6136478a408183c6009c010867502b221c408680f3056e43fc10b8d211a5a348c5e3839d0d7e169a013c0210cea056452d8871004e077c7288c9b147636fc6878e4501e6049c72340278cea00840ac8a5b1b7e0084438802714b602047308c0d193e39cc26f8697118d020652d80f71ca2326c51d8d0f024e3912013ca5b0c2e039c0ec86bb1ca2301c723839d0b960c3a010ca5b10e21eec0108081004e39a405d8c1512ea03dc73940bb90e2296c73481df19520a547394027810200843dd867502b20adc43880bb03be043401390ff042e34f463582951a8902ee04080210f7621c405d8bd31a7a25d407b8d4481770204010867502b20adc43882171e9e4a4442186850eca0dcc1be80bb1f1a0d7c19140bb81c6427418180f303ae43fa040c00d004219d40ac82b714b619cc438841d0eaa0b640b6899d02ea083c22b8451089603b405d8893042e3d3c040925325220bcc92f40bb81c602ec0bfc17b178203145e5417b8182030c67840bba13a3fb485390a5211e087c01b91ed0c5e420c05d818720f103b60718851213a429c295937d19de344c49e8bc480431eec33a815914b621c433980ed19ee37346e182d902da05d46da8d570042) (ReplayFast.packedGroup 6 0x1ba429b829883bf32c4068c3f303be034463a8c63160212ec0c883c303ae32846678c8303530adc49a40d19602318c65881df03c62ee41e680d1011621c4663869b03a9034612a8cb1071a0ae458081df03c62ee406085d318c60f343dd8cdf079e093c7f69035198e1f040c7874f10e233740d487dd0436336439880d501a10f3e58081df03c62ee403f8199049e428c6638481119d0f360ef834706a6328452d8cdc85c705a44c2895a85971b941e6428f8cc6042a026c04d0ab6041a026c0ab009a078c57340bb81762db2026c0ab143e2d5c02685b50a0a1d5414782e30dca171c165871f079d0b8e055828f1a622c9c3b2815b15f21d2459b428f81562dac171876502b60a3a171c0ab143e2d5c02685b50a0a1d54372840305961e8438f83a7168a0b8c59344038dca1d34055879712a210cc59380b9166d013605585b50ba61e6c02687f90f3e2d145738373074e1ebc593855b020e287c2e38b5705c62daa200c6a70c821e6a1f9c7bb19bd0fae5d980c319590e061c087b087c71eec579411b818603d4264811b0ff61ff4411881907c323ec5ff43df8a72421a1eecbb1177e1bec5dc43d9a4660cd491343d3a55e0cd495c43cb869a4aaa1e4c537151e0cec903420b883a082a0fcc41d03f10f0620e83e2877b10741ef43a9883a49e20fac41d03e907ce20e81f2874b107420543a1883a1012057c439015d0e5e21b80ae8117022c0574089811202ba1c9c4cd015d0e2e2b380ae86e3138c057436b887e02ba1b4c561015d0d662ac80ae869f10b4057434d885602ba1a2c425015d0cde21080ae866b107c0574331888602ba180c43d015d0bde33580ae809f0edc02741cb8f9a072a129c02104a509462a186ea843f18d410f404d84a20132040c5d5010108661bf821885b3257402642ab85b20132104c26d0411034615a84f721c1006600c80d0854f2d143dd8b5480430c04a48892d054e00847a9886c854f0c043a0877d0f0a0a9ca48892d05ee15ec0c781a8854f0c04155837f292224b42ea87410b621d4c27c8f53054d0c9e21880ae8603185c1804323898215f425e42f785ee013217cd3f909f2152a17bc74105ee0be4010892d0cba524443342f785560dcc1bd851705560dcc1bd892d0e820bdc7ba8785004221b217bc2f70efa00841b542cb8f420b2c3cd4303804204b2176c73d0a990af629b853523890ac68df8539257d0a9622e81b109ce0a2a14bc2970c1e315214bc0f301ea33f2106c5410a8e0cb20f8c1f1041909961cb8265160d08fe14b8461015d077646f91b7090a20aa0e5c8110549070e20080ae836703ec3e841b188be0af405741a180f614c20aac7e3015d04b609680aa809b0134055413b87ba02ba055c129015502be057813b1d1206c474783f3055606ca09dc2b1015e04ec11f815503623a3c2d7839d0882030c40e889f106e3a1209dc0af03623a3c0ee823f02aa068428388171046072c09d866d0385072e05781b11d1e072c0ee41a1815e06c474781dd0342072e52d81b2834304ec05781cb016202bc7418e850b9607742d981b11d1e174c52a823f02aa06840f093f116d232ac26183f30166030433683b702d203d43d787b11afa209441488690e7e1cec35d8819116204e42bc84bf0982118c20184ab05da38243718795117e07ca176c35f118a1cdc4a342b1815e2da20e5c1b10ce102b627a80ac836302bc0ee85a5015e077411f8155036206841588e0903963a1c0e8855b0276287c74441cb815e07740e180af03ba174c1f987b10d7634c46be8b69047e05540608e8507b231940e58dce856302bc74281dd1a6235f44ae83c3078a373c1e38caa8387078465541b78186300a0d9c7b7034105ae1db878281c313e434f40af8f82068407081b7015d038607080af03c61eec3e08de503620682070c0af03c606cc1d980e102aa1eec15880c102d63d7c765416b838605aa158c7bb02d62e140e1c21b0f8206820b5c7bb078606cc07080af038605ac5c2893102aa24f45bd41c38f7602bc0708255078606cc1d98b791d8624c40e18f5f1d7507562f583690779072e17d813a836702bc0f083c3015e038465e87c10f760684662821b126232ec49e815481c3072c07083c3036503861e180af01c212ec15887bb03aa05ac7658a5b02b231e409d86ab10460bb443c935304b634d2070c3b30562363c3e087bb1ebe06846cc821b01c2070a178c1950a4d0ac60e580af0ba60f0c3d7872b03660bc43e087bb0342366416c949114b6358c1588d9285e31eec05783c309762e12158cc99027506ce0578c71097606ca11fc1e3015d072e0f080ae834308fc0d08cc303963a320d0ccc317063b2474683b30342078c0aa82b11dba34c41c48d9685631eec746423f83c206820e5c1cb1705083e2c38514838317440e0420d95c603145fe41f18e26109a0f2c30310fe2bf20edd0330a7240120e6c90102f1070e1788bdc82d70ecc0e287bb025205541c781cd025a05ac0e141cd8f82072e1d98ec1039605541c787831d91072e0f181a083873b0c6628b850f063b2a0dbc1e303624d4c52d813b03c206dc3dd8eca836f06cc880882310f2096c15841b38f7633120d8c15502d70b644ce8a5b027607840b581b71b7231fc6e78029004a21ec0838819012a1b8c6f0416b83c2174c0b583f319562da43d884bb0556))))) (q (q (q (ReplayFast.packedGroup 6 0xcd481b432587a60e5c1e5431986e61a0a17ec41301250b2640185390a6a476a147c28f0a7214d4872428fa26614dc874428ba25a14dc873425786023fc2125c0af066242fa0b5cd23178e316c6968d0f1a420e740b5423d9d4603d465b4231846244a41cb912e84630cd41a6912a83eb0d3c198912e837b06f48618335217d06f61a683972175062685e8397218d061e44186ad0a4901460288495274504ae0ad84ad2915044e35d832280bf070c5db403d8b0604b201bc799025900ce44288be80631e6410785d1065a0fa2006c00d20760d3c95b400d868a0dac81c4003807a40440018755001a0cc41a780af2416481ca329204801b000c1b2803d202200c4006920b000604ac01e9011088e481401992110ebe143444487f3041500ce00690812415003600186691221000e0c491970066480c001831523dd000e01e90110066480c006920b047a0cc40c4919700be000c04987e72682050c8f74003807a4044006920b066206248cb805f000600dc90280790a6e061a03cc3fb03f100360199203007a40440c4919700f2484c547800d03f222d49a086ff23dd003601e90110312465c03c9213001a481c019920306320dac0578005240a4fbc125908f21da044c8f7833904622c4203cc033240600f48088513007a40440188189232e01e401e901100be111c2259205006e0fcc04992110fd618cc3ba87f3051606f203cc03d012100ce01e901100660cc490580af240a01e421a9206806700f48088079240e00cc3308447240a0fcc908877b064900ce01e9011032a45240198079240e06248cb805f241608549028445000a07d454781c901261fac3f981f30a221b5417e9211051e48320fac03d202206548a480330312465c02f81f9117e1fbc0e48092831300f48088031007a40440fa9205015e0624905844b000a01ec01b82c9211e0464197825706a90cbe01e838d20210b2601e901103ea481405781892416112c00282c9065e00f48088037015e0d541c6c06123dd0b2601e901103ea481405787eb0fe60b240f9432f822e0e3212bc7eb0fe607e429694aa83eb0624905803d202207d401e90110312482c22380318062481a0fac34f162a481a0c4c03d20220624902843b23dd062601e9011066200c40c3d207088a3d3203cc03d0062404201ec187007a112490384552416193403c818924061dcc0fc88b524de0cba0c4c41b030e00f4224920708aa01e40368408807b061c01e8189089e24420c4d20703ea06220d1c06f074906260c38189240e481403c8005031a465c0d188950fe6095a197c079030e0e9403791ee8593143c20e42578592028e287820a807b481403c8187007a423c051920704ae0e841978894874301e40c48005030e068c1d0919709620e369b190ec84af4814051920703eb19648f740a3830e113c90581930332452410b9202807b48140c38079007a062400284750146143c16440a3814607d2112c1f301474dfc1de4079831214b40518005030e0894903844f00f20bf20c4c18708ae1134229920b240e48140cc9203042e452412b818708ae482c0cc92030ee6114c902844d240e193410b91490312465c0fc806d08050cbe3f981f884af14dc0c49196830f095c9038187068a14a20c3c257240e0d349058335240a1fdc10f8345000a12147c08313030e041a189c5d11055061e0c3838c84af454412b80050bee483c330920b072e481423b86c92419095e1938301240a095c90541878a5a0f22095c911025a0da4197812b232e14dc903844f089640440c3819524061dac908899d0626055c26b432fa4262a3c3b18427232d0b260c99148825706340959010844b14dc1c64187825600c49038447240a198403f91490336143c0c392110ebe22243f9876703e5061e3bc8324825700c4903812b0a7d00c6018834e825700c43d99206806300c40958537030e465a095c063081200c40958187a3de08c4213412b865e4814228812d07fe107c0834031825600c40ca92028063061c908812b0062465c29b876b03f222f446e82250845061e1979205025604b41e783ff00fe0a9428f8451133a0c4a095c031232e14dc197920500c61094228840880630cbc902806307fe01fc0c38451025a00c415291490066024c9f088dd044a109a018c187065e4814228812d09ce482c908861f11a61da446d89030fe600bc019803103e6452484781290a0a04ac0c582c901c614ec0af4187830e109603191490066024c3f587f308561094908851103e61dac213442ba29200cc8cb91ed23dd10961e7807f065e48141ff81b10c6a04b42128427831e480a212c7eb0fe61dc4145c6e50eea07cc282899d0e4508961458841079e0cbc902806308a2482c32687731f26187490691ef0d9a0894907828727650a2e197920500c64f84049803300624524847842308a21254905828b11a64842211c3ff030e465c29b8107084304b420fc20f185510760c391488837063c8cb440b8ee61012204d20b1222101632681f9080741cc1d2432f865e0f3e1e79212865f0ffc03f83db08ba0cbc3aa877524220fce286875f26fe07ca197c3ff00fe0f6c22e865f210219e4908850d0ebe22243f981f304161dac29685372406334c1979196879f1d74006428f8d0e0a3a1e6c077063a1d1a1c6c18d232d0a6600889188437478c36b91e883c7) (ReplayFast.packedGroup 6 0x22dc47383c10c5e186c2f488b524de23d40ae83a5001201b494391a104270b3c109425f8a5a097c8c591450ee201b40fc88b524de0e9432c916484bf14b43b981f9116a22f493788dd053a458432683a500da44f20d1c0a300d203c40c681930a5a068c8c2914123021dc403684048347028c03480f1031a14b40d192fd23aa1dc4092806d00f20c5493a41a3814601a4078818d033214b43b981f9116a49bc207818d0a5a19341d2806f00da46ba051c06901e206340968179013e06640c9852d01461db40fc88b524de068c0ae840f238e193403683a4834745748bc864f0345028e96d92e522fa472c28780410146049403688b7117e1f5c47385ef078105ee12f817b160e2ef423e8cca82f7135c1d9841d0156101c578874d0bd605ec231441d876610746ef8ee2883b1074621847d871e093a20ec3b31bbd03c60c680690a8a161c26b8457099101a60c685510ac606340c983ef143e08840cc81e10a5a4d9411880f1081e0d34034927525b6475432c8125062a0c940b782b710260a1c7c1440fa5fa4b5c8e8861324e103c619a850f072e477497281df01e20c5493f43ef87de0cd41cb918a87df46141a6918087a3135c26442df83be38ac07a8b4c85670d3496b425f85be32da0d5c5930565053612f8e9a821f220468a84d51621038625b81ab26d100f626b80e10042135c01e8037021d00f61e883ef004200f4318814d081e13a43db8e9a881f00841f783d1007a18c40a6840f09d21072207c02107de0f4401e8631029a103c29787b71d49103e34983ef07c204a41e8803d0c620a5400b8bea87c306dc44d88a1104620841f0414d9d323a8c14a80171bb500f61e883fd07de008401e8129029a4c8403f82de87fb0ff405584d51d210ff626f84c716d90b7e74c8b751846046c751414d89ae008401b810f07a20fbc01e823f036218ec1fe83ff05be05842a4814d1d322dd44d38ea287a30fbc0108129081e14bc0a480f707660e3c3c187bb07a1103e01084e9080f1eec21243ef80420784274826984d2097612e8cb887d3135c07042b389ae4a64159410f8a52043a110c4f90a7d00f626b803d01c312dc26440b789ae12ca01ec02109ae14a40cc84d7007a19fc23e823f07d210b4070403d831e06640f08407047e06c431d840f0d5e1a242ad8221085a00f41f780b71015088635a839f0c761abc3458f8d021e0ff442282211d6a1c0c15b455b943e0d82203c4072731156626884028aaf135c005454f8a9e0d1419392aa8a9f4adc19a92ac8a9b18cc033878086973aac6928ea70696287c72442919a4a0d64693412d852204b20bdc17b02590c46188812c888f111c0964443888604b2211c4230259152e4ea812c806300c4096412b825604b22a3c9f902591516615812c8a7f39640964313862604b20c3c18702590a96152812c86cf0d9c096453b9c3a04b2292c525025914c6a1e812c89031204096420f841e04b2098c13102590bce179812c8383070409645098a1204b2129c25302590936126812c8a5f2b5c0964095812a04b20a3c147025914ae498812c8a53238c096415982b204b20b6c16d0259056e0ad812c897712ec096452190e204b228fc84302591466494812c886710cc0964517901204b228ad3f10259144e7c3812c8a0f1a140964501a91604b227bcac9025913c652d812c89df1d4c0964429885204b2274c99d0259139e441812c89cb238409644e38a8a04b226ec739025906460c8812c89b74e9c09644d9a33e04b226bc5d1025913462e9812c83c3078409644cd89ce04b2264c5e7025913162f2812c8983178c09644bf8b6e04b225ec5b5025912de2d9812c89630cc41cb9036895f228c7c9445d80ea14c20aac45d02a912b60a98239045646d220cc0430d6d0b96172841902a90cb6256832d2555005e1e18016895b0cb4057903889430cc495c449f9062024a24ed1c10db2470a148c501185505ee1d3943d0f422544372854c82eb0a440bd817489370cc4180903a893340f41b592c0891f0dac1a2832720a1122e972821f25ad11f623e8fdb06623c9a23ec36b06023ca2238c6330cc219da055cb6b08fa02ac5a482ab091502ae05587c116d502ae5b58b8f08e22bf40558a5b00422d6c246c02502e1122e3dd8b9088fb1f045c7413b962e04ec58d431189521f4c253826308d20c44615446388c62c9a238c1e10155118e3e08b3088a303146cd80c118690c264668ae4857b0c2464a89da83ff188c0ff42918522487a097c519025d0ac615e82b088974f3421984ee888f16cc41c44438cba19fc33d8067084510fe72087c11c2d10f696e80af209910e602183e4886f3a043dd8e4e88633aac3dd8f0c879b195c1e6442d8b6204b2215c42b20a60d3c97d442b815e0cd482e442790164dd2212cbab0f822dda211c84302b63d4a1e5c58b277217ec1e5801b0fbd107e78287bb1d4510763db8b7688371a9c1f884010e3a1ffc32244139ad6443c6d64409a342402c11691b4880748949ba87b487f70fec1a6833120c10fee834834f26290f4e1e99057072e41a21e9c0af06624c221e8c7c11e090f3e1e79061066a415a1e7c0af069e4bfa0a4c7c102910f2e2fe83f108d90e061c087ae8793470c18091c0877b00841b043a18b3a0f421c6d2b90da64aea1b2c6e51c5d0d5624293b8865f1d84a50432d869e)) (q (ReplayFast.packedGroup 6 0x3fc1fc41bf896e18d40078853115a135c0088919062612142644183801e19a419890570602419c0df906f27da40040c184b7090a07f4046902f040614b426b81dd0b320c6c2a089272019060e31f818307f2004c008894d1292155a0dfc30120ce003c0df808d040207f4333937503f21f7c008813083fb12dc2428426837f0c048338669001e1b7c0fe84b7090a40bc101852d09ae07742cc831b0a8206fc8064203820e48dc29c900c83fb1da4334800f11be407449785050636080c800894d09ae07e20dfc757037d07e61e58d5883ef1f749ea85fb053107a6180836b20d9073e7cb84c8837f1b7c1e641ab8d9a4aca0d1c1bf034606aa0dfc1a3259506ae36692d283471b2c36992cc82eb019c33f416f82de0d3c250416fa0720d3481e416783de147a0a1c00b0f3504ee28f815b1fcd04b625e87a080d70ad4192403380d600ca078c4b1255e02bc81e40a9815214d429b91d88153073c8e84037814600dc4a640a3892e0fd44a083f70bf603fc0d8409f80f20634272809f0cbe4f4a04fd405096e132426b82b1020d01e6247842a80df197432f851e80db056433f406b80d60cd496d406b87fe0cdc159403380664b9201cd293226e0a349924033872e4b5a002c005031a01a42a3803908a604b40bc803d00de01b40358033043e064c296927f22c247d43b9910b185207e2037c0fb2822034c223403980da01ac0198005031a01a42a3821f0096064c8db934523ea4a148d8927f22c208e401c406d80d600cc002818d00d2151c10f804b0332064c0f0852d00da01bc7c591b7268a0c141a6910923f24a5416b851105bd01b689e916500da102c1a6406b831a001403480a9006600140c680690a8e087c0cc9263069a499a019c18d000a01a42a285870a8e087c0258199032600cc035806f069a51448db934522fa4bc490d92f3060a1e1c3cd82dd0f2210fa037c18d000a01a4054406b80661964037818d000a01a42a285870a8e087c09681930a5a01ac2298179074a00f444a8899279e1fcc44281f90ed61dcc03c83151116511411591732322454c2aa81af062101e622980690a8a161c2a3821f23d6155418880d30572470a035c033000a06340348547043e012c0cc819303c214b450f834d1f1646dc9a2830500d645148d091eb05ae08ac0df406b860a0c54035822b02ea18a48a9406b862a33445888c591a2a03d486d4033800a06340348547043e012c0cc819303c214b40518033143e3e2c8db9345060a01ac03c918b24664c5c115803880f30c5411985531622316468a80f521ad01ae8a191dd233a478411981f68067028c002818d00d2151c10f812d032614b42298179007a00cc8ee91df0ee6193c119861d095e07e2019c09f08a607ac2a285870a8e087c296806b062a00cc8c58125288a01e4407876b0f964c5c01f8555062248cc06980fa80671dcc0a1803303f1028e0c6800500d2151c02583db0332064c8bc91c90916028c054c4530841028e8db9345242e4ba4117803880d3012c03a8449013900be3e5883b0451002626b8589099100160c6819903260784296800900d200140519177238e4984017831d25324b8a017c06b073648540f4812500ea027402290b5005e511440788130f96210405091211f7a147414380f125bd028e002800900ea01a404e8045005e287c1cd8193044206340f0852d014602a48f9919b212607ac0358125062a05bc40788130f96210405090f11f7a1474143922b01e3194c11440a983c204a40c9818d044201a450f8009073601d404e8045000a028c01781990a5a0b5c01082a301520e2c28880f117a2342c58e8d1d027a0c1447b813b062a0c5c84291d90182030c33386e519ea146c69d413b83d246bc84f8167016603043e3882f03f903c611c822b24ea11c493d40a3a28245348af822b062a345c1c580211a390016004807500d202740228a1f073606340cc819302520e5c05180f1000a13140d5813b1ed245148b29153101608ac18a8771117504ee03480090326287c05180f104420664296850f01524a643c240a9869602a41a983471ced02a668b83491a9100161cb8327143e088401e84a7000a02a48c640f189960022054c3270a1e0b5c05490a1040e4a2a054c22b027634dc68b8bcd01860c5484440a38012132c0348397064e002450f8193044206340cc92ed24ce3f148be91cb098a06ac287880b0f0a4bd43ae831d1ced01a6004818d0332064c296844f0136113401e80a3015201a48bf917d0daa45ea054c0a30012113401e844f03324b6496d86d525b9028e004844d007a113c0c681930a5a028c05480f123aa049493a831500d61dc403c40f18a5a1dcc0fc88b5268203c48eb814324ed03c6296877303f222d49a0844d0daa474c0a192728153460c8c286d5230d028e004844d007a026c2278193031a14b403480a30ee607e445e88dd053a459c296877303f222f446e829d0daa458a053c0dd01c602a429d40a3832614b40c6844f0136113401e8069231a463c2399145231e189c2969165062a01ac051877103f1028e45b88b511ce029ca2a83a880d3143c0ae8041041622dc47388f50782186c317862723d2084c9234009831a064c2968069013603c405181a304be143c0ae8041041622dc47388f50782186c317800923ba48cc109c21328850026020850f0416) (q (ReplayFast.packedGroup 6 0x427208bd255022e046487f8915213906ae02e817b088a062c3aa81f9035607cc21d83f30da6497492c863902b21cba0f9c755031605ec02e84450cd206ac0fc92510da64ac43978687050e056c10b82c10f0e06548b641ab83e610ec0d541f980ba199c332851e83e71b3492d418b82f60384334805d02fe062c11f81f30da61b3481f90410cca1cbc225802110220c620f9c0e12046193c0bd866900ba062c81b86d3207e07cc31e86390006072420c904283e703840bf8f8d0d9a41020c5c669088a3e7a0bfc52102f7094c02e40638f66099c43240618c9e018417e8f9280bb038402e81e100c619a40b781b1099a0cac0bf405d80c604a402e80e10cd205bc0d884cd0986055419f81e1098a063c2a385512822000c0bd817f82521db436681ae82f708ec3b6817a80c7008402ec0e10cd205bc0d884cd02aa017402b872100c60d7c2ef878680c7018c070866902aa06c402e84e30e42443c093406381c2018c81c823524a5018e334810700c608d4083853701c223b4195406381c214dc803818f0655017633480e10392000c09480e10cd205bc0aa81b102fe09540319039006a020c41a93e10002024c003805d214e014488a40638c46041c070866902de14dc031900703e607fc041803f1ff6062c152827f206907ce3268bc911b21db47c94063806a018c24f808282ff04a400180e10cd205bc0d884cd01c605fc7f690a70eda0bd2070c1cd098603840f9810f0022026c0fc87dd064907ce0028107031a01a40e680e10986127436c85372571043e0e684c301c20ab40f9810e855b038404e80750649085e31c82ca821f03840e684c3000a06340cc86f104ae043a0e6c101033203840c981cd056611340c68005020e0c1c0c681930202066407081cd056611340028107042e2b02112cd1516222f141f08c58842f0b7410b92b90a6e470a0e6c10108a611240c6800510b6041a080c0e1000a041c0809409039a4ae429b818d23850736002940901c20c9423b834d07190406002810701c24b041a692b70676063496485390791038616780e102020b4416141018a5a43f40c682b10d82216a070c52d21fa115c070818d10b503860c68455055a115c29690fd03260ac408086750c62334c2688183094603840e6410185ba216c158865f0cf21d540c1850f08de12dc27284810b1e12940808003007e089216ed2ab0a6e46f2168c4c300971154025867e859f001408342c38986132c2a742ad832645b4193844f03260014083818d158107ce11f8199032607cc8b591730466456a0f9c23f0332064c00281f3059e0ab20f9c23f0332064c159800505864abc020850f03e60b3e378864a83e708940f9847308ea22dc96590ab11ce04041e0862f00050b0e10b823324a10ace95692c1253e085c8b842ada5364a8410a916a85470a8c36886d925990a8e96086cd25890a7662b8c59175a00a443d88191f461b8c62f83e703bd061603d81e103090a66289854b06c90a361ba837b085108b6204853920da4a5c116924a84c72d5c0b48af884bf13546ef425783320ce20bac65f02ea19ea114c35f0cfd00de11f80370361088635d872b0a3d061e25e81870f41086e6f89103186d084e109853507bd084e8458537218908060f082008417078457c4207831a054a064c0c90662102207fc2c301fd080e8ee839723a107a61b581e9060214e480541ed857e07b4168418983120c0419390be840333ac6298f051de61e0c5d541f9800a08fa0f7c2d516ae2c4c1a18b4483db045408b8256837f34f45e98d4518d60984686417f82fe2c820d7cd2b18d2350c5e88d3b163a0e3c2d3418786e6141a0c1c4c309d202d60c183fd0156135405a4183898e0ff426f814f8f762e62025c04b026312dc28a404b809625043d483f90e2e053a07fc955202d037610d86d323c903567ff834d1ff9032680483972015023615a80f08113022419880af1f9d022679483971e4500b6234846b01be1044016407783da0352038c2b9055a0ada032c065024a20041f2405b897a1fc2017c12915d5007e02d834f00b6007c017836b2621016e017801f20c20d14833403980e2061a017c4ed003e0f3c1fd84c1005e18d43d8851f0cfe0df434881ee805f007c1e7885d07f5007e00f83db07a6214c3308b15003e0f6c01784c5007219fc27681f9095500e6456803902522f3a01cc01f115a214c26b802f098a02bc58a900d00b6003c237848900720c4c33f880b011a01dc064903e80ef40bc18e865707b64074317807720de0eac28688f911ce10e203bc755001e1dec217843d139e0b3c2f8402f864e00ba01cc011003651a469880dc805f02bc833401f8262060c07f8201037e4a4c0f5806100ee022418d85c3259646dc00f8725035e139c8c790cb27aa48dc4ed922526ea191c8f491370072023418e8125014200ba03bd293096e003c1b5931f090a07f40468077246e041c29c91e880ef195c007852d09ae16642a091e9063a01dc41f93cf118228341d5918f27da4c9a0dfc201037e04c2100c1832612198458a91d710a614b407f9277026212dc007867f0eaa07e4405808d0cf618dc40392290dbe08b41e641f989ae0bb4234826300ce037a098c0ff001e04c41b584ed260d04c64a684d703f204c400980110fbe25242fd83f500160bca07fc18320ae41a431a8661037e) (ReplayFast.packedGroup 6 0x25c26c4027833206c401083a1005a1344284823f0a425044274835f01120afc0138515097e13c4274852102d60a741d987bb037d02260168521016900b60448253005a06640d8402d8332024c129808902aa027427184ed092a0cfc1ae835f03c200b4010810702b60a441ac872b01a2341473a8d16813b094c044815509da0fc40ac409384a6022415b816e806f13b401b40898ef2134422187aa810f134437e4083847e117422c407390162192038c0f7184500ae3aa802a80df0ad40704069890a0122032c155036213bc3fa811d007e13040ee850702b609ec15a816e809346e431f85990016142a020c7c11d4900fe020834d007d0106794834f1fa900fe1988f24806705540cc8033032600fc1f78325020e0d6402083350a6e47540c681548083055497e804107b20b5c024883308ce510c034404985ae223c11b4041a5fa01040aa80cb009249fc98a82b9070a02740f5862704de08c403981bd0142080c23c8064807f055419283ef072e0d3401f922301961b4c97f403f869a041c1ac815522160b5c01f883308ce05140928069831a080a02ac0c50611014608287c10921012e15c82b0807313341f4402b8f6e1092004c52100960024015838500d2190c39080fb02520e7c0f080cd021a035c01c81b100a2124c02a4039a36e1c840f08157070a19fc11487370072066a034c06902aa18dc036402b8262012c01586430e4203ec24a8493073e01560a38281056e0214280402b801201a402a802b05510156004806900aa012c22181550092066404e801d098201bc3c38641010901be002804b096e038406582b905360a7c137826d0956165c04283810301015600480690096287c0838055088605540248199032602740a58073159e0ae49008d310f0e149c1b48359086101a615b80e1065901561dd80710551012e03480e100d20154004804b099a3eec0cc854d00de19ea025c0870106197c02581e105720adc002810703260664044827704ea0d9c235933d031a1c0c14782570592078c10982ff022a07ba044c1e105720adc0c984a3094e3e74069809f031a1c0c09b817881070ae404180df0af218d42724087814a22cc27240838bfa181423486110d4a17b4459853a80f3063c15840698262015426680578886024428f40558012015402b81b1092a055202bc18d000a041c0cc80090063054c02b803080ab002401680050332041c02a818d02a6015e11c8233102a47d202ac02d033200140838207005a06640028107031a00c601884ad045614dc93f4031a46614dc8d0402d836213340aa8493003e03fc1a7834d20363fc412c816f0572225c1cf83a7005a06c426680ff069e0d3480d812906a2065c0aa8485096e076426b8313143e1d441b085f90eaa081406a8055112100b61a683510a6e063c20440098a420022015c2b7078601c2004c009005600b402b806900f20e6c195811100620ae4698801701b6108c1e18a1f0412007480c4069873601a203cc39b065612dc15c827104de12ac234841726ea1e1202bc253005a0e6c015800900ae01a69ba922510aa00c202bc02d073600ac0048a1f011200c41b082e700ad00b6004802b005a0014004802b04a600b40cb83510062056c11f84b70cce202c234848701be191450f836105d6015e1e188d101e100c615b80f0805b50249ba9237020e03241168539072e0cc482d402b90a6008433f4009886a00b4015866500f200c402b8069096e12a4004922480d301a49df8197244a135c25b820f0b31015e32191b7081a1052018d0190022489426b80690062138c0ee8111010e1c942734031892a406403d922500d2065c1a881fd0572225c1cf833d077900ae01680690062015c0419375246e041c116833103b608bc0159020810701a40cb84950926121415c827b00e221842fd83131232078475a4057805a190c02b82110c22037c3338855056d00c601684b70062020c321840d039d020e03484b70126020c1e8923681270f449ba4083857e0704041403180d2071c15f86930076048c049803113b64dd40f681e902e1024e1069236805b01a4016849300c100b601681a2810707a4083402d80d200b432181c8805b4064008801d244a135c0348919005a20ac9ef8f1e80f318ec30c40618936126200ac45b00f1001e003806109a20084284810701060d641818021020e134428484f10a2a005428082b70545005600a819908ba17fa00ac18303c2118422f94110cca068410d82bf12420372003c12900c2001c3dd801503c232b200ac12900c2001c3dd8c1909e239140108107015607142e68169076e21a409c84ed06063a44049825f00fe02cc705835f03361e1c3c280150f66177c0aa40b389e23914157862b0e56056c6e840938f763482003c021020e13c474d8c3f1cd20e3c1d781e1199a00943368e29104a208c40c887904b613b41af84f11cd22aa405583030f263b947748c6504be16a405e80b3000e06d4049813d1035020e74987bb1dd101860a4814c8027064c0af8155002622a440540038a2612ec35940018eaa19a4070805d02fe05ec0c581ab025208fc06380030392188c01a800100c2045a000c0ab00022b7c3f493e11792237404140c78e42015c07d864328220d7c2ef839f09b6055c27b864909fa516c0c2819a8107188c01a8f930106193c12a80c701c6)))) (q (q (ReplayFast.packedGroup 6 0x840b8800316da172c00580ab08ca0ff41ce86970f1216b40cf83d7273a228427984f510422dbc0dc80c702721492017c003164e04a457380118006002c055893d16d9000e0238011055600bc0f0800303be2d342788021091a2d7a001c4d1002204a40248047049a05c4312837303ce1a4c34a81e1055614a400580ab09e2141c050800305aa1cac73a81e48093004402386950556002c0558ae3164624f45a5404782521f040f08049172d00be0f085050022002c10c802f025213a4276804900420c0c02c837306ee0e9c26c850701a2198c02381590e22144c044809b0149011e2688663030612f415a872f008e0734289868d296a4cc4172801d1f710166010817109e20044155800b09d213b4055812d0d26016400180a103ca00940f840598a6204b431c8433060605b4351873f02ce1e1433282b700f1012600887c1009201641d3843280b3002c0558b07052a2cfa017c1e100221f0457f8b97055613c40108b4b16ba05c4149802e8093002c0558af1127a118a008c1e102520f8c085800b015616b41c887bb080e13c40108b6702e219b44128823103221e40da883d02722ccc01282a7099e056458f895b1681003626883a709f205da005c521022e12dc005800d0042094c0168049006600442a68158801b024c08b800c807f012433f8058801712dc0058514801b00340308406801700341f88093022e018400581a707060dfc1bc805f02e200fc0c68199066606cc08c405f822e008400b8105020500fe268837f0126165408b800d00c205c4201803f0cfe13c406581188017134425b8485001a0fc408b806106aa002c2cc80db09e605c402f81150126045c00680610cfe01b4278802d0f02180c39581e10336042c0b085cd11de209c457853d0386053a02fc4d1090a003406d81710016125424983f10126045c0309409022a1eec89c806d17322ccc15a805e80c3134425b821909d2018424984850285018625b8061012a0122030c0d5012a0164429806d002101662688155011a0f0c201400d822e024c02c800d004219fc05b80610252287c03284e90a2e02343e080810aca0b1c5ce8af116ca0bbc069864502fa2d4a032c00d0042043a030c005001b045c04984b7001a012410f828511e6144c088404989a250240198199009219fc07585150a9a17b2024c3c300dd00362688117001a012420183c303ee0232024c4d1022e003425b81b1007e055424984850092144c08a400d90a602440064059822e018491b818d00ca01ec006c13b001a056c008c2b50659003626884b70c6a183434c806d0a16004415a8059265a003203dc4d100c248dc0c68065096e06c401f8155090a1664099813b0a05019626884b704a2024403d4061800a134408b802100c212dc032867f0a8601ee08481b080cb008433f806480c3134425b87b300f62c542a087df203202043da82b506fe00140308599090a03c208bc1170a4234c40498123004205c43dd8359173d04ae26891b70d32142c9c3828280d3134425b8033013a00fc03441258c22059a08bc117024a148433f411789a20494290811705f205c4698809309e200b43b2878102161c6c3dd82a7004a2d9a092c1170a42048c01687848247024c6988406822f34c40498407022e34c404984f100421c6c08c8170823b1dd433f41178a4205d408b41198f760a9c5b3802503c22c2208bc5211a6204560498111813a101a087c4070125042e3dd8b088127024c50f84d102e2024c2788b7509020da2084c155007e4cb2049c20b16ae04c426184cd012600845ba810516de01340154105812a00aa049cb6d0b9e0edc0b8816911de070c4148827116222bc00980930a02056c35d872b0726070c25c853c8207118c58382cd167d03f60ef83b304e5014e0cf805281f70ec417140cd819a1be2049c1c50125037e28e82bc81bb0fcc05740db885a0db206bc62f08710356216841a81a712f420040d1851a091a066c4bd0a45032e2168648819312f41ea40c785c21402062c42d296d02f625e86ce816b1b9c0974053827e014a059c8ab100a306c61187b7184a02cc05a8beb08660e9c5048102816b22ac42b882d114a212405a8103018a1a6c4a9836328d502d625e819107aa301c7e18bb28167306c07a81e11765027e15c804b01c202440b74097805a0542039c0270f0d015603981548047008c00380ab1a4212f409484bb05b235fc071810505722b0c0ce8e0a80473a4469080ab077e0f0c0eb8e4503523742009c66d02d220a44138329116222bc2bf8323044214f2001c129002613a40018e4712be301a009c1290d261f240f0854b0d362c946b681031abe31b46b983b304c1000e0f0812900aa11bc05080030f82027a001c4bd08de056c1e185010d86004c3f882cb0005004e28086c302b6198c21983a308de04a402a80a10432134425e80e3012e1e5c08581090256432c860852d00460574009907e812f1404361843307460f0c0ad846f0252015405084ed0432134425e85130006025c669809b02aa0c7c01187b30026066c19f87c1182607546bc40a189da0c0c01080a108660f0c557815906ee1c443c380890332029615c81cb02a9028609480e3056a42b485588ff0d9a1cbc857409f8986304c6e58ca7118e2d9204dc09b0c42043a04ec02d0f0d024e07e86ee811312f424185130a62) (q (ReplayFast.packedGroup 6 0x12e00a83030032002c29682b7009604a40708001238614dc29c92b925a221bc4328bcf0175012e01c82b7002a0c0c00580e100ba4ae429a92d10eee0cac45c81e101a24462021c7110a2500e6005852d03421ecc28f402d8bfa0064005852d0bf61f8400d846d00ea0074211847b002a0c0c42c80b3008e1ddc02c947a8043034c02682d2802b006427680c50146002c2968097002a010c0c1835903c2063403b810d05150066005852d096e148428a80970986008401c802d03c2010c08680191fce3d4c1ac804b03be03f42e6911500f20ad40fa80af028e27bc8948485025500b60f0802c8097002c0e18359069e14cc0ef80c11bd900b602783ad004214840218019021a00e425b85150986002c2968097005a0d640ef804b0b9a0ad403c81250a9a07d2021c00b0a5a025c016815902b614042a6809d028200ca01cc521005a00e42a6804306ae1e02025c0e1222a0d3c7fb4043807214840218056803300643dd80ce8087014438480090072148408e871b0a0a002c296809708de063430a80f90152035c3178043111a1f6493282550095014601080390a42047438d84b70a2a1214113809a8073002c2968521012e12dc28a809d0e2e1c6c03484b70a2a1484005852d012e00cc9f48493090a0274010818d01360de404f8737112d00865f98d31001614b42908097096e14540fd8021031a01a415c84d3065a142c03640219a62002c2968521012e027a006cc1b00ca3602005c00b0042041a005c00d001604a4038400b801a076450f843700a200e43dd8f0503c209a4045800b024d00e60288039143e01ec36581e11d4603d421b826901b60256044808b105222c41a7832280f73a8c02880390cfe12dc50f800503c2145400f82690926243408481551b121aac352807c80a3287c21b800700a23ae434b839d00de3a8a028c1ad071e0ebc3dd8200801b041c0f0800c807b3a8c74c893d1b11003603d828d00a202f41d386a30d52003429884330b4201f479a86c71fce52b4002803d019a00dc0aa82a509c6063c17f4051943e01ec0948051011a24340408ee31b523a8c7388c43017217ac6f9834108660e8c718408d99aa332c63d893d177901ee01c84bd1a6219fc50f8103021601ec7518e710252001404a851518863bdc28b8279011a2064163887b005238c2085c0390cfe287c69884bd196e329c0948005012a14545de81df0a2e09e40468819058e21ec0148c96820734c4081807b18f604a40328bbc820736a40948065188501ee50f890d007203d402f810300f601fc41488b1019319fc07a8d31097a14540308517011a055428083ff022502961cc806502120904052409387320322026c05301264ccc02640b5802a22b411f406f80de4b5406540b380361e1c0cd80b50a0222a402340038166000a084c3890005041612f80028207377c00140f586e2000a079c29d00050146028800280ef01dc00140ef837e000a076c3e1000503ae1f5800281d325b400140e788a2000a072c11b0005036e11e800281ab0cbc00140d382d6000a068c2970005032e0db80028193093c00140c589a21422061c2430005030630080028177058c001408f811e000a05bcc79000502c63c78002815b25d400140ab8b4e000a052c0e5000502863c18002813713443a840939f46000a048c4fb0005022e10e800281133f0c00140819ebe000a03dcbff000501e632d800280df1104001406d89a21fb2033c0ef00050196060800280bf03d400140538186000a027c4d10f6101360908002808f13442cc403b91fa000a017c4d5000500ae0018ddb005603cc1dc85768057000c35e8dda802312d4001400b800614840454003805e000c5ba802b000601345b7800b012a041a005c03b00062db4573800b01920044593400b80062b9c57c8003009a2dbc8878b45001602ac49e835b164e06445ab403b800601345b7910f168a05cc2958af9077e0d6c5ab402f805e04a401d402f89a200bc001800b015614a4275816d0192130c5b68b370e7e09ac57c403b80062b9c00580ab16ee1a5c0238b6f00760c3c5a2403b800600ec59b802102e213c400580ab009e2be413180ba809f011c00184f116ae00ec59b83b515ce2ddc1ce800b01561a5c3c4802f0042039c26887650cc61aec1e281a702e2000c5b784f5166e002c05585ad033e0ff45b68b7f0e5e088c23285cb0caa02b434682bb10ea0a2416284c52515011e268800300762cdc5bb8ae7005e00840b884f1001614240238b45009e069c1e280e70eca198c0a384ed0e5e0c0c3c982b7158d013e001800b015609f457c404780062d5c1da839d0f12002c05581e115f2098c07485cd009e21a44128827048a242c431805318b900ee268800b0156000c5bb869715ce00bc0108171078614040ad815904922db40338047016200ec07681cb073e2d1402f8b6f0a12031c27683ed13ee055202fc7890b5a067c0e982da8077056c0ac806700062db401782490a020f0c5bb839d001602ac34b87890b5a067c010817109e22c4c01d805f28ba09d43c3838700ca2dbc0e9889b12121f3c2868c5c80cb18ec062852705d204d202fc15b02b2019c0018b6d005e00840b8805f16de031c02c809c80bf002c05586970f1216b40cf800303a6226c48487cf06420f6c3828b4480b3056c0ac80670f0e01261f682f0808f) (ReplayFast.packedGroup 5 0x94738808703220efc26e86bb1b521d2c28a80c31be6021402d801d0a420bec2ac851700650076007800100323a8c00580251ce206446d480211dc613fc6a1400f803200841ca8001003a34c405e800f0d2602dc076882310f206440148e66803b017c00e80010016173401081290306124401e83b30161007602f8021000200bc00e8d89078e042401d8ddb121a16a417d8eaa803b000402f83b3016e0414414807f11620072010c019000204a40f0800b1846310c5de83b3016e017c0128105010220a4609807f11620644248801d8a42032200cc0010252078400c8d31003a310c5de8c050dc20e8c2198bf4803b000400c8d3103c2007466a8c9718f600bc88783a303be10cc2d482650075007600c8d310002002c2e6801d1b5238c488783a31dee10cc2d480d51be5007600080191a620784005805f005e00746b58413074610cc08682b506b2133488b401d8002029408486930766152c70a401983c200642a586930746060c000812903c2002c219851900363b8c74c8ccb187a37a473385cb071e1afc07d81ae80370004094801b18862ef414a8bf48037000413280e900a600ac65b40198252000464b8e311c2a3014713805f0159003e0008d31017a003c74c40158d761402007c69300dd000600a830300961404361800110e6065400c804b02b2000431e8043000e005418185010d8621cc3218641155e002c2968527003a008400d81a7034a023c0cc800f05420b941af8bcf004e014c23c830d1fa63d5c02f83dc804f3ccc79e82151e8100860258501001614b400a830302b2000432184c50105006e0258501001614b400a830302b2000432186c310e62abc00c80471152006c010401d802a0c0c02585010d86000443981590c86056c557800b0a5a51ec00e802183320b92000c129009614040ac80150002031c0248098800300640258001002a0ae4275800703c2056c0ac830309e2036401c80210eee06640138031088a00b432281970d26034c11287bb075e03ba018c001004206640258039002a0ae427581e102b20c0c0058155009e18ec07f831b0a6e1b4c2044021800200e400a804b0a020ae40ac80d9003213ac00381e102b60c0c2788183001614b43c3863f009a01fc22e803100410136005852d009900e60258159002a0c0c01c818f031a1e1c31f8154809f006427880d3002a0c0c0cc835f02aa03cc3dd83b301dd0006025850102b6056400a830300021e1c04c863f0e32002c29680e1009b018c0aa40018096056c3bb818f0001012e02680150606012c05f404d80960adc000c015060601cc00580e1000240f496791c301ba14dc95784452571))) (q (ReplayFast.packedGroup 4 0x36000800701ee232a005c001035a003400787710016148407381830026008c6c087450b5a024c34d81bb0022207401d87c5006a0e8c26c884b113e23a4033836f1c1a1aec23f84e102ca047c36d83c1270617ca006c00f035a005c00d84ed001a1d3c2448495000e13b425b800b0cfe00fc10c8187000a0152006c0010036005c00781ad00321f040064019800e13b425b801d0032002a010c0610a2d00760008007000a0074005876d030e01847f8829904950076003867e8037005c00781ad00360074253874f014e011405a401d81c6039c003867f0311006e28a84b7085a028a00bc00f00361454276849300161a8435380070cfe00fc03e801700d5006e25b84bd0d69004621980111d21003e00780130046002c25d80bd07861a4c008c0111ba5004e3e08000801f34c4005c0010f6e0102003c755000304a4000800f00e2006c0f082690016001c00980ab01421aec043890c802704a4000800f00e20e3c1ce8eb8801712dc00584c30a29002e00d800f00020784134805f0016172c29081c3002610dc26e874b0012049a00dc00f0002107a007c00103c2003c66a802f04320a3400e8d31017a0e9c1858ccb0d26006a00ec00103c2003c09484bd001614b404685210a2a00660308517007d003e00c8001097a002c296800f1d46) (q (ReplayFast.packedGroup 3 0x13a4698852109860ad433f800f020203c2002c00704d2000e00087c10006008c29080048007000c005805301da1b2c0558363010100160038003001619fc0028023006e01fc07240058012000425b851500160bdc3db802f00be287c002800d0926007c365800f012a3942007c0071a620082006c007001619fc02f815501be3fe4057912a801300041b48106800700043e08129001a301c04386bb0006306426e874b00122f1a001c0070016017c2e78003190d00360008129001a12f43e0800b0a2a022441488b1001e306469884cd00c20e2c60e400f8016017c2e78295190e00545f5400b801604a400087c11835) (ReplayFast.packedGroup 2 0x1e10006001c13480010006004c0058005078604a45d98d3105b2148464680610012077c50f81d11935002e0038003000a0f0c0098129176632b4657825d09762352002c0070006004c0028cad025203ac63e8bb3195e097404880b90ffa31bc44e80bd0d26032a002c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37588 : (runProg 6 (evenMask 217) (s37588,get4 s37588 0) p37588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h72 h76 h80 h83 h84 h96 h103 h108 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z6759,(R u1 Z3 1)⟩,⟨Z906,Z4318,(R Z7499 u83 83),Z906⟩,⟨Z1770,Z5121,Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z5588,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z147,Z3620,Z6918,Z147⟩,⟨Z1145,(R Z4547 u96 96),(R Z7600 u83 83),Z1145⟩,⟨Z1948,(R Z5227 u103 103),Z1948,Z1948⟩,⟨(R (R Z2680 u84 84) u120 120),Z5705,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z323,Z3857,(R Z7096 u83 83),Z323⟩,⟨Z1355,(R Z4777 u72 72),Z7738,Z1355⟩,⟨(R u109 Z2122 109),(R Z5338 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2969,(R Z5829 u103 103),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z547 76),(R Z4147 u96 96),Z7248,(R u76 Z547 76)⟩,⟨(R u93 Z1493 93),(R Z4863 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2307 45),(R (R Z5456 u96 96) u103 103),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6354 u24 24),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,Z6804,(R u65 Z27 65)⟩,⟨Z954,(R Z4391 u103 103),Z7520,Z954⟩,⟨Z1821,(R Z5143 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z5615,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3679,(R Z6963 u83 83),(R u1 Z195 1)⟩,⟨Z1184,Z4594,(R Z7637 u24 24),Z1184⟩,⟨Z1969,Z5251,Z1969,Z1969⟩,⟨Z2768,(R (R Z5727 u96 96) u103 103),Z2768,Z2768⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z3979 u72 72),Z7118,(R (R Z379 u16 16) u24 24)⟩,⟨Z1382,(R Z4799 u72 72),Z7805,Z1382⟩,⟨(R Z2183 u108 108),(R (R Z5364 u84 84) u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2991,Z5986,Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4183,Z7314,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),(R Z4889 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2332 45),Z5476,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z6430 u83 83),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R Z6825 u24 24),(R u1 Z44 1)⟩,⟨Z1042,(R Z4482 u103 103),Z7542,Z1042⟩,⟨Z1837,(R Z5166 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z5650,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z3733,Z6996,Z261⟩,⟨(R u29 Z1266 29),(R Z4644 u103 103),(R Z7661 u24 24),(R u29 Z1266 29)⟩,⟨Z2002,Z5271,Z2002,Z2002⟩,⟨Z2803,Z5758,Z2803,Z2803⟩⟩,⟨⟨Z478,(R (R Z4008 u72 72) u96 96),Z7178,Z478⟩,⟨Z1414,(R Z4824 u72 72),Z1414,Z1414⟩,⟨Z2230,(R (R Z5392 u84 84) u103 103),Z2230,Z2230⟩,⟨(R u127 Z3031 127),Z6078,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z715,Z4220,(R Z7335 u24 24),Z715⟩,⟨(R u93 Z1593 93),(R Z5073 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),Z5522,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z6502,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,Z6851,(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),(R Z4520 u96 96),(R Z7578 u83 83),(R Z1119 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z5200 u84 84) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2604 113),(R Z5672 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3811,(R Z7056 u24 24),(R Z296 u72 72)⟩,⟨Z1329,(R Z4754 u72 72),Z7694,Z1329⟩,⟨(R u56 Z2047 56),Z5298,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u49 Z2901 49),(R Z5791 u103 103),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z512,(R Z4032 u72 72),(R Z7218 u83 83),Z512⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z4843 u72 72),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u44 Z2250 44),(R Z5432 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3061,(R Z6182 u83 83),Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4262 u84 84),Z7367,(R u80 (R u76 Z810 76) 80)⟩,⟨Z1735,Z5097,Z1735,Z1735⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5544,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3337,Z6662,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z6769,(R u1 Z9 1)⟩,⟨Z927,Z4330,(R Z7504 u24 24),Z927⟩,⟨Z1788,Z5128,Z1788,Z1788⟩,⟨(R u113 Z2513 113),(R Z5598 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z157,Z3637,Z6924,Z157⟩,⟨Z1160,(R Z4558 u103 103),(R Z7606 u83 83),Z1160⟩,⟨Z1954,Z5232,Z1954,Z1954⟩,⟨(R u113 Z2713 113),(R Z5711 u96 96),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3873,(R Z7101 u83 83),(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,(R Z4782 u72 72),Z7754,Z1359⟩,⟨(R u44 Z2140 44),(R Z5347 u84 84),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2975,Z5844,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z593 76),Z4154,Z7254,(R u76 Z593 76)⟩,⟨Z1500,(R Z4869 u72 72),Z1500,Z1500⟩,⟨(R u109 Z2315 109),(R Z5461 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6362,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z6809 u83 83),(R u65 Z31 65)⟩,⟨Z962,Z4434,Z7526,Z962⟩,⟨Z1825,(R Z5149 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2529 49),Z5623,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R Z6974 u24 24),(R u65 Z227 65)⟩,⟨(R Z1197 u83 83),Z4613,(R Z7641 u24 24),(R Z1197 u83 83)⟩,⟨Z1974,Z5256,Z1974,Z1974⟩,⟨Z2778,(R Z5733 u96 96),Z2778,Z2778⟩⟩,⟨⟨Z429,(R (R Z3986 u72 72) u84 84),Z7128,Z429⟩,⟨Z1389,(R Z4803 u72 72),Z7835,Z1389⟩,⟨Z2187,(R (R Z5368 u84 84) u96 96),Z2187,Z2187⟩,⟨Z2997,Z6006,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4194,Z7318,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),(R Z4896 u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2336 45),(R Z5485 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u127 Z3256 127),(R Z6450 u24 24),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,Z6831,(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4490,Z7554,(R u93 Z1070 93)⟩,⟨Z1848,Z5175,Z1848,Z1848⟩,⟨(R u49 Z2576 49),(R Z5656 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z268,Z3741,Z7011,Z268⟩,⟨(R u93 Z1292 93),Z4656,(R Z7665 u24 24),(R u93 Z1292 93)⟩,⟨Z2034,Z5279,Z2034,Z2034⟩,⟨(R u56 Z2841 56),(R Z5765 u103 103),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4012 u72 72),(R Z7203 u24 24),(R u76 Z488 76)⟩,⟨Z1420,(R Z4829 u72 72),Z1420,Z1420⟩,⟨Z2235,(R Z5400 u84 84),Z2235,Z2235⟩,⟨(R u127 Z3037 127),Z6113,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z742,Z4227,Z7344,Z742⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5078 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2386 45),Z5527,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,Z6526,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3582,Z6869,(R u1 Z101 1)⟩,⟨Z1125,(R Z4527 u96 96),(R Z7583 u83 83),Z1125⟩,⟨(R u109 Z1905 109),(R Z5205 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z5678,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3829,Z7066,Z300⟩,⟨Z1336,(R Z4758 u72 72),Z7702,Z1336⟩,⟨(R (R Z2077 u103 103) u120 120),Z5305,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z5800,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,(R Z4043 u72 72),(R Z7223 u83 83),Z531⟩,⟨(R u29 Z1474 29),(R (R Z4849 u72 72) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2259 44),Z5438,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u44 Z3066 44),Z6210,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4278 u84 84),Z7383,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,Z5103,Z1750,Z1750⟩,⟨(R u49 Z2490 49),Z5556,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,Z6682,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R Z6794 u24 24),(R u65 Z19 65)⟩,⟨(R Z932 u84 84),Z4342,(R Z7509 u24 24),(R Z932 u84 84)⟩,⟨Z1811,Z5133,Z1811,Z1811⟩,⟨(R u113 Z2517 113),(R Z5602 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z164,Z3644,Z6948,Z164⟩,⟨(R Z1170 u24 24),Z4565,(R Z7610 u83 83),(R Z1170 u24 24)⟩,⟨Z1961,Z5240,Z1961,Z1961⟩,⟨(R Z2731 u125 125),(R (R Z5717 u96 96) u103 103),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z352 u103 103),Z3877,(R Z7107 u24 24),(R Z352 u103 103)⟩,⟨Z1366,(R (R Z4787 u72 72) u84 84),Z7771,Z1366⟩,⟨(R u44 Z2152 44),(R Z5353 u84 84),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2983,Z5860,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z599 76),(R Z4160 u103 103),Z7280,(R u76 Z599 76)⟩,⟨(R u29 Z1504 29),(R Z4874 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z5466,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3169 64),Z6382,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z6815 u83 83),(R u1 Z36 1)⟩,⟨Z997,Z4446,Z7531,Z997⟩,⟨(R u44 Z1829 44),Z5154,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2549 113),(R Z5629 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3719,(R Z6979 u24 24),Z247⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R Z4622 u103 103),(R Z7647 u24 24),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z1984,(R Z5261 u96 96),Z1984,Z1984⟩,⟨(R Z2782 u120 120),(R Z5740 u96 96),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3994 u72 72),Z7142,(R u65 Z446 65)⟩,⟨Z1402,(R Z4810 u72 72),Z1402,Z1402⟩,⟨(R u44 Z2193 44),(R Z5375 u84 84),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3019,Z6030,Z3019,Z3019⟩⟩,⟨⟨Z689,Z4206,(R Z7323 u83 83),Z689⟩,⟨(R u29 Z1555 29),Z5060,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),Z5500,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6462 u24 24),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,Z6839,(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4503,(R (R Z7568 u24 24) u83 83),(R u93 Z1083 93)⟩,⟨Z1856,Z5185,Z1856,Z1856⟩,⟨(R u49 Z2587 49),(R Z5661 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z282,Z3767,(R Z7040 u83 83),Z282⟩,⟨Z1309,Z4676,(R Z7676 u24 24),Z1309⟩,⟨(R u56 Z2038 56),(R Z5286 u103 103),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z5771,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4018 u72 72) u103 103),Z7207,(R u76 Z498 76)⟩,⟨Z1428,(R Z4833 u72 72),Z1428,Z1428⟩,⟨(R Z2239 u108 108),(R Z5409 u84 84),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u127 Z3044 127),(R Z6122 u24 24),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4242,Z7353,(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5085 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),(R Z5533 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3324,Z6550,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,Z6876,(R u65 Z115 65)⟩,⟨Z1134,(R Z4532 u96 96),(R Z7588 u83 83),Z1134⟩,⟨Z1931,Z5212,Z1931,Z1931⟩,⟨Z2652,(R Z5684 u103 103),Z2652,Z2652⟩⟩,⟨⟨Z306,Z3843,Z7085,Z306⟩,⟨Z1343,(R Z4765 u72 72),Z7718,Z1343⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5318 u84 84),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2942 u125 125),Z5809,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z537 u12 12),Z4124,(R Z7230 u24 24),(R Z537 u12 12)⟩,⟨(R u29 Z1483 29),(R (R Z4853 u72 72) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5445,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u64 (R u44 Z3071 44) 64),(R Z6246 u24 24),(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4286 u84 84),(R Z7490 u83 83),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z5109,Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z5561 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,Z6725,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z6798,(R u65 Z23 65)⟩,⟨Z942,Z4362,Z7514,Z942⟩,⟨Z1815,(R Z5139 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2521 113),Z5608,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3651,Z6954,(R u76 Z176 76)⟩,⟨Z1177,Z4584,(R Z7625 u83 83),Z1177⟩,⟨Z1965,Z5245,Z1965,Z1965⟩,⟨(R u56 Z2749 56),(R Z5722 u96 96),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z366,Z3888,(R Z7112 u24 24),Z366⟩,⟨Z1370,(R (R (R Z4791 u72 72) u84 84) u103 103),Z7788,Z1370⟩,⟨Z2172,(R Z5357 u84 84),Z2172,Z2172⟩,⟨Z2987,Z5966,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4178,Z7309,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z4881 u72 72) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5471,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3204,(R Z6410 u83 83),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R Z6820 u24 24),(R u1 Z40 1)⟩,⟨Z1004,Z4462,Z7536,Z1004⟩,⟨(R u44 Z1833 44),Z5159,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2553 113),Z5638,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z3727,Z6984,Z256⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R Z4638 u103 103),(R Z7654 u24 24),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z1998,(R Z5266 u96 96),Z1998,Z1998⟩,⟨(R Z2786 u120 120),(R Z5750 u96 96),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z459,(R Z4002 u72 72),Z7165,Z459⟩,⟨(R Z1410 u83 83),(R Z4817 u72 72),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u44 Z2199 44),(R Z5385 u84 84),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3024 u63 63),(R Z6054 u24 24),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨Z696,Z4214,(R Z7328 u83 83),Z696⟩,⟨(R u29 Z1567 29),Z5066,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),Z5511,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z6482 u24 24),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3563,Z6845,Z87⟩,⟨Z1114,(R Z4515 u96 96),(R (R Z7573 u24 24) u83 83),Z1114⟩,⟨(R Z1865 u108 108),(R Z5196 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2591 49),Z5666,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z3794,Z7045,Z292⟩,⟨Z1322,Z4704,Z7689,Z1322⟩,⟨Z2043,Z5292,Z2043,Z2043⟩,⟨(R u64 (R u56 Z2857 56) 64),Z5780,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z502,(R Z4026 u72 72),Z7213,Z502⟩,⟨(R u76 Z1442 76),(R Z4839 u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2244 44),(R Z5420 u96 96),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u44 Z3055 44),Z6134,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 Z759 80),Z4247,Z7360,(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5090,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z5537 u96 96),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3328,Z6586,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R Z6905 u24 24),(R u65 Z127 65)⟩,⟨Z1140,(R Z4543 u96 96),(R Z7593 u83 83),Z1140⟩,⟨Z1943,Z5217,Z1943,Z1943⟩,⟨(R (R Z2676 u84 84) u120 120),Z5691,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z314,Z3852,Z7091,Z314⟩,⟨Z1349,(R (R Z4773 u72 72) u96 96),Z7730,Z1349⟩,⟨(R u109 Z2110 109),(R (R Z5329 u84 84) u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2964,(R Z5821 u103 103),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z543 76),Z4138,Z7239,(R u76 Z543 76)⟩,⟨(R u93 Z1487 93),(R Z4859 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5451,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3087,Z6274,Z3087,Z3087⟩⟩,⟨⟨Z900,(R Z4296 u84 84),(R Z7495 u83 83),Z900⟩,⟨Z1761,(R Z5116 u96 96),Z1761,Z1761⟩,⟨(R u49 Z2505 49),Z5574,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3385,Z6742,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3397,Z6765,(R u1 Z5 1)⟩,⟨Z907,Z4322,(R Z7501 u24 24),Z907⟩,⟨Z1783,Z5122,Z1783,Z1783⟩,⟨(R u113 Z2510 113),Z5591,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z148,Z3632,(R Z6920 u24 24),Z148⟩,⟨Z1146,(R Z4548 u96 96),(R Z7601 u83 83),Z1146⟩,⟨Z1950,Z5228,Z1950,Z1950⟩,⟨Z2681,(R Z5708 u96 96),Z2681,Z2681⟩⟩,⟨⟨Z340,Z3861,(R Z7097 u83 83),Z340⟩,⟨Z1356,(R Z4778 u72 72),Z7739,Z1356⟩,⟨Z2133,(R (R Z5341 u84 84) u96 96),Z2133,Z2133⟩,⟨Z2970,(R Z5830 u103 103),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z548 76),(R Z4148 u96 96),Z7249,(R u76 Z548 76)⟩,⟨(R u93 Z1494 93),(R Z4865 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),(R Z5457 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3102 u108 108),Z6357,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R (R Z6806 u24 24) u83 83),(R u65 Z28 65)⟩,⟨Z957,Z4410,Z7522,Z957⟩,⟨Z1822,(R Z5145 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z5619,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,(R Z6971 u24 24),(R u1 Z201 1)⟩,⟨Z1190,Z4595,(R Z7638 u24 24),Z1190⟩,⟨Z1971,Z5252,Z1971,Z1971⟩,⟨Z2769,(R (R Z5729 u96 96) u103 103),Z2769,Z2769⟩⟩,⟨⟨Z406,(R Z3980 u72 72),Z7119,Z406⟩,⟨Z1383,(R Z4800 u72 72),Z7810,Z1383⟩,⟨(R Z2184 u108 108),(R (R (R Z5365 u84 84) u96 96) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2993,Z5990,Z2993,Z2993⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4184,Z7315,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1533 93),(R Z4891 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2333 45),Z5478,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3209 u125 125),(R Z6434 u83 83),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R Z6826 u24 24),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),(R Z4483 u103 103),Z7543,(R u29 Z1044 29)⟩,⟨(R u44 Z1838 44),(R Z5169 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2558 113),(R Z5653 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z3735,Z7003,Z262⟩,⟨(R u93 Z1281 93),Z4650,(R Z7662 u24 24),(R u93 Z1281 93)⟩,⟨Z2030,Z5274,Z2030,Z2030⟩,⟨(R u127 Z2828 127),Z5759,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4009 u72 72),Z7179,(R Z481 u12 12)⟩,⟨Z1415,(R Z4826 u72 72),Z1415,Z1415⟩,⟨Z2231,(R (R Z5394 u84 84) u103 103),Z2231,Z2231⟩,⟨(R u127 Z3032 127),Z6082,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z722,(R Z4222 u103 103),(R Z7337 u24 24),Z722⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5074 u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2365 109),Z5523,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6503,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z6853,(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),(R (R Z4522 u96 96) u103 103),(R Z7579 u83 83),(R Z1121 u24 24)⟩,⟨Z1871,(R Z5201 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z5674,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3813,Z7057,(R Z297 u72 72)⟩,⟨Z1330,(R Z4755 u72 72),Z7695,Z1330⟩,⟨(R u56 Z2049 56),Z5300,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2916,(R Z5793 u103 103),Z2916,Z2916⟩⟩,⟨⟨Z524,(R Z4038 u72 72),(R Z7219 u83 83),Z524⟩,⟨(R u29 Z1468 29),(R Z4844 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2253 44),Z5433,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3062 44),(R Z6186 u24 24),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4266 u84 84),Z7371,(R u80 (R u76 Z816 76) 80)⟩,⟨Z1736,Z5099,Z1736,Z1736⟩,⟨(R u80 Z2470 80),Z5546,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3339,Z6674,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3417,Z6773,(R u1 Z10 1)⟩,⟨Z928,Z4334,(R Z7506 u24 24),Z928⟩,⟨Z1789,Z5129,Z1789,Z1789⟩,⟨(R u113 Z2514 113),(R Z5599 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z160,Z3639,Z6930,Z160⟩,⟨Z1165,(R Z4559 u103 103),(R Z7607 u83 83),Z1165⟩,⟨Z1956,Z5233,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z5712 u96 96),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3874,(R Z7102 u83 83),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,(R (R Z4784 u72 72) u84 84),Z7760,Z1360⟩,⟨Z2145,(R Z5349 u84 84),Z2145,Z2145⟩,⟨Z2976,Z5845,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z594 76),Z4156,Z7259,(R u76 Z594 76)⟩,⟨(R u29 Z1501 29),(R Z4870 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R Z5462 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6366,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R Z6810 u83 83),(R u65 Z32 65)⟩,⟨Z991,(R Z4438 u103 103),Z7527,Z991⟩,⟨(R u44 Z1826 44),Z5150,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2530 49),(R Z5625 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R Z6976 u24 24),(R u65 Z232 65)⟩,⟨(R Z1199 u83 83),Z4614,(R Z7643 u24 24),(R Z1199 u83 83)⟩,⟨Z1975,(R Z5258 u96 96),Z1975,Z1975⟩,⟨Z2779,(R Z5735 u96 96),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3988 u72 72) u84 84),Z7131,(R u65 Z434 65)⟩,⟨Z1390,(R (R Z4805 u72 72) u103 103),Z7840,Z1390⟩,⟨(R Z2188 u108 108),(R (R Z5370 u84 84) u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2999,Z6010,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4199,(R (R Z7320 u24 24) u83 83),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1552 u96 96),(R Z4901 u72 72),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2337 45),Z5489,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6451 u24 24),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,Z6833,(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z4492,Z7555,(R u93 Z1076 93)⟩,⟨Z1850,Z5180,Z1850,Z1850⟩,⟨(R u49 Z2577 49),(R Z5657 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z270,Z3756,Z7022,Z270⟩,⟨(R u93 Z1293 93),Z4663,(R Z7673 u24 24),(R u93 Z1293 93)⟩,⟨Z2035,Z5282,Z2035,Z2035⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z5766 u103 103),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4014 u72 72),Z7204,(R u76 Z489 76)⟩,⟨Z1422,(R (R Z4830 u72 72) u103 103),Z1422,Z1422⟩,⟨(R Z2236 u108 108),(R Z5401 u84 84),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3038 127),Z6114,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z745 u16 16),Z4230,Z7347,(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5079 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2393 45),Z5529,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3320,Z6534,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3586,Z6871,(R u1 Z102 1)⟩,⟨Z1131,(R Z4528 u96 96),(R Z7584 u83 83),Z1131⟩,⟨(R u109 Z1906 109),(R Z5206 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2645 56),(R Z5680 u103 103),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z302,Z3830,(R Z7082 u83 83),Z302⟩,⟨Z1337,(R (R Z4760 u72 72) u103 103),Z7703,Z1337⟩,⟨(R (R Z2078 u72 72) u103 103),Z5310,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),Z5804,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4044 u72 72),(R Z7227 u24 24),(R Z533 u12 12)⟩,⟨(R u29 Z1475 29),(R (R Z4850 u72 72) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 Z2263 44),Z5440,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u44 Z3068 44),Z6214,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4282 u84 84) u103 103),Z7385,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,(R Z5104 u96 96),Z1751,Z1751⟩,⟨(R u49 Z2492 49),Z5557,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3355,Z6683,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,Z6795,(R u65 Z20 65)⟩,⟨(R Z933 u84 84),Z4350,(R Z7510 u24 24),(R Z933 u84 84)⟩,⟨(R Z1812 u103 103),Z5135,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2518 113),(R Z5603 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3645,Z6949,(R Z165 u12 12)⟩,⟨(R Z1171 u24 24),Z4568,(R Z7618 u83 83),(R Z1171 u24 24)⟩,⟨Z1962,Z5241,Z1962,Z1962⟩,⟨Z2734,(R Z5718 u96 96),Z2734,Z2734⟩⟩,⟨⟨Z354,Z3878,(R Z7108 u24 24),Z354⟩,⟨Z1367,(R (R (R Z4788 u72 72) u84 84) u96 96),Z7774,Z1367⟩,⟨Z2156,(R Z5354 u84 84),Z2156,Z2156⟩,⟨Z2984,Z5866,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4162,Z7285,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z4877 u72 72) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z5467,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,Z6386,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R Z6816 u83 83),(R u1 Z37 1)⟩,⟨Z998,Z4450,Z7533,Z998⟩,⟨Z1830,Z5155,Z1830,Z1830⟩,⟨(R u113 Z2550 113),(R Z5630 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z249,Z3722,(R Z6980 u24 24),Z249⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4623 u103 103),(R Z7648 u24 24),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1987,(R Z5262 u96 96),Z1987,Z1987⟩,⟨(R Z2783 u120 120),(R Z5741 u96 96),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3995 u72 72),Z7143,(R u65 Z447 65)⟩,⟨(R Z1407 u83 83),(R Z4811 u72 72),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u44 Z2194 44),(R Z5377 u84 84),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R Z3020 u63 63),Z6034,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R Z692 u16 16),Z4207,(R Z7324 u83 83),(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5062 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),Z5501,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u127 Z3262 127) u128 128),(R Z6470 u24 24),(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,Z6840,(R u65 Z69 65)⟩,⟨Z1091,Z4506,(R (R Z7569 u24 24) u83 83),Z1091⟩,⟨Z1857,Z5190,Z1857,Z1857⟩,⟨(R u49 Z2588 49),Z5663,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z283,Z3773,(R Z7041 u24 24),Z283⟩,⟨Z1310,Z4683,(R Z7678 u24 24),Z1310⟩,⟨Z2039,(R Z5287 u103 103),Z2039,Z2039⟩,⟨(R u64 (R u56 Z2851 56) 64),Z5772,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4019 u72 72) u103 103),Z7209,(R u76 Z499 76)⟩,⟨Z1431,(R Z4835 u72 72),Z1431,Z1431⟩,⟨(R Z2240 u108 108),(R Z5410 u84 84),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3049,Z6126,Z3049,Z3049⟩⟩,⟨⟨Z750,Z4243,Z7354,Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5086 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z5534 u96 96) u103 103),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3325,Z6558,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,Z6887,(R u65 Z116 65)⟩,⟨Z1135,(R Z4534 u96 96),(R Z7589 u83 83),Z1135⟩,⟨Z1936,Z5213,Z1936,Z1936⟩,⟨Z2662,(R Z5685 u103 103),Z2662,Z2662⟩⟩,⟨⟨Z308,Z3847,Z7086,Z308⟩,⟨Z1345,(R Z4766 u72 72),Z7720,Z1345⟩,⟨Z2083,(R Z5322 u84 84),Z2083,Z2083⟩,⟨Z2946,Z5814,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z539 76),(R Z4126 u84 84),(R Z7232 u24 24),(R u76 Z539 76)⟩,⟨(R u93 Z1484 93),(R (R Z4854 u72 72) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5446 u103 103),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u44 Z3072 44),Z6250,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z883,(R Z4293 u84 84),(R Z7491 u83 83),Z883⟩,⟨Z1756,Z5110,Z1756,Z1756⟩,⟨(R u49 Z2496 49),(R Z5563 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3375,Z6734,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,Z6800,(R u65 Z24 65)⟩,⟨Z943,(R Z4378 u96 96),Z7516,Z943⟩,⟨(R Z1817 u103 103),(R (R Z5140 u96 96) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2522,(R Z5609 u103 103),Z2522,Z2522⟩⟩,⟨⟨(R u76 Z182 76),Z3671,Z6957,(R u76 Z182 76)⟩,⟨Z1178,(R Z4590 u103 103),(R Z7633 u24 24),Z1178⟩,⟨Z1966,(R Z5247 u96 96),Z1966,Z1966⟩,⟨(R u56 Z2750 56),(R Z5723 u96 96),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z375 u16 16),Z3889,(R Z7113 u24 24),(R Z375 u16 16)⟩,⟨Z1374,(R (R Z4792 u72 72) u84 84),Z7789,Z1374⟩,⟨Z2179,(R Z5358 u84 84),Z2179,Z2179⟩,⟨Z2988,Z5974,Z2988,Z2988⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4179,Z7310,(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1509 29),(R Z4883 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,(R Z5473 u103 103),Z2329,Z2329⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z6414 u83 83),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R Z6821 u24 24),(R u1 Z41 1)⟩,⟨Z1005,(R Z4469 u96 96),Z7537,Z1005⟩,⟨Z1834,Z5160,Z1834,Z1834⟩,⟨(R u113 Z2554 113),Z5641,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z257,Z3729,Z6992,Z257⟩,⟨Z1254,(R Z4639 u103 103),(R Z7655 u24 24),Z1254⟩,⟨Z1999,Z5268,Z1999,Z1999⟩,⟨Z2787,(R Z5753 u103 103),Z2787,Z2787⟩⟩,⟨⟨Z465,(R Z4003 u72 72),Z7174,Z465⟩,⟨(R Z1411 u83 83),(R Z4820 u72 72),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2209,(R Z5387 u84 84),Z2209,Z2209⟩,⟨(R u127 Z3026 127),Z6058,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u80 Z708 80),Z4216,(R Z7332 u24 24),(R u80 Z708 80)⟩,⟨(R u93 Z1590 93),Z5067,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),Z5512,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R Z6486 u24 24),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z6846,Z88⟩,⟨(R Z1116 u24 24),(R Z4516 u96 96),(R (R Z7574 u24 24) u83 83),(R Z1116 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z5197 u84 84) u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2600,Z5667,Z2600,Z2600⟩⟩,⟨⟨Z293,Z3797,Z7047,Z293⟩,⟨Z1323,Z4722,Z7691,Z1323⟩,⟨(R u56 Z2044 56),Z5293,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R Z2863 u24 24) 56),Z5781,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z504,(R Z4027 u72 72),(R (R Z7215 u24 24) u83 83),Z504⟩,⟨Z1443,(R Z4840 u72 72),Z1443,Z1443⟩,⟨(R u44 Z2245 44),Z5422,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3056,Z6146,Z3056,Z3056⟩⟩,⟨⟨Z776,Z4248,Z7362,Z776⟩,⟨Z1712,(R Z5091 u96 96),Z1712,Z1712⟩,⟨Z2435,(R Z5539 u96 96),Z2435,Z2435⟩,⟨Z3331,Z6606,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,Z6906,(R u65 Z129 65)⟩,⟨Z1142,(R Z4544 u96 96),(R Z7594 u83 83),Z1142⟩,⟨Z1945,Z5219,Z1945,Z1945⟩,⟨(R (R Z2677 u84 84) u120 120),Z5696,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z316,Z3854,Z7092,Z316⟩,⟨Z1351,(R Z4774 u72 72),Z7733,Z1351⟩,⟨(R u109 Z2115 109),(R Z5331 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R Z5823 u103 103),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z544 76),Z4142,Z7240,(R u76 Z544 76)⟩,⟨(R u93 Z1489 93),(R (R Z4860 u72 72) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),Z5452,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3093,Z6278,Z3093,Z3093⟩⟩,⟨⟨Z901,(R Z4302 u84 84),(R Z7496 u83 83),Z901⟩,⟨Z1762,Z5117,Z1762,Z1762⟩,⟨(R u113 Z2506 113),Z5575,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,(R Z6752 u24 24),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3399,(R Z6766 u83 83),(R u1 Z7 1)⟩,⟨Z908,(R Z4326 u96 96),(R Z7502 u24 24),Z908⟩,⟨Z1786,Z5124,Z1786,Z1786⟩,⟨(R u113 Z2511 113),Z5593,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z153,Z3633,Z6922,Z153⟩,⟨Z1147,Z4553,(R Z7602 u83 83),Z1147⟩,⟨Z1951,Z5229,Z1951,Z1951⟩,⟨(R u49 Z2682 49),(R (R Z5709 u96 96) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z3866,(R Z7098 u83 83),Z343⟩,⟨Z1357,(R Z4779 u72 72),Z7742,Z1357⟩,⟨Z2136,(R Z5345 u84 84),Z2136,Z2136⟩,⟨Z2972,(R Z5835 u103 103),Z2972,Z2972⟩⟩,⟨⟨Z564,Z4150,Z7251,Z564⟩,⟨(R u93 Z1496 93),(R Z4866 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),(R Z5458 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6358,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R Z6807 u83 83),(R u65 Z29 65)⟩,⟨Z959,Z4422,Z7523,Z959⟩,⟨(R u44 Z1823 44),(R Z5146 u96 96),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2527 49),Z5620,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3682,(R Z6972 u24 24),(R u1 Z207 1)⟩,⟨(R Z1195 u83 83),Z4604,(R Z7639 u24 24),(R Z1195 u83 83)⟩,⟨Z1972,Z5253,Z1972,Z1972⟩,⟨Z2770,(R (R Z5730 u96 96) u103 103),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z408 1),(R Z3982 u72 72),Z7120,(R u1 Z408 1)⟩,⟨Z1384,(R Z4801 u72 72),Z7833,Z1384⟩,⟨(R Z2185 u108 108),(R (R Z5366 u84 84) u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,Z5994,Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4190 u84 84),Z7316,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R Z4892 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),(R Z5482 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 Z3254 127),(R Z6438 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,Z6829,(R u65 Z62 65)⟩,⟨(R u29 Z1056 29),Z4486,Z7544,(R u29 Z1056 29)⟩,⟨Z1845,(R Z5170 u103 103),Z1845,Z1845⟩,⟨Z2574,(R Z5654 u96 96),Z2574,Z2574⟩⟩,⟨⟨Z263,Z3738,Z7007,Z263⟩,⟨(R u93 Z1286 93),Z4651,(R Z7663 u24 24),(R u93 Z1286 93)⟩,⟨Z2032,Z5275,Z2032,Z2032⟩,⟨(R u127 Z2831 127),(R Z5762 u103 103),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4010 u72 72),Z7182,(R Z483 u12 12)⟩,⟨Z1417,(R (R Z4827 u72 72) u96 96),Z1417,Z1417⟩,⟨Z2232,(R (R Z5395 u84 84) u103 103),Z2232,Z2232⟩,⟨Z3033,Z6102,Z3033,Z3033⟩⟩,⟨⟨Z724,(R Z4223 u103 103),(R Z7341 u24 24),Z724⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5076 u84 84),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2383 45),(R Z5524 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R Z3287 u63 63) 64),Z6510,(R u64 (R Z3287 u63 63) 64),(R u64 (R Z3287 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3578,Z6857,(R u1 Z99 1)⟩,⟨Z1122,(R (R Z4523 u96 96) u103 103),(R Z7580 u83 83),Z1122⟩,⟨(R u45 Z1873 45),(R Z5202 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2613 113),Z5675,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z3823,Z7059,Z298⟩,⟨Z1332,(R Z4756 u72 72),Z7699,Z1332⟩,⟨(R u56 Z2050 56),Z5301,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2921 113),(R Z5794 u103 103),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z528,(R Z4039 u72 72),(R Z7221 u83 83),Z528⟩,⟨(R u29 Z1470 29),(R Z4846 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2254 44),Z5434,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u64 Z3063 64),(R Z6187 u24 24),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z4270 u84 84) u96 96),Z7372,(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1737,Z5100,Z1737,Z1737⟩,⟨(R u80 Z2476 80),Z5549,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3341,Z6678,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,Z6774,(R u1 Z11 1)⟩,⟨(R Z930 u84 84),Z4336,(R Z7507 u24 24),(R Z930 u84 84)⟩,⟨Z1791,(R Z5130 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2515 113),(R (R Z5600 u96 96) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3641,(R Z6946 u83 83),(R Z162 u12 12)⟩,⟨Z1167,(R Z4560 u103 103),(R Z7608 u83 83),Z1167⟩,⟨Z1957,(R Z5236 u96 96),Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R Z5714 u96 96),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3875,(R Z7103 u83 83),(R (R Z350 u72 72) u103 103)⟩,⟨Z1362,(R (R Z4785 u72 72) u84 84),Z7761,Z1362⟩,⟨(R u44 Z2150 44),(R Z5350 u84 84),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2978,Z5850,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4158 u103 103),Z7266,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1502 29),(R Z4871 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z5464,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6370,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z6812 u83 83),(R u65 Z34 65)⟩,⟨Z992,(R Z4439 u103 103),Z7528,Z992⟩,⟨(R u44 Z1827 44),Z5151,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2531 49),(R Z5626 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R Z6977 u24 24),(R u65 Z233 65)⟩,⟨(R Z1200 u83 83),Z4615,(R Z7644 u24 24),(R Z1200 u83 83)⟩,⟨Z1976,(R Z5259 u96 96),Z1976,Z1976⟩,⟨Z2780,(R Z5736 u96 96),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),(R Z3990 u72 72),Z7137,(R u65 Z440 65)⟩,⟨Z1393,(R Z4807 u72 72),Z7844,Z1393⟩,⟨Z2189,(R (R Z5371 u84 84) u96 96),Z2189,Z2189⟩,⟨Z3009,Z6018,Z3009,Z3009⟩⟩,⟨⟨Z671,Z4202,(R Z7321 u83 83),Z671⟩,⟨Z1553,(R Z5057 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z5491,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6454 u24 24),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,Z6834,(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4494,Z7559,(R u93 Z1077 93)⟩,⟨Z1851,Z5181,Z1851,Z1851⟩,⟨(R u49 Z2578 49),(R Z5658 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z272,Z3763,Z7029,Z272⟩,⟨Z1304,Z4666,(R Z7674 u24 24),Z1304⟩,⟨(R u56 Z2036 56),Z5283,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z5768,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4015 u72 72),Z7205,(R u76 Z496 76)⟩,⟨Z1424,(R Z4831 u72 72),Z1424,Z1424⟩,⟨(R Z2237 u108 108),(R Z5403 u84 84),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3042 127),Z6115,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4231,Z7350,(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5081 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),Z5530,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3322,Z6535,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z6872,(R u1 Z103 1)⟩,⟨Z1132,(R Z4530 u96 96),(R Z7585 u83 83),Z1132⟩,⟨(R Z1920 u103 103),Z5210,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2646 56),(R Z5681 u103 103),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z303,Z3833,(R Z7083 u24 24),Z303⟩,⟨Z1341,(R Z4762 u72 72),Z7706,Z1341⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5313 u84 84),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2934 113),Z5805,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4122,(R Z7228 u24 24),(R Z534 u12 12)⟩,⟨(R u29 Z1476 29),(R (R (R Z4851 u72 72) u96 96) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5443 u96 96),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6238,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4283 u84 84) u103 103),Z7390,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,Z5105,Z1752,Z1752⟩,⟨(R u49 Z2493 49),(R Z5559 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3357,(R Z6719 u24 24),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,Z6796,(R u65 Z21 65)⟩,⟨Z934,Z4352,Z7512,Z934⟩,⟨(R Z1813 u103 103),Z5136,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2519 113),(R Z5605 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3647,Z6950,(R Z166 u12 12)⟩,⟨(R Z1172 u24 24),Z4579,(R Z7620 u83 83),(R Z1172 u24 24)⟩,⟨Z1963,Z5242,Z1963,Z1963⟩,⟨(R u56 Z2747 56),(R Z5719 u96 96),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z357,Z3879,(R Z7109 u24 24),Z357⟩,⟨Z1368,(R (R Z4789 u72 72) u84 84),Z7782,Z1368⟩,⟨Z2170,(R (R Z5355 u84 84) u103 103),Z2170,Z2170⟩,⟨Z2985,Z5935,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4170,(R Z7307 u83 83),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z4878 u72 72) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z5468,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3201,(R (R Z6402 u24 24) u83 83),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R Z6818 u24 24),(R u1 Z38 1)⟩,⟨Z999,Z4452,Z7534,Z999⟩,⟨Z1831,(R Z5157 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2551 113),Z5633,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z250,Z3725,Z6982,Z250⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z4627 u103 103),(R Z7649 u24 24),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z1990,(R Z5263 u96 96),Z1990,Z1990⟩,⟨(R Z2784 u120 120),(R Z5744 u96 96),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3998 u72 72),Z7150,(R u65 Z452 65)⟩,⟨(R Z1408 u83 83),(R Z4814 u72 72),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u44 Z2197 44),(R Z5380 u84 84),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3022 u63 63),Z6046,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4210 u96 96),(R Z7326 u83 83),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),Z5063,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),Z5509,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6474 u24 24),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,Z6842,(R u65 Z70 65)⟩,⟨Z1095,(R Z4513 u96 96),(R (R Z7570 u24 24) u83 83),Z1095⟩,⟨Z1860,(R Z5194 u84 84),Z1860,Z1860⟩,⟨(R u49 Z2589 49),(R Z5664 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z3787,Z7042,Z290⟩,⟨Z1315,Z4686,(R Z7680 u24 24),Z1315⟩,⟨(R u56 Z2040 56),(R Z5289 u103 103),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u56 Z2852 56),Z5776,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4022 u72 72),Z7210,(R u76 Z500 76)⟩,⟨(R Z1437 u12 12),(R Z4836 u72 72),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2241,(R Z5415 u84 84),Z2241,Z2241⟩,⟨Z3052,Z6127,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z755 80),Z4244,Z7356,(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5088,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z5535 u96 96),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3326,Z6578,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R Z6889 u24 24),(R u65 Z118 65)⟩,⟨Z1136,(R Z4536 u96 96),(R Z7591 u83 83),Z1136⟩,⟨Z1937,Z5215,Z1937,Z1937⟩,⟨Z2668,Z5688,Z2668,Z2668⟩⟩,⟨⟨Z309,Z3848,Z7087,Z309⟩,⟨Z1347,(R (R Z4768 u72 72) u84 84),Z7721,Z1347⟩,⟨(R u45 Z2084 45),(R Z5324 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,(R Z5817 u103 103),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z541 76),Z4130,(R Z7233 u24 24),(R u76 Z541 76)⟩,⟨(R u93 Z1485 93),(R (R Z4856 u72 72) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5448,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3080,Z6258,Z3080,Z3080⟩⟩,⟨⟨Z894,(R Z4294 u84 84),(R Z7492 u83 83),Z894⟩,⟨Z1759,Z5112,Z1759,Z1759⟩,⟨(R u49 Z2497 49),(R Z5564 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3382,(R Z6735 u83 83),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z6801,(R u65 Z25 65)⟩,⟨Z945,(R Z4379 u96 96),Z7517,Z945⟩,⟨Z1818,(R Z5141 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2523 49),Z5610,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3672,(R (R Z6959 u24 24) u83 83),(R (R Z190 u72 72) u84 84)⟩,⟨Z1182,(R Z4591 u103 103),(R Z7634 u24 24),Z1182⟩,⟨Z1967,Z5248,Z1967,Z1967⟩,⟨Z2754,(R (R Z5725 u96 96) u103 103),Z2754,Z2754⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z3911 u84 84),(R Z7114 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1380,(R (R Z4796 u72 72) u84 84),Z7791,Z1380⟩,⟨Z2180,(R Z5360 u84 84),Z2180,Z2180⟩,⟨Z2989,(R Z5978 u83 83),Z2989,Z2989⟩⟩,⟨⟨Z618,Z4180,Z7311,Z618⟩,⟨(R u29 Z1510 29),(R Z4886 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z5474,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z6418 u83 83),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R Z6823 u24 24),(R u1 Z42 1)⟩,⟨Z1009,(R Z4470 u96 96),Z7540,Z1009⟩,⟨(R u44 Z1835 44),Z5162,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2555 113),Z5644,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z258,Z3730,Z6993,Z258⟩,⟨(R u29 Z1255 29),(R Z4642 u103 103),(R Z7657 u24 24),(R u29 Z1255 29)⟩,⟨Z2000,(R Z5269 u103 103),Z2000,Z2000⟩,⟨(R u56 Z2793 56),Z5754,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z466,(R (R Z4006 u72 72) u96 96),(R Z7175 u83 83),Z466⟩,⟨(R Z1412 u83 83),(R Z4821 u72 72),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2215,(R Z5388 u84 84),Z2215,Z2215⟩,⟨Z3028,Z6062,Z3028,Z3028⟩⟩,⟨⟨(R u80 Z711 80),Z4218,(R Z7333 u24 24),(R u80 Z711 80)⟩,⟨(R u93 Z1591 93),Z5070,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),Z5516,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3280 64),Z6494,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,Z6848,(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),(R Z4518 u96 96),(R (R Z7575 u24 24) u83 83),(R Z1117 u24 24)⟩,⟨(R Z1868 u108 108),(R Z5198 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2602 113),Z5669,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3799,Z7054,(R Z294 u72 72)⟩,⟨Z1327,(R Z4751 u72 72),Z7692,Z1327⟩,⟨Z2045,Z5295,Z2045,Z2045⟩,⟨Z2893,Z5786,Z2893,Z2893⟩⟩,⟨⟨Z505,(R Z4030 u72 72),(R Z7216 u83 83),Z505⟩,⟨(R u76 Z1449 76),(R (R Z4841 u72 72) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 Z2247 44),Z5426,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6150,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4254 u84 84),Z7364,(R u80 (R u76 Z804 76) 80)⟩,⟨Z1723,Z5092,Z1723,Z1723⟩,⟨(R u44 Z2440 44),(R Z5540 u96 96),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3333,Z6610,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3616,Z6909,(R Z139 u83 83)⟩,⟨Z1143,(R Z4545 u96 96),(R Z7597 u83 83),Z1143⟩,⟨Z1946,(R Z5224 u96 96),Z1946,Z1946⟩,⟨(R Z2678 u84 84),Z5699,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z320,Z3855,Z7093,Z320⟩,⟨Z1353,(R Z4775 u72 72),Z7735,Z1353⟩,⟨(R u109 Z2116 109),(R (R Z5332 u84 84) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2967,(R Z5825 u103 103),Z2967,Z2967⟩⟩,⟨⟨(R u76 Z545 76),Z4144,Z7242,(R u76 Z545 76)⟩,⟨(R u93 Z1490 93),(R Z4861 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),(R Z5454 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6286,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z904,(R Z4306 u84 84),(R Z7497 u83 83),Z904⟩,⟨Z1763,Z5118,Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z5578,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3393,Z6755,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3401,(R Z6767 u24 24),(R u1 Z8 1)⟩,⟨Z926,(R Z4327 u96 96),(R Z7503 u24 24),Z926⟩,⟨Z1787,(R Z5127 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2512 113),Z5596,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z154,Z3635,Z6923,Z154⟩,⟨Z1148,Z4556,(R Z7603 u83 83),Z1148⟩,⟨Z1953,Z5230,Z1953,Z1953⟩,⟨(R u113 Z2708 113),(R Z5710 u96 96),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3868,(R Z7099 u83 83),(R Z347 u72 72)⟩,⟨Z1358,(R Z4781 u72 72),Z7743,Z1358⟩,⟨(R u44 Z2138 44),(R Z5346 u84 84),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2973,Z5841,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4152,Z7252,(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z4868 u72 72) u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2314 109),(R Z5459 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6359,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R Z6808 u83 83),(R u65 Z30 65)⟩,⟨Z960,(R Z4426 u96 96),Z7525,Z960⟩,⟨Z1824,Z5148,Z1824,Z1824⟩,⟨(R u49 Z2528 49),Z5622,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R Z6973 u24 24),(R u65 Z221 65)⟩,⟨(R Z1196 u83 83),Z4610,(R Z7640 u24 24),(R Z1196 u83 83)⟩,⟨Z1973,Z5255,Z1973,Z1973⟩,⟨Z2777,(R Z5732 u96 96),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z421 1),(R Z3983 u72 72),Z7122,(R u1 Z421 1)⟩,⟨Z1386,(R (R Z4802 u72 72) u96 96),Z7834,Z1386⟩,⟨(R Z2186 u108 108),(R (R Z5367 u84 84) u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2996,Z5998,Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4192 u84 84),Z7317,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),(R Z4895 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),(R Z5483 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u127 Z3255 127),(R Z6449 u24 24),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,Z6830,(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),Z4487,Z7552,(R u29 Z1057 29)⟩,⟨Z1847,Z5173,Z1847,Z1847⟩,⟨Z2575,(R (R Z5655 u96 96) u103 103),Z2575,Z2575⟩⟩,⟨⟨Z267,Z3739,Z7010,Z267⟩,⟨(R u93 Z1287 93),Z4652,(R Z7664 u24 24),(R u93 Z1287 93)⟩,⟨(R u56 Z2033 56),Z5278,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z5763 u103 103),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4011 u72 72),(R Z7202 u83 83),(R u76 Z486 76)⟩,⟨Z1418,(R Z4828 u72 72),Z1418,Z1418⟩,⟨Z2233,(R Z5398 u84 84),Z2233,Z2233⟩,⟨Z3035,Z6106,Z3035,Z3035⟩⟩,⟨⟨Z741,Z4226,Z7343,Z741⟩,⟨(R u64 Z1619 64),(R (R Z5077 u84 84) u96 96),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u45 Z2384 45),Z5526,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3317,Z6514,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,Z6858,(R u1 Z100 1)⟩,⟨Z1124,(R Z4526 u96 96),(R Z7582 u83 83),Z1124⟩,⟨(R u45 Z1885 45),(R Z5203 u84 84),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2615 113),Z5677,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3826,Z7060,(R Z299 u72 72)⟩,⟨Z1335,(R (R Z4757 u72 72) u96 96),Z7700,Z1335⟩,⟨Z2067,Z5304,Z2067,Z2067⟩,⟨(R u113 Z2927 113),Z5797,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,(R Z4042 u72 72),(R Z7222 u83 83),Z529⟩,⟨(R u29 Z1473 29),(R Z4847 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2256 44),Z5437,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6190,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨Z830,(R Z4274 u84 84),Z7375,Z830⟩,⟨Z1749,Z5102,Z1749,Z1749⟩,⟨(R (R Z2482 u108 108) u128 128),Z5554,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3351,Z6681,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,(R Z6793 u83 83),(R u1 Z18 1)⟩,⟨(R Z931 u84 84),(R Z4338 u103 103),(R Z7508 u24 24),(R Z931 u84 84)⟩,⟨Z1800,Z5132,Z1800,Z1800⟩,⟨(R u113 Z2516 113),(R Z5601 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3642,(R Z6947 u24 24),(R Z163 u12 12)⟩,⟨(R Z1169 u24 24),Z4561,(R Z7609 u83 83),(R Z1169 u24 24)⟩,⟨Z1960,Z5237,Z1960,Z1960⟩,⟨(R u113 Z2720 113),(R Z5715 u96 96),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3876,(R Z7105 u83 83),(R (R Z351 u72 72) u103 103)⟩,⟨Z1363,(R (R Z4786 u72 72) u84 84),Z7770,Z1363⟩,⟨(R u44 Z2151 44),(R (R Z5352 u84 84) u96 96),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2979,Z5855,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4159 u103 103),Z7278,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1503 29),(R Z4873 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),(R Z5465 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z6378,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z6813 u83 83),Z35⟩,⟨Z993,Z4442,Z7529,Z993⟩,⟨Z1828,Z5152,Z1828,Z1828⟩,⟨(R u49 Z2532 49),(R Z5627 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3718,(R Z6978 u24 24),Z244⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z4616,(R Z7646 u24 24),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z1983,(R (R Z5260 u96 96) u103 103),Z1983,Z1983⟩,⟨(R Z2781 u120 120),(R Z5738 u96 96),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3991 u72 72),Z7139,(R u65 Z441 65)⟩,⟨Z1396,(R Z4808 u72 72),Z7846,Z1396⟩,⟨(R u44 Z2191 44),(R (R Z5374 u84 84) u103 103),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3015,Z6022,Z3015,Z3015⟩⟩,⟨⟨Z688,Z4203,(R Z7322 u83 83),Z688⟩,⟨(R u29 Z1554 29),Z5058,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),Z5496,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6458 u24 24),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,Z6836,(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4496,(R (R Z7567 u24 24) u83 83),(R u93 Z1082 93)⟩,⟨Z1854,Z5184,Z1854,Z1854⟩,⟨(R u49 Z2579 49),(R Z5660 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z3765,Z7039,Z281⟩,⟨Z1307,Z4668,(R Z7675 u24 24),Z1307⟩,⟨Z2037,(R Z5285 u103 103),Z2037,Z2037⟩,⟨(R u56 Z2846 56),Z5769,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4016 u72 72),Z7206,(R u76 Z497 76)⟩,⟨Z1426,(R Z4832 u72 72),Z1426,Z1426⟩,⟨(R Z2238 u108 108),(R Z5406 u84 84),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3043 127),(R Z6118 u83 83),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4236,Z7351,(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5083 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2397 45),(R Z5532 u96 96),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3323,Z6546,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z6875,(R u1 Z104 1)⟩,⟨Z1133,(R Z4531 u96 96),(R Z7586 u83 83),Z1133⟩,⟨Z1924,(R Z5211 u96 96),Z1924,Z1924⟩,⟨(R u56 Z2647 56),(R Z5682 u103 103),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z305,Z3835,Z7084,Z305⟩,⟨Z1342,(R Z4763 u72 72),Z7709,Z1342⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5315 u84 84),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2939 113),Z5808,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4123,(R Z7229 u24 24),(R Z536 u12 12)⟩,⟨(R u29 Z1477 29),(R (R Z4852 u72 72) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5444,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u64 Z3070 64),(R Z6242 u83 83),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4284 u84 84) u103 103),(R (R Z7489 u24 24) u83 83),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,Z5106,Z1753,Z1753⟩,⟨(R u49 Z2494 49),(R Z5560 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3359,Z6723,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z6797,(R u65 Z22 65)⟩,⟨Z941,Z4358,Z7513,Z941⟩,⟨(R Z1814 u103 103),(R Z5138 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2520 113),(R Z5606 u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3649,Z6951,(R Z167 u12 12)⟩,⟨(R Z1173 u24 24),Z4582,(R Z7621 u83 83),(R Z1173 u24 24)⟩,⟨Z1964,Z5244,Z1964,Z1964⟩,⟨(R u56 Z2748 56),(R Z5720 u96 96),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z360,Z3881,(R Z7110 u24 24),Z360⟩,⟨Z1369,(R (R Z4790 u72 72) u84 84),Z7784,Z1369⟩,⟨Z2171,(R Z5356 u84 84),Z2171,Z2171⟩,⟨Z2986,Z5962,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z605 76),Z4172,(R Z7308 u24 24),(R u76 Z605 76)⟩,⟨(R u29 Z1507 29),(R (R Z4880 u72 72) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z5470,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3202,(R Z6406 u83 83),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R Z6819 u24 24),(R u1 Z39 1)⟩,⟨Z1003,Z4458,Z7535,Z1003⟩,⟨(R u44 Z1832 44),Z5158,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2552 113),Z5636,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,Z3726,Z6983,Z255⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R Z4632 u103 103),(R Z7652 u24 24),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z1996,(R Z5265 u96 96),Z1996,Z1996⟩,⟨Z2785,(R Z5745 u96 96),Z2785,Z2785⟩⟩,⟨⟨Z455,(R Z4001 u72 72),Z7158,Z455⟩,⟨Z1409,(R (R Z4815 u72 72) u96 96),Z1409,Z1409⟩,⟨(R u44 Z2198 44),(R Z5383 u84 84),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3023,(R Z6050 u83 83),Z3023,Z3023⟩⟩,⟨⟨(R Z695 u16 16),(R Z4211 u96 96),(R Z7327 u83 83),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),Z5064,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),(R Z5510 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u56 Z3275 56) 64),(R Z6478 u24 24),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3543,Z6843,(R u65 Z71 65)⟩,⟨Z1101,(R Z4514 u96 96),(R (R Z7572 u24 24) u83 83),Z1101⟩,⟨Z1863,(R Z5195 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2590 49),Z5665,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,Z3793,Z7044,Z291⟩,⟨Z1321,Z4702,Z7688,Z1321⟩,⟨(R u56 Z2042 56),(R Z5290 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z5777,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4023 u72 72),Z7212,(R u76 Z501 76)⟩,⟨(R Z1439 u12 12),(R (R Z4838 u72 72) u96 96),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u44 Z2243 44),Z5419,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3054,Z6130,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z758 80),Z4246,Z7357,(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5089,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2421 109),(R Z5536 u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3327,Z6582,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,Z6890,(R u65 Z125 65)⟩,⟨Z1137,(R Z4542 u96 96),(R Z7592 u83 83),Z1137⟩,⟨Z1940,Z5216,Z1940,Z1940⟩,⟨(R Z2675 u120 120),Z5690,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z310,Z3850,Z7089,Z310⟩,⟨Z1348,(R Z4769 u72 72),Z7725,Z1348⟩,⟨(R u45 Z2096 45),(R Z5328 u84 84),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2962,(R Z5820 u103 103),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z542 76),Z4134,Z7238,(R u76 Z542 76)⟩,⟨(R u93 Z1486 93),(R (R Z4857 u72 72) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z5449,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3082,Z6270,Z3082,Z3082⟩⟩,⟨⟨Z895,(R Z4295 u84 84),(R Z7493 u83 83),Z895⟩,⟨Z1760,Z5113,Z1760,Z1760⟩,⟨(R u49 Z2502 49),Z5567,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3384,(R Z6736 u24 24),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z6803,(R u65 Z26 65)⟩,⟨Z953,(R Z4380 u96 96),Z7519,Z953⟩,⟨(R u44 Z1820 44),(R Z5142 u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2524 49),Z5612,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3675,(R Z6961 u83 83),Z194⟩,⟨Z1183,(R Z4592 u103 103),(R Z7635 u24 24),Z1183⟩,⟨Z1968,(R Z5250 u103 103),Z1968,Z1968⟩,⟨Z2759,(R (R Z5726 u96 96) u103 103),Z2759,Z2759⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z3978 u72 72),(R Z7116 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1381,(R (R Z4797 u72 72) u84 84),Z7803,Z1381⟩,⟨Z2182,(R (R Z5363 u84 84) u96 96),Z2182,Z2182⟩,⟨Z2990,(R Z5982 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4182,Z7312,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R Z4887 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z5475,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z6426 u83 83),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R Z6824 u24 24),(R u1 Z43 1)⟩,⟨(R Z1012 u24 24),(R Z4471 u96 96),Z7541,(R Z1012 u24 24)⟩,⟨(R u44 Z1836 44),Z5163,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2556 113),Z5645,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z259,Z3732,Z6995,Z259⟩,⟨(R u29 Z1260 29),(R Z4643 u103 103),(R Z7658 u24 24),(R u29 Z1260 29)⟩,⟨Z2001,Z5270,Z2001,Z2001⟩,⟨(R u56 Z2797 56),Z5755,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z476,(R (R Z4007 u72 72) u96 96),(R Z7176 u24 24),Z476⟩,⟨Z1413,(R Z4823 u72 72),Z1413,Z1413⟩,⟨Z2229,(R (R Z5391 u84 84) u103 103),Z2229,Z2229⟩,⟨(R u127 Z3030 127),Z6071,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z714,Z4219,(R Z7334 u24 24),Z714⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5071,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2363 109),(R Z5521 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6498,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,Z6850,(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),(R Z4519 u96 96),(R (R Z7576 u24 24) u83 83),(R Z1118 u24 24)⟩,⟨(R Z1869 u108 108),(R Z5199 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2603 113),Z5670,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3800,(R Z7055 u83 83),(R Z295 u72 72)⟩,⟨Z1328,(R (R Z4752 u72 72) u84 84),Z7693,Z1328⟩,⟨(R u56 Z2046 56),Z5296,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u49 Z2895 49),(R Z5790 u103 103),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z510,(R Z4031 u72 72),(R Z7217 u83 83),Z510⟩,⟨(R u76 Z1455 76),(R Z4842 u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u44 Z2248 44),Z5431,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3060 44),Z6178,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4258 u84 84),Z7365,(R u80 Z807 80)⟩,⟨Z1734,Z5096,Z1734,Z1734⟩,⟨(R u44 Z2446 44),(R Z5543 u103 103),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3335,Z6654,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z6912,Z141⟩,⟨Z1144,(R Z4546 u96 96),(R Z7599 u83 83),Z1144⟩,⟨Z1947,Z5225,Z1947,Z1947⟩,⟨(R (R Z2679 u84 84) u120 120),Z5700,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z321,Z3856,(R (R Z7095 u24 24) u83 83),Z321⟩,⟨Z1354,(R (R Z4776 u72 72) u103 103),Z7736,Z1354⟩,⟨(R u109 Z2121 109),(R Z5335 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2968,(R Z5826 u103 103),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z546 76),(R Z4146 u96 96),Z7243,(R u76 Z546 76)⟩,⟨(R u93 Z1491 93),(R Z4862 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),(R Z5455 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3100 u128 128),(R Z6350 u83 83),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z905,Z4314,(R Z7498 u83 83),Z905⟩,⟨Z1765,Z5120,Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z5579,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3394,Z6758,Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37588 ok37588)
