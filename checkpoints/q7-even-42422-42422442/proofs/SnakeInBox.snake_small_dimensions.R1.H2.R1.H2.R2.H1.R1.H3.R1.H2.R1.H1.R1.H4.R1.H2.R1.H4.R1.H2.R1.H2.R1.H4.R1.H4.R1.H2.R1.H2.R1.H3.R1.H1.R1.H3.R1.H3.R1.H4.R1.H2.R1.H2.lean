import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s24591 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131953610063888) (lf 90119) (lf 90119)) (node (lf 1098977826827436180) (lf 954862088592457772) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827019) (lf 114359612391446) (lf 1827019) (lf 1827019)) (lf 3350935)) (node (node (lf 1225005488064806924) (lf 819750800162406428) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11953940561512800755778) (lf 8855355985369596788782) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852630117) (lf 7969624018563054534664) (lf 7852630117) (lf 7852630117)) (lf 3162439)) (node (node (lf 319523) (lf 1080956280149770270) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 139650191573070) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 7969786154746709934100) (lf 62129722466349) (lf 62129722466349)) (lf 3473791)) (node (node (lf 130304007577741) (lf 900814494748966956) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426915254343) (lf 698139315229851656) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 972891881875374148) (lf 16309182643) (lf 16309182643)) (lf 85767141687312))) (node (node (node (lf 4764803079) (lf 1008918473160097808) (lf 4764803079) (lf 4764803079)) (node (lf 516139) (lf 963875884916981804) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 891803996086911014) (lf 14832804045) (lf 14832804045)) (lf 3244303)) (node (node (lf 2080563207) (lf 1080962877085319196) (lf 2080563207) (lf 2080563207)) (node (lf 126458200129735) (lf 9372026949020989390894) (lf 126458200129735) (lf 126458200129735)) (node (lf 7986815079) (lf 8781442887394336833544) (lf 7986815079) (lf 7986815079)) (lf 3424597)) (node (node (lf 1324114368627269666) (lf 7895990176750040891422) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 8707854109071898132676) (lf 963882483328925772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574823) (lf 9002803823975835500566) (lf 69826572574823) (lf 69826572574823)) (lf 1144000075715076124)) (node (node (lf 91277957880799342247591950) (lf 12886376616) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119311441649815) (lf 1098963530357309448) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323383) (lf 1071975472529522776) (lf 140204310323383) (lf 140204310323383)) (lf 1144001175226662928))) (node (node (node (lf 15944059559947) (lf 1144046255204073488) (lf 15944059559947) (lf 15944059559947)) (node (lf 12953559221) (lf 8855401020266358947884) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 114362363895876) (lf 15101321431) (lf 15101321431)) (lf 3178789)) (node (node (lf 1269787) (lf 900805692616146972) (lf 1269787) (lf 1269787)) (node (lf 128106595147973) (lf 112162266267724) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 7969732107153134878732) (lf 16577781959) (lf 16577781959)) (lf 3490145)) (node (node (lf 128104447385737) (lf 1008906382693105694) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178579145) (lf 1080976068271784012) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 1098992669294493732) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 12886376515)) (node (node (lf 1450033) (lf 117660630450262) (lf 1450033) (lf 1450033)) (node (lf 729175) (lf 1098963530625744908) (lf 729175) (lf 729175)) (lf 1693418338862825560) (lf 918828887084204048))) (node (node (node (lf 43432789811215) (lf 92369446354972) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292335) (lf 963870387493060654) (lf 12819292335) (lf 12819292335)) (node (lf 1843417) (lf 118761215713368) (lf 1843417) (lf 1843417)) (lf 3457327)) (node (node (lf 10551960982613777399830) (lf 9371900838335818137628) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035209) (lf 12886392910) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 936839991487938574) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408241)) (node (node (lf 26941055082509) (lf 963857187447881758) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 8265105231896812109908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194345) (lf 7969885249331675054128) (lf 16175194345) (lf 16175194345)) (lf 117653516173379)) (node (node (lf 132504104607917) (lf 1144037461929738336) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311374647496) (lf 698140415546802196) (lf 119311374647496) (lf 119311374647496)) (lf 2089201) (lf 12215287824)))) (node (node (node (node (lf 1351817) (lf 12885540880) (lf 1351817) (lf 1351817)) (node (lf 135801968418967) (lf 1144013272942362668) (lf 135801968418967) (lf 135801968418967)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (lf 3514795)) (node (node (lf 1220629) (lf 783712102304301084) (lf 1220629) (lf 1220629)) (node (lf 13758963909) (lf 1008901980485697582) (lf 13758963909) (lf 13758963909)) (node (lf 7852564517) (lf 936830095480487944) (lf 7852564517) (lf 7852564517)) (lf 3342663)) (node (node (lf 160531650748450) (lf 819749700784979998) (lf 160531650748450) (lf 160531650748450)) (node (lf 12249052438445024641036) (lf 1080987068085960800) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726093) (lf 1044949472692207636) (lf 15906726093) (lf 15906726093)) (lf 109955994902544)) (node (node (lf 8707709976289488486564) (lf 1144008874627416108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 47834326425623) (lf 792718755695558664) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662549) (lf 1098992671441977412) (lf 16443662549) (lf 16443662549)) (lf 1080949679992307728))) (node (node (node (lf 2617434119) (lf 123151745400848) (lf 2617434119) (lf 2617434119)) (node (lf 94905178124558540946620442) (lf 7822320301741961707564) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832738461) (lf 1062940781927301158) (lf 14832738461) (lf 14832738461)) (lf 3375389)) (node (node (lf 14362591383) (lf 100066027749404) (lf 14362591383) (lf 14362591383)) (node (lf 57729259987013) (lf 117659959459926) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1044949471886901256) (lf 7449927751) (lf 7449927751)) (lf 3490135)) (node (node (lf 127005338443943) (lf 100067639017502) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854107422429315212) (lf 117660629778510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856700463) (lf 1107999867609726998) (lf 62129856700463) (lf 62129856700463)) (lf 918821190502998046)) (node (node (lf 131403519221927) (lf 123157383282784) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798002144061571270) (lf 698140415009931276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280365750) (lf 1071984268622545000) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 12886278160))) (node (node (node (lf 42334217707533) (lf 7379409283991684235292) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685058221) (lf 9372026947921477763116) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 1044942876092203076) (lf 17114587295) (lf 17114587295)) (lf 3309861)) (node (node (lf 1286299) (lf 9371846795140289593372) (lf 1286299) (lf 1286299)) (node (lf 114912455614601) (lf 123157382692942) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 8707655913298387664908) (lf 1908841) (lf 1908841)) (lf 3309923)) (node (node (lf 8560081976655523119240) (lf 918839887703670814) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131956429430984) (lf 8855401037858544992332) (lf 131956429430984) (lf 131956429430984)) (node (lf 1974385) (lf 936845490656772134) (lf 1974385) (lf 1974385)) (lf 12886392899)) (node (node (lf 62125695672337) (lf 109962437705800) (lf 62125695672337) (lf 62125695672337)) (node (lf 729173) (lf 738675560569667598) (lf 729173) (lf 729173)) (lf 2007277) (lf 1144008871808172048))) (node (node (node (lf 81605370723237347941498886) (lf 1144006674798854172) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 17114325167) (lf 918839888777412654) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 135253890130038) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211569)) (node (node (lf 14966579343) (lf 8855446047466539712540) (lf 14966579343) (lf 14966579343)) (node (lf 8560226109437932765320) (lf 131954281726064) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742795) (lf 7969876223440722624526) (lf 7315742795) (lf 7315742795)) (lf 3539313)) (node (node (lf 90671650296583557193433100) (lf 8265096195010743402526) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119311307530389) (lf 8855446079352376918102) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057856721) (lf 1071971072335527984) (lf 132507057856721) (lf 132507057856721)) (lf 1144030862041055299)) (node (node (lf 1080969475564863656) (lf 864786797509853228) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 761939) (lf 891797948303196180) (lf 761939) (lf 761939)) (lf 17114603713) (lf 12080234512)))) (node (node (node (node (lf 1613965) (lf 131954281152528) (lf 1613965) (lf 1613965)) (node (lf 1107989974220161174) (lf 963870387358842924) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321741) (lf 972867689868099620) (lf 6510321741) (lf 6510321741)) (lf 3227913)) (node (node (lf 12147990677) (lf 8855220867485170778140) (lf 12147990677) (lf 12147990677)) (node (lf 1630279) (lf 8265096203806836424750) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 7305586267904576503816) (lf 15638241477) (lf 15638241477)) (lf 3391821)) (node (node (lf 99517413531813) (lf 7895981169550786134046) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323595) (lf 109964048318536) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 7305649325995941199894) (lf 132507057627309) (lf 132507057627309)) (lf 123151745310736)) (node (node (lf 8707709976289488437388) (lf 900815594260594734) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 891797947497889800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443416757) (lf 1044949476047650886) (lf 16443416757) (lf 16443416757)) (lf 98966649946128))) (node (node (node (lf 1140924423) (lf 1008922871206674448) (lf 1140924423) (lf 1140924423)) (node (lf 1564851) (lf 8265060173910305767468) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 891809493645049904) (lf 8523620447) (lf 8523620447)) (lf 3490077)) (node (node (lf 5972877333) (lf 1144014371380248604) (lf 5972877333) (lf 5972877333)) (node (lf 57729259986953) (lf 112163072409676) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1107999866670202888) (lf 6912794663) (lf 6912794663)) (lf 3440987)) (node (node (lf 126456052383911) (lf 963869286907691038) (lf 126456052383911) (lf 126456052383911)) (node (lf 61029271330887) (lf 1008922877649223764) (lf 61029271330887) (lf 61029271330887)) (node (lf 110621361578709332567834670) (lf 936856485638996004) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 1008893184392585246)) (node (node (lf 131403384971407) (lf 116560447733844) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061472918) (lf 792718755963994124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913385) (lf 1099008065410072684) (lf 7986913385) (lf 7986913385)) (lf 123156577386512))) (node (node (node (lf 11611119757) (lf 8855148809891132719132) (lf 11611119757) (lf 11611119757)) (node (lf 1548461) (lf 98967724081198) (lf 1548461) (lf 1548461)) (node (lf 1585320401457348696) (lf 114362498113606) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227943)) (node (node (lf 10478164980977407000588) (lf 8265060165114212745244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 119311039013061) (lf 1008923976355545174) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040712) (lf 936857583540027404) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342697)) (node (node (lf 1400875) (lf 1080969474289303582) (lf 1400875) (lf 1400875)) (node (lf 5704933395) (lf 9372026965513663807564) (lf 5704933395) (lf 5704933395)) (node (lf 62129722695729) (lf 972891879862108198) (lf 62129722695729) (lf 62129722695729)) (lf 112163071557699)) (node (node (lf 1369155862660481040) (lf 116559507521614) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 729161) (lf 891797947900542990) (lf 729161) (lf 729161)) (lf 134156258083004) (lf 900815587817930768))) (node (node (node (lf 11678236815) (lf 864785696924467228) (lf 11678236815) (lf 11678236815)) (node (lf 565315) (lf 1080969475363045422) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1062977065811017832) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 15101075615) (lf 783718704742776862) (lf 15101075615) (lf 15101075615)) (node (lf 1663051) (lf 963882482657837132) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8707836058382994440206) (lf 16040943819) (lf 16040943819)) (lf 3449251)) (node (node (lf 90673421238059478307602444) (lf 9371909846634584522782) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 134704738771093) (lf 85221278965768) (lf 134704738771093) (lf 134704738771093)) (node (lf 132506789224625) (lf 8707836077074692112432) (lf 132506789224625) (lf 132506789224625)) (lf 92369445945360)) (node (node (lf 16308953267) (lf 7895990184446622285868) (lf 16308953267) (lf 16308953267)) (node (lf 778315) (lf 1062934734143586324) (lf 778315) (lf 778315)) (lf 16175079617) (lf 131953475846160)))) (node (node (node (node (lf 882795696851353736) (lf 954873077803057168) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 516157) (lf 900825490133680172) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1098968479434702884) (lf 6241755165) (lf 6241755165)) (lf 3391755)) (node (node (lf 116560313417877) (lf 98966516121628) (lf 116560313417877) (lf 116560313417877)) (node (lf 98531217821735768159698950) (lf 8855401021365870575662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676901) (lf 7305658325498614562824) (lf 15906676901) (lf 15906676901)) (lf 3457359)) (node (node (lf 12148121765) (lf 864786796570329118) (lf 12148121765) (lf 12148121765)) (node (lf 130306960662733) (lf 1080973874617516104) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855504637150434525356) (lf 7305658333195195957270) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 105563585798172)) (node (node (lf 61026184060943) (lf 1008901985317683246) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311441748119) (lf 972852294557827080) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896983) (lf 1107999870830952518) (lf 7986896983) (lf 7986896983)) (lf 86866653331472))) (node (node (node (lf 13423149193) (lf 1080981565829988368) (lf 13423149193) (lf 13423149193)) (node (lf 1466523) (lf 1080958476085739564) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1062946279485440048) (lf 6376054815) (lf 6376054815)) (lf 3440927)) (node (node (lf 172041) (lf 954868684588482588) (lf 172041) (lf 172041)) (node (lf 57730333745161) (lf 123158188687456) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 7969633027961332547596) (lf 15638257831) (lf 15638257831)) (lf 3375457)) (node (node (lf 97318121824393) (lf 105565331374110) (lf 97318121824393) (lf 97318121824393)) (node (lf 12322920488879339945998) (lf 1080981571198910550) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192058031) (lf 972891879727890468) (lf 132507192058031) (lf 132507192058031)) (lf 918828887084204067)) (node (node (lf 8781442908838841073806) (lf 109964049055816) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5973401685) (lf 972862741059141644) (lf 5973401685) (lf 5973401685)) (lf 974937) (lf 98967589584912))) (node (node (node (lf 112161730035853) (lf 98967322066972) (lf 112161730035853) (lf 112161730035853)) (node (lf 8523341855) (lf 1080962878293278766) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 1062958374113345606) (lf 1843423) (lf 1843423)) (lf 3391789)) (node (node (lf 14832345229) (lf 1008892084881047580) (lf 14832345229) (lf 14832345229)) (node (lf 119310502109321) (lf 1144037462735044704) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 8707836057283482812428) (lf 132506789159081) (lf 132506789159081)) (lf 3285391)) (node (node (lf 15772000427) (lf 7896125284738862252062) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 1144031961552699470) (lf 1744981) (lf 1744981)) (node (lf 1657386792527921200) (lf 1107999868683468838) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 123158187999299)) (node (node (lf 106114751783081) (lf 1008923975550238806) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709622493385) (lf 1062934733740933134) (lf 123709622493385) (lf 123709622493385)) (lf 14093884496544902398014) (lf 963865983540641808))) (node (node (node (lf 26939175854089) (lf 8264916049926136627228) (lf 26939175854089) (lf 26939175854089)) (node (lf 1613893) (lf 8855337970971087274030) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1108015261108060268) (lf 7315726437) (lf 7315726437)) (lf 3227973)) (node (node (lf 123158188507292) (lf 918826693564137502) (lf 123158188507292) (lf 123158188507292)) (node (lf 99740291179273090748661770) (lf 116560447045710) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 936831195797438484) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 95119232770189) (lf 783720904437121068) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 96767426125872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 8781695110963702595632) (lf 16577896691) (lf 16577896691)) (lf 100066027339792)) (node (node (lf 134702322573461) (lf 100067639132204) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810643) (lf 747682760361295894) (lf 1810643) (lf 1810643)) (lf 3195139) (lf 112162400469008))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 139650191573008) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 9002857884217955877012) (lf 963869287847215148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 972862741730230294) (lf 1826971) (lf 1826971)) (lf 3416479)) (node (node (lf 1225005488064806920) (lf 864786796436111388) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 11953940565910847266882) (lf 9371864819434403758126) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315693637) (lf 936826796945555464) (lf 7315693637) (lf 7315693637)) (lf 3211591)) (node (node (lf 352291) (lf 1144006674933071902) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 1008922876978135124) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144620) (lf 9076590799171296296980) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506559)) (node (node (lf 130304812884133) (lf 918828893258481708) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106488855) (lf 698140414741495816) (lf 48934106488855) (lf 48934106488855)) (node (lf 1108019665060905138) (lf 1044949475913433156) (lf 1108019665060905138) (lf 1108019665060905138)) (lf 954848888546885648))) (node (node (node (lf 1543626759) (lf 1080976068271767568) (lf 1543626759) (lf 1543626759)) (node (lf 516123) (lf 1080969475228827692) (lf 516123) (lf 516123)) (node (lf 1810645) (lf 114360350629926) (lf 1810645) (lf 1810645)) (lf 3408145)) (node (node (lf 5838725143) (lf 1144013271868620828) (lf 5838725143) (lf 5838725143)) (node (lf 15436792007) (lf 12886393012) (lf 15436792007) (lf 15436792007)) (node (lf 7047274567) (lf 936856483759947784) (lf 7047274567) (lf 7047274567)) (lf 3539285)) (node (node (lf 10847144907794593103878) (lf 8264925058224903012382) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8117504253868195217548) (lf 1080976073640771660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897071) (lf 7969876227838769135638) (lf 62129856897071) (lf 62129856897071)) (lf 1144000075715338268)) (node (node (lf 91277957943850287122169870) (lf 12080971854) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415255) (lf 1107970729612066824) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 1098997070293794904) (lf 140204310192311) (lf 140204310192311)) (lf 94569274638352))) (node (node (node (lf 42333143932939) (lf 6346391615862070296604) (lf 42333143932939) (lf 42333143932939)) (node (lf 12953559213) (lf 9371909854331165917228) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 972885277557686299) (lf 15101321375) (lf 15101321375)) (lf 3195173)) (node (node (lf 237595) (lf 7822320292945868685340) (lf 237595) (lf 237595)) (node (lf 110514274869385) (lf 963882482523619404) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 936845488911941644) (lf 16577781927) (lf 16577781927)) (lf 3514795)) (node (node (lf 128104984289417) (lf 1080963976731164702) (lf 128104984289417) (lf 128104984289417)) (node (lf 1080987069898653896) (lf 1144026463994495052) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1080995317913796782) (lf 1107999868549251108) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 12080234531)) (node (node (lf 26941189365777) (lf 123158188589152) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510288981) (lf 1107970729880502284) (lf 6510288981) (lf 6510288981)) (lf 1040507) (lf 954857684640038928))) (node (node (node (lf 43433863553039) (lf 954855490448949276) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292319) (lf 1008906383766847534) (lf 12819292319) (lf 12819292319)) (node (lf 1843409) (lf 127557308735592) (lf 1843409) (lf 1843409)) (lf 3506479)) (node (node (lf 10551960982613777399822) (lf 8265105201110486532124) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107668906121) (lf 116561118937172) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110232232) (lf 936845489046159374) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457393)) (node (node (lf 59926672416805) (lf 1008893184392675358) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762089264516544363790356) (lf 8855446078252865290324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 972891880533196848) (lf 132507192074449) (lf 132507192074449)) (lf 123151745400899)) (node (node (lf 1080961229026328744) (lf 1144046258022760560) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123159866687688) (lf 738675560972320788) (lf 123159866687688) (lf 123159866687688)) (lf 2089185) (lf 12886376464)))) (node (node (node (node (lf 1613961) (lf 116561118134288) (lf 1613961) (lf 1613961)) (node (lf 135801968320663) (lf 105565331488812) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920077649821850) (lf 792723704772952100) (lf 999920077649821850) (lf 999920077649821850)) (lf 3547567)) (node (node (lf 1946329107) (lf 7822203199355556839452) (lf 1946329107) (lf 1946329107)) (node (lf 14295834821) (lf 1080959575597367342) (lf 14295834821) (lf 14295834821)) (node (lf 6778560549) (lf 8707529810309797806088) (lf 6778560549) (lf 6778560549)) (lf 3424585)) (node (node (lf 1315106069726666786) (lf 864785697058684958) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12249124496039062568972) (lf 1144037462869262432) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726061) (lf 1062963871201722388) (lf 15906726061) (lf 15906726061)) (lf 109955995164688)) (node (node (lf 8707655931444491223180) (lf 98967724818478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 65426780905495) (lf 882780298318929928) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 1107999870696734788) (lf 16443662517) (lf 16443662517)) (lf 1144000075715018768))) (node (node (node (lf 4764917767) (lf 131948912164880) (lf 4764917767) (lf 4764917767)) (node (lf 1548467) (lf 918828887218683948) (lf 1548467) (lf 1548467)) (node (lf 1810589) (lf 1071947981182058534) (lf 1810589) (lf 1810589)) (lf 3391773)) (node (node (lf 14362787991) (lf 963870386285101084) (lf 14362787991) (lf 14362787991)) (node (lf 40136939708425) (lf 123157517598816) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1062963870396416008) (lf 7449927719) (lf 7449927719)) (lf 3539287)) (node (node (lf 127005875314855) (lf 105565197156382) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854109071898083468) (lf 131954281152590) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291535) (lf 936839992964333604) (lf 69826438291535) (lf 69826438291535)) (lf 86866653634590)) (node (node (lf 131403519221903) (lf 139650057699454) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191327264458147414166) (lf 738675560435449868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280234678) (lf 1099005866386817128) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 112161460944912))) (node (node (node (lf 42334217805837) (lf 7526983236581629083676) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685058205) (lf 100067639148590) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1062957274601717828) (lf 1843297) (lf 1843297)) (lf 3326245)) (node (node (lf 1302683) (lf 918820091125661724) (lf 1302683) (lf 1302683)) (node (lf 128107668906183) (lf 131953475846222) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161895) (lf 8781442889593360089100) (lf 7584161895) (lf 7584161895)) (lf 3178857)) (node (node (lf 1044928033423917192) (lf 105563720106014) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1080987069898653896) (lf 9371909871923351961676) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 936856485773213734) (lf 62129856946281) (lf 62129856946281)) (lf 12214452291)) (node (node (lf 1369121227842879504) (lf 1080973873006903368) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510288969) (lf 747682759824424974) (lf 6510288969) (lf 6510288969)) (lf 2007229) (lf 98967723819024))) (node (node (node (lf 11678236815) (lf 6420241642551826022428) (lf 11678236815) (lf 11678236815)) (node (lf 17114325151) (lf 105564793847854) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 1044953871208480856) (lf 1892581) (lf 1892581)) (lf 3244337)) (node (node (lf 8191210140077751713934) (lf 9371954881531346681884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262138234951729288) (lf 139650863120510) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 972891878251495438) (lf 16040960235) (lf 16040960235)) (lf 3277173)) (node (node (lf 90673421238059478307651620) (lf 9371900839435329765406) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510599237781) (lf 9371954913417183887446) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057856689) (lf 1098992670099800112) (lf 132507057856689) (lf 132507057856689)) (lf 1144031961552699459)) (node (node (lf 1466419) (lf 7527055302971760164908) (lf 1466419) (lf 1466419)) (node (lf 761931) (lf 114359612375060) (lf 761931) (lf 761931)) (lf 1974497) (lf 116560312827920)))) (node (node (node (node (lf 1351829) (lf 139650862661648) (lf 1351829) (lf 1351829)) (node (lf 1107986125593821334) (lf 1008906383632629804) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321693) (lf 1044925283906158628) (lf 6510321693) (lf 6510321693)) (lf 3293449)) (node (node (lf 14295474325) (lf 9371729701549977747484) (lf 14295474325) (lf 14295474325)) (node (lf 47834058006599) (lf 8855392014166615818286) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241445) (lf 936831194992132104) (lf 15638241445) (lf 15638241445)) (lf 3457357)) (node (node (lf 11611218085) (lf 8264916051025648255006) (lf 11611218085) (lf 11611218085)) (node (lf 130305886871749) (lf 954873085050912840) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 936838892513165334) (lf 15906676941) (lf 15906676941)) (lf 131948912074768)) (node (node (lf 1433647) (lf 918829992770109486) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 114359612276744) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1103514964915290292) (lf 1062963874557165638) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 105563719712784))) (node (node (node (lf 4899086345) (lf 1080980466318344208) (lf 4899086345) (lf 4899086345)) (node (lf 1564843) (lf 8855355984270085161004) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 114361021718576) (lf 6510338079) (lf 6510338079)) (lf 3522845)) (node (node (lf 188425) (lf 900825489059938332) (lf 188425) (lf 188425)) (node (lf 57730333745221) (lf 12886376526) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 8560262102494514708488) (lf 16040927463) (lf 16040927463)) (lf 3473755)) (node (node (lf 126456052433063) (lf 1008905283181477918) (lf 126456052433063) (lf 126456052433063)) (node (lf 61028197523471) (lf 1080980471687282772) (lf 61028197523471) (lf 61028197523471)) (node (lf 110620845065368920025317422) (lf 936857585150640164) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080950779504255006)) (node (node (lf 131403384938639) (lf 117659959361622) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777753) (lf 882790748511567884) (lf 1777753) (lf 1777753)) (node (lf 974965) (lf 1099009164921700462) (lf 974965) (lf 974965)) (lf 131952670539792))) (node (node (node (lf 13758603405) (lf 9371657643955939688476) (lf 13758603405) (lf 13758603405)) (node (lf 1548445) (lf 954862088726675502) (lf 1548445) (lf 1548445)) (node (lf 193520556818524) (lf 972886377069330459) (lf 193520556818524) (lf 193520556818524)) (lf 3309863)) (node (node (lf 10478164998020038606868) (lf 8855355975473992138780) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128107132035269) (lf 1080981570393604182) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 972891878117277708) (lf 128108608430249) (lf 128108608430249)) (lf 3244397)) (node (node (lf 3154485291) (lf 1144019869072605214) (lf 3154485291) (lf 3154485291)) (node (lf 14430150867) (lf 1008922871206674510) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171752) (lf 1062963872409681958) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 12885540931)) (node (node (lf 97318524526761) (lf 139649252048974) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709622509781) (lf 114359612325902) (lf 123709622509781) (lf 123709622509781)) (lf 2089087) (lf 918829986595848208))) (node (node (node (lf 11678236815) (lf 7379472334386467536924) (lf 11678236815) (lf 11678236815)) (node (lf 581699) (lf 1144019870146347054) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1071984265065775208) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 15101075613) (lf 98967322083358) (lf 15101075613) (lf 15101075613)) (node (lf 5302231115) (lf 1008918478931624012) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 8781623034677966864398) (lf 16040943787) (lf 16040943787)) (lf 3187075)) (node (node (lf 97318390292645) (lf 8855446048566051340318) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406084) (lf 85221547401228) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16174948529) (lf 8781623053369664536624) (lf 16174948529) (lf 16174948529)) (lf 774704900767711248)) (node (node (lf 133053122248883) (lf 8264925065921484406828) (lf 133053122248883) (lf 133053122248883)) (node (lf 680011) (lf 1071941933398343700) (lf 680011) (lf 680011)) (lf 139654084690112) (lf 139650057355280)))) (node (node (node (node (lf 1006706695) (lf 1008916274136809488) (lf 1006706695) (lf 1006706695)) (node (lf 499755) (lf 918839888643194924) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 1107975678689460260) (lf 15101305045) (lf 15101305045)) (lf 3178765)) (node (node (lf 1237015) (lf 954862087518715932) (lf 1237015) (lf 1237015)) (node (lf 127008023060679) (lf 9371909855430677545006) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 936839991085285384) (lf 16443547813) (lf 16443547813)) (lf 3539279)) (node (node (lf 125906229502117) (lf 7379481342685233922078) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323533) (lf 1144024269400817736) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 936839992024809494) (lf 1957999) (lf 1957999)) (lf 85767142006812)) (node (node (lf 61026049777679) (lf 1080959579355742254) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610110881991) (lf 1044920334828765192) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 8707836089169320017990) (lf 8523800663) (lf 8523800663)) (lf 963857187447488528))) (node (node (node (lf 1006739467) (lf 1144031961552699408) (lf 1006739467) (lf 1006739467)) (node (lf 1400987) (lf 1144008871808450604) (lf 1400987) (lf 1400987)) (node (lf 8523604047) (lf 1071953478740197424) (lf 8523604047) (lf 8523604047)) (lf 3473695)) (node (node (lf 5972860937) (lf 963875883843239964) (lf 5972860937) (lf 5972860937)) (node (lf 12101460469257547055112) (lf 131954281709680) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577847527) (lf 6493920523659648335884) (lf 16577847527) (lf 16577847527)) (lf 3408225)) (node (node (lf 128104984289447) (lf 918834390145531934) (lf 128104984289447) (lf 128104984289447)) (node (lf 12322920488879339913230) (lf 1144031965982212182) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140203773485231) (lf 1044949473765949476) (lf 140203773485231) (lf 140203773485231)) (lf 95662746656814)) (node (node (lf 8781505959783715651726) (lf 112163072311372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510288983) (lf 1044920335097200652) (lf 6510288983) (lf 6510288983)) (lf 958569) (lf 100067101212688))) (node (node (node (lf 1171471) (lf 100066833694748) (lf 1171471) (lf 1171471)) (node (lf 12953575607) (lf 1144013273076580398) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 1071965573368102982) (lf 15101305049) (lf 15101305049)) (lf 3457325)) (node (node (lf 8117414155484147122316) (lf 1080949679992717340) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128106595131529) (lf 1144046258828066928) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 936838891976294414) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309935)) (node (node (lf 15772016811) (lf 8265060166213724373022) (lf 15772016811) (lf 15772016811)) (node (lf 64327403610181) (lf 1080987063388209230) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 936856486444302384) (lf 132507192107241) (lf 132507192107241)) (lf 131954281152579)) (node (node (lf 132503030849705) (lf 1080981569588297814) (lf 132503030849705) (lf 132503030849705)) (node (lf 1008925627905638600) (lf 1071941932995690510) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 14093884496544365527102) (lf 1008901980485435408))) (node (node (node (lf 26939175837705) (lf 8855211860285916020764) (lf 26939175837705) (lf 26939175837705)) (node (lf 46734412161093) (lf 9371846805035894243374) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1099009161364930670) (lf 7852597349) (lf 7852597349)) (lf 3260741)) (node (node (lf 15033958558) (lf 92369580572702) (lf 15033958558) (lf 15033958558)) (node (lf 15772262603) (lf 117659958689870) (lf 15772262603) (lf 15772262603)) (node (lf 59930564993069) (lf 8707538824106122330132) (lf 59930564993069) (lf 59930564993069)) (lf 3383707)) (node (node (lf 130303739125925) (lf 98967590600748) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002017000365523092) (lf 130852286586990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 9076843016143592292400) (lf 16443662547) (lf 16443662547)) (lf 105563585478672)) (node (node (lf 846776247694688404) (lf 105565197271084) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 792718756635082774) (lf 1810635) (lf 1810635)) (lf 3219847) (lf 12214452240))))) (node (node (node (node (node (lf 1155209) (lf 109964048269328) (lf 1155209) (lf 1155209)) (node (lf 1098981675319459988) (lf 1008905284121002028) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728715) (lf 1044920335768289302) (lf 1728715) (lf 1728715)) (lf 3449251)) (node (node (lf 1225005488064790536) (lf 7379481341585722294300) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 11953940565911115702338) (lf 954858784151945262) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315693605) (lf 7969633025762309292040) (lf 7315693605) (lf 7315693605)) (lf 3227975)) (node (node (lf 417827) (lf 6420241643651337650206) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 1080981570527821910) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 936856484565254164) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 94562496643088)) (node (node (lf 130303739076749) (lf 954857690277511212) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254295) (lf 738675560167014408) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 1062963874422947908) (lf 2007157) (lf 2007157)) (lf 963856087935844368))) (node (node (node (lf 2617368583) (lf 1144026463994478608) (lf 2617368583) (lf 2617368583)) (node (lf 1007679) (lf 1144019870012129324) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 972868789379727398) (lf 14832803997) (lf 14832803997)) (lf 3457297)) (node (node (lf 118209782210711) (lf 105565331357724) (lf 118209782210711) (lf 118209782210711)) (node (lf 1646665) (lf 112162401321036) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 936857583271591944) (lf 7047274535) (lf 7047274535)) (lf 3359063)) (node (node (lf 1324114368157466630) (lf 8855220868584682405918) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707800064226900869260) (lf 1144026468424073292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574799) (lf 936857584211116054) (lf 69826572574799) (lf 69826572574799)) (lf 98966650249246)) (node (node (lf 91277957943850287122137102) (lf 116560313516116) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 698136016963354636) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 1108004269548552280) (lf 135805189939383) (lf 135805189939383)) (lf 95668786282512))) (node (node (node (lf 24740957921293) (lf 810734804814512156) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953559197) (lf 8855446056262632734764) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 972885282054144068) (lf 17114587351) (lf 17114587351)) (lf 3227941)) (node (node (lf 253979) (lf 8265042150715703230492) (lf 253979) (lf 253979)) (node (lf 119311039013063) (lf 1080976072835465292) (lf 119311039013063) (lf 119311039013063)) (node (lf 15503777959) (lf 7969786150348663422988) (lf 15503777959) (lf 15503777959)) (lf 3539297)) (node (node (lf 792726454291169416) (lf 1144014371514466334) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131955422757064) (lf 9371900864724097204300) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144046262788374702) (lf 8707836070477622345764) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 123157382692931)) (node (node (lf 62125695688749) (lf 131954281611376) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510288981) (lf 698139315632504846) (lf 6510288981) (lf 6510288981)) (lf 1007731) (lf 1008900880973791248))) (node (node (node (lf 43432789794827) (lf 963862689703706652) (lf 43432789794827) (lf 43432789794827)) (node (lf 17114325175) (lf 1144014372588208174) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 129756331991148) (lf 843877) (lf 843877)) (lf 3522863)) (node (node (lf 10671546511) (lf 8855401011470265925660) (lf 10671546511) (lf 10671546511)) (node (lf 8560262142083443769540) (lf 117660630564950) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992018976014504) (lf 7969786151448175050766) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3482023)) (node (node (lf 59926672416781) (lf 1080950779504345118) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400632852) (lf 9371954912317672259668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194321) (lf 1044949474571255856) (lf 16175194321) (lf 16175194321)) (lf 131948912164931)) (node (node (lf 1080969475564880044) (lf 810743601981407276) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123159866671304) (lf 792718756500865044) (lf 123159866671304) (lf 123159866671304)) (lf 2089153) (lf 109963242962960)))) (node (node (node (node (lf 1220749) (lf 117660629778448) (lf 1220749) (lf 1220749)) (node (lf 855784546461073558) (lf 918834391085056044) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810525) (lf 882795697320525860) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 46731190509587) (lf 7895990175650529263644) (lf 46731190509587) (lf 46731190509587)) (node (lf 14295867589) (lf 1144009971320078382) (lf 14295867589) (lf 14295867589)) (node (lf 15906709733) (lf 8781316786604770230280) (lf 15906709733) (lf 15906709733)) (lf 3457353)) (node (node (lf 160535408844834) (lf 7527046288075924013086) (lf 160535408844834) (lf 160535408844834)) (node (lf 12249124504285601153036) (lf 1144046258962284656) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177933) (lf 1071971070456479764) (lf 16175177933) (lf 16175177933)) (lf 5235040272)) (node (node (lf 8707709976289488486540) (lf 100067236446254) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151174) (lf 882790748243132424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547861) (lf 9076770969544670511172) (lf 16443547861) (lf 16443547861)) (lf 774706000279355408))) (node (node (node (lf 4765048839) (lf 139646433083408) (lf 4765048839) (lf 4765048839)) (node (lf 1548459) (lf 7822338316140471222316) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1107976778201088038) (lf 6510338135) (lf 6510338135)) (lf 3440925)) (node (node (lf 1543675913) (lf 1008906382558887964) (lf 1543675913) (lf 1543675913)) (node (lf 57730333745223) (lf 139650192015486) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 1071971069651173384) (lf 7986798663) (lf 7986798663)) (lf 3359067)) (node (node (lf 127005875364007) (lf 918833290633904158) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 139650862661710) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438291503) (lf 936845490522554404) (lf 69826438291503) (lf 69826438291503)) (lf 954849988058832926)) (node (node (lf 96218744414351) (lf 12886393000) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571222) (lf 747674506507804684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 1108013065641574504) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 116559507521552))) (node (node (node (lf 9887652997286160605194) (lf 7895918118056491204636) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1548469) (lf 105565197287470) (lf 1548469) (lf 1548469)) (node (lf 1585320401457348696) (lf 1071964473856475204) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162407)) (node (node (lf 1286173) (lf 7822338307344378200092) (lf 1286173) (lf 1286173)) (node (lf 119310502125705) (lf 139650057355342) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584161893) (lf 9002803818478277361676) (lf 7584161893) (lf 7584161893)) (lf 3211625)) (node (node (lf 1044931881915957384) (lf 954868684722700318) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1728595) (lf 8855446073854818779212) (lf 1728595) (lf 1728595)) (node (lf 62129856946225) (lf 936857585284857894) (lf 62129856946225) (lf 62129856946225)) (lf 139650191573059)) (node (node (lf 1369155862660497452) (lf 112161460961356) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 6510288969) (lf 792718756098211854) (lf 6510288969) (lf 6510288969)) (lf 1941725) (lf 100067235446800))) (node (node (node (lf 1294479) (lf 810742501396021276) (lf 1294479) (lf 1294479)) (node (lf 1581247) (lf 954868685796442158) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1062968269717995608) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 12953313437) (lf 9372026939125384740892) (lf 12953313437) (lf 12953313437)) (node (lf 8560262142083443769480) (lf 1008916279908368456) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 1044949472289554446) (lf 15906726091) (lf 15906726091)) (lf 3252619)) (node (node (lf 90673421184014633310388236) (lf 8265105202209998159902) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 134704738771141) (lf 9372026971011221946454) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175177937) (lf 1107999869354557488) (lf 16175177937) (lf 16175177937)) (lf 1144037459110920259)) (node (node (lf 12282405043) (lf 783720898397323308) (lf 12282405043) (lf 12282405043)) (node (lf 1007709) (lf 972862741596012564) (lf 1007709) (lf 1007709)) (lf 1974465) (lf 117659824472080)))) (node (node (node (node (lf 1613973) (lf 918844280247222288) (lf 1613973) (lf 1613973)) (node (lf 1107989974220062870) (lf 1080963977670688812) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820749) (lf 1062939682415673380) (lf 6241820749) (lf 6241820749)) (lf 3326217)) (node (node (lf 117110136348821) (lf 100067639001116) (lf 117110136348821) (lf 117110136348821)) (node (lf 98531217785703672605851654) (lf 9371900848231422787630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 8707538817509052563464) (lf 16443613413) (lf 16443613413)) (lf 3490125)) (node (node (lf 125905692598437) (lf 9371720695450234617886) (lf 125905692598437) (lf 125905692598437)) (node (lf 130305886871693) (lf 963880284305670216) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 7969732112650693017622) (lf 15906676909) (lf 15906676909)) (lf 139646432993296)) (node (node (lf 26941189316623) (lf 95668786544686) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 972852292208517128) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1071971073811923014) (lf 2023543) (lf 2023543)) (lf 900806791724777488))) (node (node (node (lf 1188989885118226438) (lf 1144030862041055248) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1564827) (lf 9371864818334892130348) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 972874286937866288) (lf 6376054863) (lf 6376054863)) (lf 3359007)) (node (node (lf 5972877321) (lf 918839887569453084) (lf 5972877321) (lf 5972877321)) (node (lf 48933166948361) (lf 116561118920788) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 8781623031379431981064) (lf 16577798375) (lf 16577798375)) (lf 3539291)) (node (node (lf 92919941079177) (lf 1080962877219536926) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322920488879339946054) (lf 1144030866470584404) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 110621361574202983892762670) (lf 7969885242734605287460) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1144001175226966046)) (node (node (lf 7010555477762724118670) (lf 123157517500512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332287348821) (lf 891797947766325260) (lf 53332287348821) (lf 53332287348821)) (lf 7986815065) (lf 139649252048912))) (node (node (node (lf 13758734477) (lf 774711505353801756) (lf 13758734477) (lf 13758734477)) (node (lf 4228243487) (lf 963869287981432878) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818520) (lf 972886381565771846) (lf 193520556818520) (lf 193520556818520)) (lf 3326247)) (node (node (lf 10478164998020038606860) (lf 9371864809538799108124) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 114912455598217) (lf 1144031965176905814) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388457) (lf 1062963870664851468) (lf 132506789388457) (lf 132506789388457)) (lf 3342701)) (node (node (lf 7181033515) (lf 918821190637289502) (lf 7181033515) (lf 7181033515)) (node (lf 16309215443) (lf 1144030862041055310) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662171696) (lf 1071971071664439334) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 116561118134339)) (node (node (lf 106114751783085) (lf 1080980470076670036) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441764553) (lf 972862741193359374) (lf 119311441764553) (lf 119311441764553)) (lf 14093884496544902529118) (lf 95662746484752))) (node (node (node (lf 9346855575561) (lf 7527046286976412385308) (lf 9346855575561) (lf 9346855575561)) (node (lf 614467) (lf 900815588220796974) (lf 614467) (lf 614467)) (node (lf 133056612319460) (lf 1099005862830047336) (lf 133056612319460) (lf 133056612319460)) (lf 3178821)) (node (node (lf 12886196380) (lf 105564391850014) (lf 12886196380) (lf 12886196380)) (node (lf 7181279307) (lf 1080976072969683020) (lf 7181279307) (lf 7181279307)) (node (lf 15772246187) (lf 6051207677487115059220) (lf 15772246187) (lf 15772246187)) (lf 3219847)) (node (node (lf 97318390292621) (lf 9371954882630858309662) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117540287063797563540) (lf 85221681618958) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 9002983982254581809200) (lf 1990771) (lf 1990771)) (lf 783712100156669968)) (node (node (lf 99517816152213) (lf 8855220876281263800364) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608356753915930) (lf 1107970730417373204) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371) (lf 12886392848)))) (node (node (node (node (lf 1543577607) (lf 1080973869248479248) (lf 1543577607) (lf 1543577607)) (node (lf 1007677) (lf 105564659630124) (lf 1007677) (lf 1007677)) (node (lf 15101305037) (lf 792724804284579878) (lf 15101305037) (lf 15101305037)) (lf 3195149)) (node (node (lf 2080563219) (lf 963869286773473308) (lf 2080563219) (lf 2080563219)) (node (lf 14362935495) (lf 8855446057362144362542) (lf 14362935495) (lf 14362935495)) (node (lf 1892455) (lf 936845488643506184) (lf 1892455) (lf 1892455)) (lf 3375445)) (node (node (lf 1026919682631073957) (lf 7527055295275178770462) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 130306960629957) (lf 112163071574092) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574827) (lf 936845489583030294) (lf 69826572574827) (lf 69826572574827)) (lf 1008892084880957468)) (node (node (lf 91276186993368266130636814) (lf 1144009974139043886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122610110881943) (lf 1062934733338279944) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310421687) (lf 1044953874765250648) (lf 140204310421687) (lf 140204310421687)) (lf 1008893184392282128))) (node (node (node (lf 80396297311661228071944203) (lf 1080987063388209168) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 855787295240175770) (lf 8265096202707324796972) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6375989279) (lf 891820483057057819) (lf 6375989279) (lf 6375989279)) (lf 3490079)) (node (node (lf 729109) (lf 1080969474155085852) (lf 729109) (lf 729109)) (node (lf 114912455614661) (lf 139650863104126) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 936830095748923404) (lf 16040911047) (lf 16040911047)) (lf 3440993)) (node (node (lf 128104447402121) (lf 100066161967134) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644899552838074382) (lf 1144046259633373296) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773452463) (lf 1062963872275464228) (lf 140203773452463) (lf 140203773452463)) (lf 1008901980485435427)) (node (node (lf 8781505959783715618958) (lf 12886278222) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510288983) (lf 1062934733606715404) (lf 6510288983) (lf 6510288983)) (lf 958553) (lf 105564659351568))) (node (node (node (lf 17043571204107) (lf 105564391833628) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953575599) (lf 105565331505198) (lf 12953575599) (lf 12953575599)) (node (lf 15101272273) (lf 1098987171132375110) (lf 15101272273) (lf 15101272273)) (lf 3359023)) (node (node (lf 1302559) (lf 1144000075715428380) (lf 1302559) (lf 1302559)) (node (lf 128107668971721) (lf 109964049170504) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110461608) (lf 7969732108252646506510) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342703)) (node (node (lf 128654538801323) (lf 8855355976573503766558) (lf 128654538801323) (lf 128654538801323)) (node (lf 48933972254741) (lf 1144037459110920270) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194349) (lf 7969876242132420296752) (lf 16175194349) (lf 16175194349)) (lf 139650862661699)) (node (node (lf 106114751766697) (lf 1144031964371599446) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008925627905638600) (lf 1098963530759962638) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 17114783983) (lf 1080959575597105168))) (node (node (node (lf 10035244958226898321416) (lf 9371720694350722990108) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97926681115943860034904130) (lf 918829986730311726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 1108016360619688046) (lf 7047258181) (lf 7047258181)) (lf 3293509)) (node (node (lf 15033958556) (lf 963862689837924382) (lf 15033958556) (lf 15033958556)) (node (lf 15705145547) (lf 123157516910670) (lf 15705145547) (lf 15705145547)) (node (lf 62129722662989) (lf 936838892378947604) (lf 62129722662989) (lf 62129722662989)) (lf 3408255)) (node (node (lf 130303739125901) (lf 100067102228524) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834291348) (lf 698134917183275016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662515) (lf 936857587298123844) (lf 16443662515) (lf 16443662515)) (lf 900805692213133328)) (node (node (lf 1098981675319574692) (lf 918833291573428268) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810587) (lf 882790749182656534) (lf 1810587) (lf 1810587)) (lf 3227907) (lf 117659958689808))))) (node (node (node (node (node (lf 1220745) (lf 112163071557648) (lf 1220745) (lf 1220745)) (node (lf 100617327796375) (lf 1080962878159061036) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 1062934734277804054) (lf 1728667) (lf 1728667)) (lf 3482023)) (node (node (lf 1543675923) (lf 7527055294175667142684) (lf 1543675923) (lf 1543675923)) (node (lf 117111747322053) (lf 963865983540903982) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 6493920521460625080328) (lf 7852564549) (lf 7852564549)) (lf 3293511)) (node (node (lf 1351717) (lf 810742501530239006) (lf 1351717) (lf 1351717)) (node (lf 12249124504285601153092) (lf 1144031965311123542) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429720636300764741676) (lf 972891878654148628) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 12885450768)) (node (node (lf 6936768500368374268044) (lf 963864889532268588) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65426781003847) (lf 747682759421771784) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675403390463279188) (lf 1071971073677705284) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 1008892084880637968))) (node (node (node (lf 4764852231) (lf 117653516173328) (lf 4764852231) (lf 4764852231)) (node (lf 417835) (lf 7527172396562072010796) (lf 417835) (lf 417835)) (node (lf 1810637) (lf 1044926383417786406) (lf 1810637) (lf 1810637)) (lf 3522833)) (node (node (lf 12215107735) (lf 918834390011314204) (lf 12215107735) (lf 12215107735)) (node (lf 48933166964805) (lf 12215287886) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 972891877848842248) (lf 7986864231) (lf 7986864231)) (lf 3424599)) (node (node (lf 100617059377319) (lf 9371729702649489375262) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898132620) (lf 116561118134350) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 972891878788366358) (lf 69826572574767) (lf 69826572574767)) (lf 105563720015902)) (node (node (lf 97318524477583) (lf 117659825143894) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804116066455) (lf 698139315498287116) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365782) (lf 1062977069367787624) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 12215189520))) (node (node (node (lf 42333143965709) (lf 864778000342958108) (lf 42333143965709) (lf 42333143965709)) (node (lf 1581245) (lf 9371954890327439704108) (lf 1581245) (lf 1581245)) (node (lf 14967038111) (lf 972885279906660420) (lf 14967038111) (lf 14967038111)) (lf 3260709)) (node (node (lf 221195) (lf 8855337961075482624028) (lf 221195) (lf 221195)) (node (lf 128107132035271) (lf 1144026467618766924) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 8560081960708442816524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162467)) (node (node (lf 1044931881915957412) (lf 900825489194156062) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131956429430988) (lf 8265105227498765598796) (lf 131956429430988) (lf 131956429430988)) (node (lf 1144046262788341934) (lf 9076770951952484466724) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 139650057355331)) (node (node (lf 62125695688721) (lf 139650863005822) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973385289) (lf 698140415144149006) (lf 5973385289) (lf 5973385289)) (lf 1007723) (lf 1080958476085461008))) (node (node (node (lf 43433863667727) (lf 1080956280015552540) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226783) (lf 900825490267897902) (lf 12819226783) (lf 12819226783)) (node (lf 827459) (lf 130855843618926) (lf 827459) (lf 827459)) (lf 3178801)) (node (node (lf 12819095703) (lf 9371909845535072895004) (lf 12819095703) (lf 12819095703)) (node (lf 7969930299079227113608) (lf 123158188703840) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 8781442890692871716878) (lf 7449976939) (lf 7449976939)) (lf 3506545)) (node (node (lf 59926403915789) (lf 1144001175227056158) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400518164) (lf 9372026969911710318676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175177961) (lf 1062963873080770608) (lf 16175177961) (lf 16175177961)) (lf 139646433083459)) (node (node (lf 1080969475564880040) (lf 819750801236148268) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 778333) (lf 882790749048438804) (lf 778333) (lf 778333)) (lf 17114734785) (lf 112162266251280)))) (node (node (node (node (lf 1351821) (lf 123158187999248) (lf 1351821) (lf 1351821)) (node (lf 1107989974220161190) (lf 100067101491244) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321749) (lf 891802896575283236) (lf 6510321749) (lf 6510321749)) (lf 3211529)) (node (node (lf 5704491029) (lf 8264925057125391384604) (lf 5704491029) (lf 5704491029)) (node (lf 1026937276964864197) (lf 7896161322331974303790) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443580645) (lf 6124994647185017716744) (lf 16443580645) (lf 16443580645)) (lf 3162443)) (node (node (lf 1315106069726666786) (lf 774706002561171486) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12249124504285601103884) (lf 918844288031883336) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177901) (lf 8781623037976501747732) (lf 16175177901) (lf 16175177901)) (lf 117653516083216)) (node (node (lf 8707709974640019669132) (lf 105564794585134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103366625961301253300994070) (lf 891787497707888648) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547829) (lf 972891882009591878) (lf 16443547829) (lf 16443547829)) (lf 783713199668314128))) (node (node (node (lf 1122313) (lf 963886874261880848) (lf 1122313) (lf 1122313)) (node (lf 1548443) (lf 7896125292435443646508) (lf 1548443) (lf 1548443)) (node (lf 6510338127) (lf 882802294390292528) (lf 6510338127) (lf 6510338127)) (lf 3473693)) (node (node (lf 188437) (lf 1080963976596946972) (lf 188437) (lf 188437)) (node (lf 48933166964745) (lf 109964049154120) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 1098992667415445512) (lf 7986798631) (lf 7986798631)) (lf 3391835)) (node (node (lf 126455515512999) (lf 98966650339358) (lf 126455515512999) (lf 126455515512999)) (node (lf 43435743043599) (lf 963886881375436884) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438094895) (lf 7969786163542802956324) (lf 69826438094895) (lf 69826438094895)) (lf 963857187447791646)) (node (node (lf 131403384971431) (lf 12215189582) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076770979996205891734) (lf 747682759690207244) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050110474928310) (lf 1071986467645800556) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 117659019165712))) (node (node (node (lf 9887797121270329483274) (lf 8264852999531353325596) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12684992669) (lf 918833291707645998) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348696) (lf 1107993270875504708) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211559)) (node (node (lf 10478020865789331144716) (lf 7896125283639350624284) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 128106595147913) (lf 1144030865665278036) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584161865) (lf 9076590794773249785868) (lf 7584161865) (lf 7584161865)) (lf 3309929)) (node (node (lf 1044931881915941000) (lf 963875883977457694) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5839167571) (lf 9371954907919625748556) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 8560181054193896308774) (lf 62129856913457) (lf 62129856913457)) (lf 109964048269379)) (node (node (lf 11216124826914795126800) (lf 1144026466813460556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 794713) (lf 882790748645785614) (lf 794713) (lf 794713)) (lf 1941693) (lf 105564793585680))) (node (node (node (lf 1425551) (lf 819749700650762268) (lf 1425551) (lf 1425551)) (node (lf 1581233) (lf 963875885051199534) (lf 1581233) (lf 1581233)) (node (lf 1925351) (lf 1071975468972752984) (lf 1925351) (lf 1925351)) (lf 3506491)) (node (node (lf 15100797085) (lf 774711505488019486) (lf 15100797085) (lf 15100797085)) (node (lf 8560262142083443753096) (lf 112162400485452) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 1071971070053826574) (lf 15906726059) (lf 15906726059)) (lf 3424633)) (node (node (lf 90673421238059478307651596) (lf 8855401012569777553438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311307415701) (lf 9372026976508780085344) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175145137) (lf 8560262124484747264048) (lf 16175145137) (lf 16175145137)) (lf 1144046255204073507)) (node (node (lf 16308936883) (lf 7822203208151649861676) (lf 16308936883) (lf 16308936883)) (node (lf 778323) (lf 1044920335634071572) (lf 778323) (lf 778323)) (lf 1843393) (lf 123157382692880)))) (node (node (node (node (lf 1613989) (lf 109956397858832) (lf 1613989) (lf 1613989)) (node (lf 9076653868811560468630) (lf 1144014372453990444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 1071946881670430756) (lf 6241820701) (lf 6241820701)) (lf 3358987)) (node (node (lf 14295670933) (lf 105565197139996) (lf 14295670933) (lf 14295670933)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 936838891573641224) (lf 15906676933) (lf 15906676933)) (lf 3359055)) (node (node (lf 12148088997) (lf 810743601041883166) (lf 12148088997) (lf 12148088997)) (node (lf 130306155323589) (lf 1008916280579457096) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 9076536757075279380502) (lf 15906480301) (lf 15906480301)) (lf 711654507528044572)) (node (node (lf 61026184060967) (lf 963865989043896366) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804250415315) (lf 972862740790706184) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523800691) (lf 1098992671576195142) (lf 8523800691) (lf 8523800691)) (lf 918821190502694928))) (node (node (node (lf 13490266249) (lf 1008923970718318608) (lf 13490266249) (lf 13490266249)) (node (lf 1466539) (lf 1008900880974069804) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 1044931880975925296) (lf 8523604055) (lf 8523604055)) (lf 3408159)) (node (node (lf 729111) (lf 105563585888284) (lf 729111) (lf 729111)) (node (lf 57729259970569) (lf 117660630548566) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 936826797213990924) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 128104447402149) (lf 1144013272002838558) (lf 128104447402149) (lf 128104447402149)) (node (lf 12322848423038629232654) (lf 1008923977160851542) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507192090799) (lf 9076689887159191650340) (lf 132507192090799) (lf 132507192090799)) (lf 98967589773356)) (node (node (lf 8781505959783715651750) (lf 139650191917182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973401685) (lf 114359612309516) (lf 5973401685) (lf 5973401685)) (lf 974953) (lf 783720896249823248))) (node (node (node (lf 112711552966797) (lf 783718704608559132) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341871) (lf 1008905284255219758) (lf 8523341871) (lf 8523341871)) (node (lf 193520556802136) (lf 1044943975603830854) (lf 193520556802136) (lf 193520556802136)) (lf 3375405)) (node (node (lf 10537312397) (lf 963856087936253980) (lf 10537312397) (lf 10537312397)) (node (lf 128107668906181) (lf 1080987067951743072) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 1071971069919608844) (lf 128108474212521) (lf 128108474212521)) (lf 3244399)) (node (node (lf 11745468587) (lf 7822338308443889827870) (lf 11745468587) (lf 11745468587)) (node (lf 133055269994707) (lf 1080981565829988430) (lf 133055269994707) (lf 133055269994707)) (node (lf 1657386792662138928) (lf 1098992669428711462) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 117660629778499)) (node (node (lf 132503030849709) (lf 1144030864859971668) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709622509769) (lf 1044920335231418382) (lf 123709622509769) (lf 123709622509769)) (lf 14093884496544902529086) (lf 954858784151683088))) (node (node (node (lf 26939175854093) (lf 774704903049543708) (lf 26939175854093) (lf 26939175854093)) (node (lf 680003) (lf 8265042160611307880494) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1071986464089030764) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 15033680028) (lf 900812295054622750) (lf 15033680028) (lf 15033680028)) (node (lf 5167996939) (lf 1144026467752984652) (lf 5167996939) (lf 5167996939)) (node (lf 1071986469458493610) (lf 6493929535256949604372) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3416479)) (node (node (lf 130304007577771) (lf 9372026940224896368670) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406036) (lf 90170356359204) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 9076770958549554233392) (lf 7986913395) (lf 7986913395)) (lf 98966515712016)) (node (node (lf 134702322573477) (lf 9371729710346070769708) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827037) (lf 738675561106538518) (lf 1827037) (lf 1827037)) (lf 3187075) (lf 109963377180688)))) (node (node (node (node (lf 2617319431) (lf 112155421147152) (lf 2617319431) (lf 2617319431)) (node (lf 516147) (lf 954868685662224428) (lf 516147) (lf 516147)) (node (lf 1843421) (lf 882796796832153638) (lf 1843421) (lf 1843421)) (lf 3244301)) (node (node (lf 5838659603) (lf 1008905283047260188) (lf 5838659603) (lf 5838659603)) (node (lf 15436677319) (lf 9371954891426951331886) (lf 15436677319) (lf 15436677319)) (node (lf 7449944167) (lf 7969786148149640167432) (lf 7449944167) (lf 7449944167)) (lf 3391829)) (node (node (lf 1368103) (lf 783713201815928862) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 954875284074168396) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929839) (lf 7969786155846221561878) (lf 62129856929839) (lf 62129856929839)) (lf 1080949679992627228)) (node (node (lf 91277957943850287122169894) (lf 12215287976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415303) (lf 1071941932593037320) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 1062968273274765400) (lf 135805995245751) (lf 135805995245751)) (lf 1080950779503951888))) (node (node (node (lf 1155085) (lf 1144037459110920208) (lf 1155085) (lf 1155085)) (node (lf 4094009373) (lf 9371900847131911159852) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 891820488761327684) (lf 8523603999) (lf 8523603999)) (lf 3522847)) (node (node (lf 729097) (lf 1144019868938387484) (lf 729097) (lf 729097)) (node (lf 119310502125765) (lf 1008916279774150728) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 936838891842076684) (lf 16040911015) (lf 16040911015)) (lf 3473761)) (node (node (lf 128104984289445) (lf 963870386419318814) (lf 128104984289445) (lf 128104984289445)) (node (lf 123709085556937) (lf 7822338331533634011208) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374758) (lf 1071971071530221604) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1008901980485607470)) (node (node (lf 8781505959233624260750) (lf 116561118822484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401673) (lf 1071941932861472780) (lf 5973401673) (lf 5973401673)) (lf 860249) (lf 900814488306286608))) (node (node (node (lf 25840603766799) (lf 918826693429919772) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953575583) (lf 100067235708974) (lf 12953575583) (lf 12953575583)) (node (lf 15101272273) (lf 1107994370387132486) (lf 15101272273) (lf 15101272273)) (lf 3408175)) (node (node (lf 10551960965571011592206) (lf 7896161312436369653788) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 119311039013001) (lf 112163072426060) (lf 119311039013001) (lf 119311039013001)) (node (lf 8855486620552901755048) (lf 8781388847497343172622) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375473)) (node (node (lf 1417261) (lf 9371864810638310735902) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 1144046255204073550) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 936857585955946544) (lf 132507192107217) (lf 132507192107217)) (lf 1144026463994478659)) (node (node (lf 132503030833321) (lf 1080987067146436704) (lf 132503030833321) (lf 132503030833321)) (node (lf 123159866687700) (lf 1107970730014720014) (lf 123159866687700) (lf 123159866687700)) (lf 1148553160883421374) (lf 1144009971319816208))) (node (node (node (lf 1224988445433233416) (lf 810743600907665436) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11953868503918762827842) (lf 7896125293534955274286) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 7047258149) (lf 936825697433911304) (lf 7047258149) (lf 7047258149)) (lf 3342661)) (node (node (lf 303139) (lf 1008898686111711262) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 131953610063950) (lf 1679437) (lf 1679437)) (node (lf 62129722662957) (lf 936845489448812564) (lf 62129722662957) (lf 62129722662957)) (lf 3441023)) (node (node (lf 103915728511117) (lf 105564660367404) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 698136016694919176) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 7969885260326791331908) (lf 16577880243) (lf 16577880243)) (lf 918820090991050768)) (node (node (lf 1098981675319574676) (lf 98967589863468) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827027) (lf 891797948437413910) (lf 1827027) (lf 1827027)) (lf 3293443) (lf 123157516910608))))))
set_option maxRecDepth 524288 in
private def p24591 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a669e83b11a8600840d485339a56390c68984ad1d8632fc03a8cdb01ca14cc750c273052e0dfc0544e4384e614cc74b46139d421a1a299ceb30d0d06a61d88d43095a0084148802f09723b1c721813b0352064c75c86131a7e1a1c27386b70db614d429985d30a921374271826f092217cc23082e69d8f3b1c6964ec989223b22763c07b1d8632fa1d8c3b10166344c1d18ec3015232fc072807519b53b0e05c800d19f93b061af8d409cd712d41658e468c2706a475c8d3f09520a52233cd3b08ce184a2b5c0211d55120609d856b09b9119e76084651a66008424083b108ce11dc7358467090e3b1a735cd310ace39a2233cd3d090634c423384b71d85119e2338d32890312e47358d2a88cf34f42418d310902350423384650762008416b836d006a18543388689052e0dfc1f04ecd892213822b7c56f09c5184e69d8ec10c253b2e27585189d930b0426d4eb589d6150a309ceb50c2634ca751c56709b9184e01080350c261adc3298ea31d5e34aa751c0bf1a723a8c6a185b31d8f17246a04ea39d4602cc68983a301553a8e1058ea29d6b34ec7608eb49d8b056c11e4ec385820a7a738ce710ced3b0675e83b09d7f040425781249d7b12dc75dc2cb053d3ad669e8d3b1a663ad41d84eb98352069c69f833319b53ade25c813b0ade137230cc61900793ad601080350c2a19c434482731d6a350c256829706fe008401a860f0dea19dc13980b919fa3aa41ac836f050634c275ac021006a185433886dd1d6a34ac75184b904160e8c09881330b5604ec0c985d31a5a177469f84e70a9a12a42984eb58962040401081250df31be43264eb38d6e194c7574eb1832a048a757c10109620492756c6871d42048a755c273095a0e0414b41a98352390a754c46107bd05d60bf817504793a9e23083e29d4b38243414ea38166344a750c6b70ca53a7e2398540873b0e741cc840a9d3b065c0914e9b84e2121c1ad8282876302fc69c43af875e0ffc1d843ad86a60eb274cc35d05053a5e256838b052d085635b86128427084c11882149d2b123c2704e5d81fe3972749c6ed0c413a461d082a0840b045c04b8201840a08ac1004e8f85a6124426d4e8d867e1074195465b8dca196a745c15303453a26130820c9cff39fc6ce85bd1b553a1e031852919dd3a166d08d9d0a96367a6e8c1a30b863742741c04911a13a0633886d0821703fc0b3810a9cff16fc2dd8da29cfb15e472845af812a07fa2d5c5ab08e216ba73dcd671ad2152c6b24e79898604ca187c25d061d394625d85dd0b5116e672885b89cdb008473646eb89620a5613982948c8f09cc0168296821f122408785870c8e1b6636c86ea9cef07b411e4e75897e11d26a7c01f0042353a739c5470c19190e01a86431ce31bd4307466b8dda19aa737c4d10246151c3654e6b9cd61be637c80349cdb09cc14a8681806a1a0437cc6f30c191a7637c86fb0d391a8637886a09cd7040432681249cd30b5c26d4e6789661372377c0ff1bfe043a301c6030d761142302c6050ddd0a0613882809ccb1bcc3404e6387fa10241914e6181fe042a72fc4b309b515ee2bd840a9cbb11fc0864e5b85e610441844e5988420a1c1914e57818a095403380e28b1316342c484748bf7170c2cd85d4861f055c0ea81ba86170c2c1f5830e8bf3000c2fd85f89cab13c417e4e5388a6176c71fcdc10d7135ee22f83a11c7d35be1d38e168b7335bc2dc8d7a9ca316fc2db8d769c9f12441474e4d892604dc26f4e4b88fe042a724c37107bd391e1cf82a09c8b12e40984e43897204ec0974e4181ca02a271fc2c507c538f60f8823c9c7707b41074e399c7236742dc8dac9c7316fc2db8da49c6f0d4c2054bdb97b6102a71ace330d9919f635b867c9c671bd43214e3181ca01c2717c2c71c5b12dc14f4e2b87420b14150464b81ca01b2300c6010c95386e26281b68c6b386c31a4e298a3606ea713c6070c75373e24c85188d33373c34c4e2589d614fa711c133097e130c2ef4e21898a0a7a70fc4c30261387606680fc8d2f1a5c70dc6fb0d71386621083749c2f13041514e15898a0a8a709c4c50265384620e833f0645383e1a9837a9c1b19e430fc6ed0c3d382e37d86968da71bb43694e098dea19da703c4c50261381635c86a58df61a92701c62b0d75181e30386988cb31bdc32c46a98d861aa2700c6050d4d37fe33e86b70c9137f621383289bf7090c6f04df989f215626fbc0cb00d937d612b8a669bd337a42aa4df3897614fa6f8c157036d139625a84da89c7138c23584e49bdf11c4239853e9bdb11ac236853e9bd7155c6f4c6f90df61b7a6f3c097051a0df2371c6070dc537962e1843b0a4a17526f1c237037d37860ab818c8ceb193437986749bbf094428b85d08c571bdc3154ddd822209240c34ddb876e0d3c1b24dd9869e0e426ebc1ed1bab055c124823c9ba7205c03387948d8f19042a3c6f30c9915162a2846f0a8d19960308dc48c17182c33245f78bee1b1c2344dd19b96176a6e7c6e50e0137360d18dcb8e02198637286608cbb1bec32e4dc9822e052a6e2c5c31b89371e37d86349b8b10f4062852504b2176c0718dc38e0618f6361863c9b831bec37c4dbf84920622304c6090c6136f6061804501aa36ee0408db98c561bdc3114db7885e114a22bc2fb0641115622b83e708a936d627b823b0815) (q (ReplayFast.packedGroup 6 0x5847304e9388ba0d22737c6a10d5939a671986cd09a1399e1ae82829caf0acc6ff450589661412726c009031537fe2458e611bfe0a0a725c67f0c02043268bce3302190cae2318348864b0c941fd832a9a2b177437946f183661bc21b5cd150706345a1b4c36b06d1383622885fd0d751a1601387f703321a126f3c1ed03f534de0ad84749a2334dc6884ddf889603ea6ebc483007605940278e0d050136f66f68e669a8f112c07b4d4384de07a269fc487050501a669f80689a2f0e2c6a34d159a2a0e0468b4cfd86ba33f26a0c4b51d7d34fe74980029a6f0e0c1c28d368b5b04f426f45a78b5a169c1318d3d889203aa69ccc0f081533f664b847d0d9a382414144a5894a048a64bc47d09a10a8625e82a08c27184c69946fb8af239e237bc56109c51bd66f68e5e8de737bc73c46f1897e04ba376c4c50541043e07f810e8dcb08fc6de46c9894a39ba361c4bb19f91b062548c968d6f006c37643e18a9a0f8235ac01f1d611ace1398e968d6303fc72545fb886e17ea357c4911cd119ce2108de681a7030c06940e3818a038a084c0ff0211043607f810c81ab030c06a40cf8186033a068c0c301a109f6138827c84ff09c413f428584e20a12070c0c501c1037e06280de852f09cc14b41238202048a090c1010241175e2e185d68bb3170c2ec45d58b86175214cc2730531176e2e185da8c7f19cc31f46338ce618ca313c6730c4d1a5636186c08ce31b0c34a46158ce218522ffc6b70bfd1a1e35b86868d271b94349468d8dca1a32312c6e50c491a2e378868a8bfb1bdc2fe46198dee1862348c6f70d21185e37d8616807b1bec01e461d8dea187217cc6f305f117d637985f488d31b2423443f58d6a0fd2356c6b107e91a3e35983f48c2f1ab41fa45fd8d5e0fd217cc68f05f100f630b803c800717f400145f58bea000a2ffc5ff00051fde01387f69a6700b4757456b855e15aa085c48502151bae01686ea9a5710f472b4cdb8972393206dc0c901b503ae06580ea86e3109c6ef4191846e08cc1074125832234cc092802719b6192c75d41a786a60ea20c8c3711d7634ac69c82cd1d3904e609c81a7025d062e0c5822d032134c61598d309a7712f414f41a9859a391a092c371035234cc69e8ebb1a6604940d485bf1a7634e269ec2a91d8534ae2df81a8824b0494695466f83ce37540f4463184c2375a114c63104521b0c33746558ce21952092ce9f0352128c13985bb0b6e35046a185790b9234f409286550ce21a24368829709a20dfc2a58e791a7d34ee2db8d4309860e8c69d4e9f86e206a423e8ec29cf312ec73c4e6f8202065c2a78e6e9c3f082c70f4e9d87423a9a723c4c11c8d3a6635d869f8dee1a7a698c27108fa3a621b8c3711a6234e22bdc57b1a270d5c2054cfd9d3e169a141c2710505049608084a5024932fe126823c992f04043fb819b1d590dc60d48ec91a2632fc64b80b906e233f2740c4bb1d6939e62ee85a6997f0e8c65f4e5380ea00d269dc20b1a75390e1058e789a7706a42dd85ad0af23502698c0bf192d34b60808e9c997f16dc6a146a7871a0fd435386f10d611bb62528eb086e306a42dd8d4106e23aa236bc47d093e153c26846038c061a7a33bc4eb0ccf177429f46518c2a3a04268464d9d0218521b4c3690815188625b836f854a0a7a0d4c36f03520a947168d3a8adf10c472945058ac2136a270c6ed0dad0f860b28483060a14121b7cd3306de06a469c82a71a620abc0058c9686df34cc0d482a51a760f841b78c9708cf050c2b7436f86de34ca1f0c3e11a5612c4016810104e634ec696836f192e1884248848d1a6234f42338cdb032a048c32786f50cee138472184911a6211dc759828489c30c14270462187c20dbc64b8d2b1a5a12c4016810103520a9469d846719b60654091864d0ca21bcc37686670c423ae465f84db096634fc199806900761382233c64b08cd3ae603b84e0997f152469d8567039e34f40b284e1800a32fa233c36f192e001c75c8d1286df06a415282ab1a623b341b780b919f90f8623383e11a71119e0d48d3b055e0a9c64b84671a610f8669d8ebb07c2350c270848f0b66350275dcd1301663aec64b44e19a7612e40d482a509c204f464b82ab1a6202e400a8cfc9d9b11841f2466d8df619b411443e19a7612e40d482a50746082c098813d192e0aac69880b907c20dbc67e4ec98166325a763c4b71d913b0e0058d309d8309241014eb182023ac275fc5790b4d3ace248848f1d8234c2750c48d09d6156c28c47f789520ccc14a42cf88e6150a0d4cd3b0352325c16787f70352325c69d8d331d663aec689813d028634ac69684b1005a04040028cbf00ee336c072806b1d42064c7564ebb800e3ae60578cfc8fef06a464b8d3b0fee0b3e25b82cf053d0df61b883e486f30de41fc837c8a6700b429947f78352325c69d8d330fee3ace01c82e31a7202f4721c00719f91fde09e8d2b0fee0b8c69c84b1005a09cc1e08eaf0c260a5a3fbc0071c861fda342c0691d261a12748c46d0a85390e3f2880503da09040fd4467897204f416d8ecc835334ec0d484668a673aac3098ebe8a0b139c28244818202049222dc4b709010ec622d836b07c906a60d48d33096e0ec405f8d3909030b2c74843b19a2606a469984b7016a3aec69c41a98762350c01085330352123425c84811d8d) (ReplayFast.packedGroup 6 0x302611783fd1812007c2e8807b091e3a9409284b30ac63a3c26d8c0d054a120c1408e7100693a962598305181a3b6c092473780f60594117823b031a1e8a0e6c06b0e6e07342498ea4839b1bc45e4803b03991cde03581370e6e3e1e0658f65836601ca39bc06b00f605945e481250076158c39b860f0c3a013c1828c0d05a63d9239bc01b0e6e00d27b2c2ff0687118c1a141cd80f605947b2860f0c3a013c18281cc9baf0c146eb4f838aea17da7c0c06d03753dfe1af8a009eef38cc3344f759eea005c0058b849eeb2e340048c0c9ec30c143e0406b847608d40358e959bee06ea36dc6870db514b616e8e9483a302e45f441cd981a005405c8be280d73d840e6806b0a5a2e14117823b031a3ddc2a68f63019607440a78f650c2219ac7c28f7e9e6b10cc79a4f6580f6102420183fd080e1cdc01a8021003a02fc69c8bf708b6304239bc0b9017e02cc5f18c1117ee005422d8c0d0556303a326c64d006907460658f8112f101ae29681cd045e08ec0c68f611eee15347b180cb021619143358f8503a201ac5bf41d18a5a08bc11d818d1ec23ddc7b1854d02161914335807b03a114b60e6822f047606347b08f771ec60ff42018409080e36d45d58b7d090a398432085471eea14b45d7801f1a5914b6273854d175612147308e330d9a190407f822f04723e0c5dd84b9026614b45d982710e6e17dc2ba8475091e13540fe8a068e6f129c2548bc3176a39ac7b2452d975603fc1178239002a12440fd84750aea1cdc4f285f7094e14b45e1859d14113e0e24f84d1056e0ac415c8bb3176a2ee400a8ecf174e02b45d44f75845e08ec0c680cb1eea25e20e6c22f047606347b08f771ec63e0c5d584850a9a3984322866b1ee22e940cc81cc9f070ff4204800b065208bc11d818d1ec23ddc2a68f6301963e0c08586450da619ac1f08f8500d62f3a7c2c19900ee073a7c1c00b0196303418289eb1f0306647bfc06b17913dde7b18c17090a2efc08586490cfa3ddc0058015173e3df605c8bf29eef2efc20480c907fa0ca4626830510ea0a041428f77173e001c0478bf29eef0aac15b8c5b18ce38bc6394f61845e08ec0c6840907fa005c1948f61189a2efc18281651306045c4fe4f6187fa102400b8329001208bc11d818d1eee3d8406581651efa0c144f58f7f00e63dca7bfc9eb080608d409784c30bbe28d42978a2a9efb05945c6807b0f453dde0098009002e045c7b08f77171a3dee05c8be69ef30e7c1084f7782ca0c144fe4f75833201cc5d24f639eea3d8c5de4f7582c2059460a4f739ee606640ca8c2a9ee7102420183fd080e2f2c0cb8bda9ee3032c0394f6f80e62f327b6cbb7060a31027b5c5431ed337dc0da4f679cd21ac27b2c0bf17713d8e0b18baa9ec300240098b7d01722e9a7afc0a301bd3d7602580d49eb7104402580d51dce3d427acc4f108153d5e21885c30186104c2fe4f5586a60f541ba4f53825605227a8c4111e353d3e2c5858f08e93d260a980631e913d362168431167511c6238846b0b253d2e17782e7096e0a8a7a4c1c304ae14bc6e84f4788263cca7a2c4131e663d0e70184509e8310bc79fc4131e66380c2294f3d80c2038c79dc63508a93ce622a80810d8b189c3624f3780a6036a79ac0e302e318d4228416d82e2086c0b644ed83b613b2799c23f008a0352798cd8319520aac6c84ecb8abe3b2a276c127037108ce27682fc837b395420541b9837a08cc0dc4f2f824e084a796c595041d3cae0938f29832206da793c4150bf93c962cd8f189e471bfc2ec4f2184b210fc2ed460b8346182c19c457f8afe07ca714c05b1c513c7e0d186638c7a198a1f8c30d07e211321e1c40f0786113278ec153038a05ba78dc2f306193c661a783b7072137a621d8de89e2f0fbc1b244698bfe11a2780c4371e013c0e21d8f029de737a42aa83f11de61b8278ac34f076e166c1b2869d0bb13c4e21e82591e053c4625c84da9e1f149c2ed4f0d83da07fa785c401064d3c262ca809b04253c1e17983069e0b37042ed46a38c661a8a781c5250bb53c062cd85d89dff044477d8efd8b92062277dc11103f93be61a983aa9def0bcc19c4ef58a4e37a66f485da9de71a441864ef19c4e0ce2777c2590bb23bb66e180e29dd714bc2ed4ee98bb61a6419c469b84ba06ea305c60b0d353b9e349862e8d531aa438144c189820a7a772c2fd0815346604d85950421326609381b49923124c08e4c8f8102189431d40299a3200a4016802b191d00a668c8c990052324268cc01d003e008468c4ee389163a5a770c4b1024532fe2c981ed197d3b7e74b807b0c853b7603d86431dad345e00f8d169d4b12cc2b084dc9a7f0d7c69f42cf88e20b3a733c2b51ccd1bae75286ea9db7158c7474ed98afa07ca22ec45d07bd3b5e23f8e969a2f345c01a4ed58cd6073a769c4a3056211fc1cd44f389e60572236c47308da164a768c47f093e153c7348e969ca7006c7294ecf87420afc376439b8ca200d21cac39b072a102a68bcd170c1d3b3623e8ec29d9319fc300848b0219042601a860f1c6605840844ec385060a0420a834f061a1a4c3474d2d895634b275dc48f09b53ae624582809d4f12ac03a8ea69d6712240864eaf8ae20b4c26f44f785f613da756c1ed04213aa61ae8dfe9d4f066c01a8e739ce6048a74fc2dd09c53a76262812e9d2f))) (q (ReplayFast.packedGroup 6 0x188416b80a70217159c26d40a797ca2e2411d82350196127425984b9096e30ec60e81b71862007c0568bfb00820dfc69986530d0e0a641998f6e8083032c0544001845e08ec0c6800118722ec415e8c2f0c42005c00a8be50016116c6198c371816042c324821502ce03fc5c480c905a2029c2968c3104e60084158803510e6022c02085fe8a5b38ac35740a7986e302c08586410a8e2e2424e80a7056230c42628c1d003e1202053cc0b02ce2e240658981015a3d4c0538bfa88b7005c6058c391762042c3208547002a2f940058b891866116c2968c31097234cc60e452d8922302c61c810b0c82121407f8be508b630c429682731872102420183fd080e36d461d847509ce12a47c1445b88b61abe0568bfa8c43002c5c480150cf22f9215ec001176230e415e81670c42302a33cc0bb18690af600082bd0c4300240098b8905f302e45f242bd87fa102413c832900022ec461c8305090608bc11d818d057a2e2460583050906042c4c18649029e19f414082a5055638b461842bd9816001c5f280c91cc2192433e82f9050901ae3778280800308bc11d818d00022ef40268c4b00d62e7400480071ec630545f882bd0c42319417082df18e231b41ae8e568c4313a462c807718ca1efc153861b8ca231b215ec00100d62e7415e8d3b0592319215ec00100d62e740048c151ec601346258bbd18ee3b8c322866b057a31c42a78f8509d337dc5ec42bd800201ac5ce8009182a01346258f63000e2fc43108dff06ba0a2e636865118c901ae000804d18962ef40358c15002600aa0e6c2c51a7501ae03d8ee30c9208540e68c7100d6316401082ab006907367718649042a01ec15b8e53006a3b445ec801f18ee3dc40d98c2880d738bc632404d801600545ce802b81722fc2013c0bb18d90006117823b031a10241fe840700d600040e680270056002c003832906ea0a2c15e8f75188a310417082c91892013461f42bd82ca0c1451687c109d201dc6fb8bc48517101c1fe800b000e0dd42048329039a059415e8305145a13a45f6828b1a762fa2274c0c905f3023c43a42bd880e0ff4005800706ea05947ba8c45057a3db451383c714590af669d8c3f009a31242b18344809b12142a884a3055a0132015c027045e08ec0c6806b000207345cb8b93005634ec5c882bd060a3dd45c68485002a042c71986cd05f22e6c2a884a3055a134217cc2ff07fa101c7278e7106ed0af6000806b045e08ec0c681cd004e00ac69d8b91172e05941458f750216191430f804f1bee2dfa027c03b00ee013a145c40907fa09e41538329144d00ae0358001045e08ec0c681cd172610241fe828b04f20c14194802a85170a947ba8b8d090a0b4c15e8b9b17221544251804d9cd2042a015c2a500d60004117823b031a07340b28df716fe01dc6eb80c910ea2e3400a8b810516023c5164027845e08ec0c6806b00021abc5c98001045e08ec0c6806b0d5e2dc41d981cd02ca102406080c907fa032c015827904e2120c18283290e7221d4486845f1bee28c45bf84330826113c01d80771bae1ae402782a50c36187c69d867917220a1401385f506a2185c274832f05f100ae117823b031a01ac00086af039a05947ba8b8d01fe005408582d11a762e4413980271bee2dfc01d80770099009e013802b16fe192c5c1404d809a2e02357c1cd0d5e1c14328c0c901961942382c00b18811abe1fe840900160ca40b283050735194622f80f68737001c004822f04721aba0e6c409045e0ff411c8b7d00160024003832917663d8c5d58ba7039a2eec1cd86511eda1abe0fd89fc8ca312cc1708c0887372e9c5d9822f07fa08e42038bc104060dec7bf41cd8906154435886491c6619f43668d31176e2ee416f8d3b176a0aa425184d0800301ac00081cd176a12f43288f6317560e6c14f82a5057a0b145d98bb9079237fa328c013174e2edc25e829f058a02ec5dc439b80022eda0e6c00100d637dc5d2807907362eec25981cd05560abc5d98bb7177214b62b186ae839b01e41cd8bbb004200d4307860d1c1238cc2a381cd0a5a04dc5d784b11d6107365d58485039914b600b801317662e9c24182811cce34fc7b68bb90a5a2f020e6cf631cc22eaa000c06b045e08ec0c6807b00020734382865107361cde6fb8bd6873700842a884790562128c1cd4651804209cc03d81650076194439b8c49002e00546098bef01fe042c026c6410c8a17d430f808b00991cde03d82ab1bad19462a884790562128c3288e528e0b1c1403d81650e6e00540e8473788120ff41948f61187d1c1603d840907fa12f414f82a5057a0b1419487051bee05947b08bce8e0b01ec6eb8c490b7e31120e6c00100f60594117823b031a10241fe83270e6e3db463180170aa2049407f8ed70c82191433581cf03263dc45e9801b01921f043b987051eda010c00a85f501162faa000c1cd000201aa160cbd11eca3082000c00107fa08bc2e84001890a3a5c322861f096601ec0b282c1009e000476f82a518121cde03d8165045e08ec0c6840907fa0c9c3e042c1890a1cdc00a8ea5054a0b4c1608edf00423142752c2ff1c9e0db47388beb01763182738c4b31813158c75d4737860a12142598f6d0ac63aec15282c71dbe008461f41cd80d60594117823b031a10241fe81cd0e6e302400b8013022e0ca44fe83051ef5) (q (ReplayFast.packedGroup 6 0x319c0928c510a9e058476b86450cd6073c0cb8c231d9e300400a80ad17d50d0e15082a5014e000411d822f0686061c1cf82b9056e0ac41b68bb917662ed400a8ba686db11741b68c4d002a3df21b6c3db0a9e11ec1b68c110ada2f5223dc54f181a15b45e7436d8a9e0f6c1178239092e0c5c00a828f06da080c23d8be3178a15b60b08ed71eee3e1223dc23b046a0f6c0dd84c9019211ec0b08bc9033215b40258a4e8adb21d442b447b8a9e11ec7198ed7179206644f2447b80f619a40568f85039e2f1c7678f7288bb01ec204840307fa101c69c8c3f18b631540b08ed7092e0c5c00a828f0a9e19145f4836d0cd631740e780ad0b62064c0cb8bff18be390c610439f845e08ec1a1818705420a94053800104722df45cf8b850a9e058476b86450cd63e145bf83db17220ab41548b97171a125c18b8015051e0db4101856d140d0d0e15082a5014e000411d8235002e0e7c5cf8b8d0a9e0aa45c883db16fe06ec0cc856d06850e7e00b82a5014e000415b82b1189a30fc2a783db0ada0e7a1edc23b046a032c0398e1b053d0e7e626823b046a06ec5e781990687266c08b8a588543029c2df8739073e0f6c00b847b00f60d0c15085ff0946008401a860f0c1a08547048e650d9e16b4377837f1bee1acc626847d05060d6422e46b38dae1fdc5e742a186861ce405385bf073e0f6c23d807b002e0a8444286ef0da218546fb86b2910b029c11d80c9080608d406582c51c8e0a7c2ef84c5036e01cc7b9845f14ea29ec53b8a79123622142e1852504b2104c2b746ef98de1b5c62246b39ca600d45ea801d08b62f1a2ffc01303a10d0e2df839f07b60d0c39c80a708f601ec00082a10bfe073435984bf1842007c6fb803517a218342a386b68d6719dc62f85b10b923172326ce53006a2f4400f81b3184117fe2df82a107b60d0c00b84c918aa1bbc69d44a1988a073461f43438e72029c2df839f07b611ec03d80170542128c01080350c1a39942d6837f0686032c68a8c4f0d6602a45fe43438e72029c2df839f07b611ec03d84a3004200d43068e650b5a0dfc3078e090522005c15084c908fa0a0c140835905fe1174175834288f7005c053800109f22ee45d985ff177e0734250847b176a128c01086810b5917fe053854f09422ec223dc1cd094217fc5da43db873e029c39c85bf000213e411d822f030e11ec2a783db17722efc0e68bb50946008425080350c1a39942d685ff1766188624b86208bff00842518b73018239b401a84350c1e37dc7048ba5065e3b321edc0a708f6153c1cf82a10e7216fc000807b07b62f0c25180211dba00d460b860d1cca16b41bf85c91a2a30642d885fe87b7029c1ed8b7088f70e7c15080a70e7216fc26480010c9a01ec23d8bc3145a2dc65d58c10945b0b144e588759c42052223dc4a3004228b401a8c11042a1b3c2688c9708ee11ec6068c1905a20c5c376c36d051d19360538bb907b62dc4250cdf710e50f6e0e686ec873f2edc0538739144e16fc264839f002e12841748c6118a23104251802108fa118401a860f0c1a382473282830b5a0d641bf83da89430e7c39c85bf170631821cfc0a70e72289c2df839f1786049476b8ed11756192410a84a118cd0e7e0108edd02490a8605387390b7e00042a48875144e0a841cf864d178628b40924bdf9bee2f225e1c4c90812100c1fe84071a723b74768801f0036316c6108bd1029e1bc25e0cc3f145a3032326ca27002e310462884a3004219321cfc5bf10ea0e7c6304bab9dba3b4400f801b18de30947c38bd4873f000405385bf0e7221d41508a270a920e7c5d5845b01662fda5d5c87517061ce25d4cbe708b602b45fe4b83970602b422d8c009707004c5f544a19ca600d400f801d08b62fe47c38bc6873f058476b8edd0c8a006c00e866b039e064c22d8f71178d0a86513854917722e0c5d88bab08fe2ea410a86cf178213445d9849f09420afc5df85ff073e0a825e0c6d70aba2efa5d4c035003a2ea25d8cb8300262e9e5d380ad1753116c5d44b83976a2dc42518021002e2ecc326c64d192d289e03d8bb690eb152439c85bf014e00042af88750ca2289a5b8cbab176a28b60108ed2944f2ee46378c5500f6127c7688021182200d400b8215188a1b3c64b48758002157c2a480a70e7216fc43a8bb918de127c7688c11002e31140098c9717da1b3c10a8e53015a2f543258c0290eb00042af86ed9bee0b14053823b046a08e40dd88730fa23dcc26281330dda38ac7bc487380f201ec5d247398b7e2e5c3288b928d0b00ec03b83330d091c162ae84bb0ced1bbe000849909d608e420382eb097a11d433b86af8b92160a310c3171d9517fe5e18c1b1dba3b4400f801b18fa30b47c38bde8b5b008414b428589d639d2053c0a7186e16fc142452d88c603da22dc0cb074202a215ec47d08fe30bc00b8c0a850b30cc3288c348217123408540a7814e30bc000848d047608bc15e8c3508b6156c275852d17120024003818718162f9428c848b06ba0bfc72582848a5b0af4296445b857a116c5c4852d817e30d222dc2bd186a029c6178001091a2ec411d822f07fa101c0048007030e2f941ba835d186615a4170845b097216b222dcc3b0476032411a8c1d036e3dc45e6819b13de222c02287d6857b19446194299891a15a416e84da814f0004246800b002a) (ReplayFast.packedGroup 6 0x1dc43d5804b0f4501ce11d82350239010e5db80a7008601dc6fb8bd2808737dc6118bb70082029c11d822f046a06d45e981950012061c09281610f6d0106053823b046a032c02082a117263144513836f18ce010c0db8c2300e6065c5e983330fa9010e0208b93054231440538a27176e04dc09280430042042400a82ab188104de02081cf18c612e4000848d026e3a8a1b7c001039e0104631823b045e0dbc23d818686df156c2468ea106de398a23dcb930026010a232c55b1cbd0dbe259828909b50d0e6fb8bda84ff38242fc808d04fd0a860e780410542318a18bc0b917dd0a861508e2d0596010405f8c60854338b41658001172e16f4080c5c91741013e05f8bec808702e45f54041839e029c020804f177631cc5cd804302020a84613801f1a5a193c7198015002631247718c128543131400a80131892304c7718649042a1cdc1b78e528203010c0e7804f1736029c5dd804118e608ec117823505420f6c0dd8bd70332040400b81871826058443a89788203029c0e7804f1736010c02082a107b62eec5eb8c7317de31240808e21184d0406138803b003604047538d2d056a193c63585f91af6021c60242a197de0b1405d8c6a8087073c0278041047608d462b8e95039e013c5cd804118e62eec05380cb0086312415583428087029c5dd8001047608bc0658497002e0c5c0c3801500860a8463582af06871a140398bd685430b44376404397de304c0b080ff004209cc11780c9047231d410184891d2e27f4436808b0c82010c2fa404f8082029c000823b045e08d42468569009e061c1508b7d173e0d0c26f8b9109ba04dc0db84650d0a3dc45bf4343973e005c11d8235097212dc25a8b87036e044c00981971d3e2e045d18b91171a100c1fe8407172e0ea41ba835d07022a3a150c22f0476013c0c380010ad2010405382351bee06ec23d834305ba0a8466d8f7313210d0e23d80a71bee21cc11d8041046a06ec117804f030e005c00085690812100c1fe84070c3a127425c84b7096a3dcc2b682a10bbe0d0c4ce899b132a14945ed461d814e37dc11d8041046a06ec117804f030e0a840978f730232262a2b6cbaf185630843428bca89bf0b1c08984de88f700042b482a509c60a86117823b009e044c0c3411d836e3dc2027c001014e032c150804f023a01b4439411d808208ec11a8e9500820004150804f023a11ec2b4848d014e3dc47888f730fa238b4749845c88f7000415084091c220d7a1cfc7cf0f7a0714408435f8192032c07b411d800215a41af848d0a3211bc150804f0082029c11d823508f6047400981b709b60a9416e82c71ee221cc1cf860f0c1a3824732861d0ada02fc622461d98ba31ec3fb8bdc8adb34fc74d8bec88f700041fe822f06be0a840648239080e00640fe856d05ba11ea2b6c0010ad214ce246851908de136a23dc37301310e7e01a8021017e31521afc5c900010d0e00d86b50ca60854717845d00690a862b4848d062e14642378e8e809f029c020800116fa2e345cf8569091a08ec11a804f023a06dc2468569023a2e1c0cb85c9171a0ff42038ba10542004c08b8b8106f60d7c52942a1845e08e46488299802607fa08ec4b9073d013e5cf804f0b922e8414c85bd172d013e5c2849d097212dc5c38b91032e00b477186c702450106053800109d6157c02086210542123476582ff08f604741a18b7d170a2e340b08ee30c8a187c0278f8716fd0d0e000855f091a12cc1a18465854a136a22ec45d055e0aac622445d987e0ad462a4343819600042468ecb09d6157c23d806d023a0bfc31080a70686008422e8c0d176601ec0b08035179e183c30e804e88bb0d0c010800109d6157c2468ecb08f6047417f80a70196117416e806d10e600d4307860d1c123994140827f08ca122c2d683b718211176000855f091a397a08ec4b3026e04721a1c001091a3b2c17f84eb0abe38bc2598621014e30fc5da83430cfe0a042458c0f0ada04721a1c07b0c2a19347298f7117a10a8600080410c42073c0538bbb1736312403d82a118263b8c2458649042a0d0c76f8e53003e2f5c7c38c2686870a941558d3b18ad0a865cd855f09320a8422e849d097a12fc6a78c27006a18346fb834288bb13ac2af845d0a66006c7c38bd68a67126476582ff0c42312401a860f1c120a0424385c918e90d0e2a386b517ad047611c8407023a3d3c23a86670b05010600081cf014e08ec1178187068614cc5dd815f0abe1264150804100f631ac00b8c4907fa101c009811306ea2fbc1ae87ac8ad70084340856a808301ec0e68c57004219a424e801317de02b401a8c050c1a0104732837f0b5919a60e68c57004201ec01a85ff0c22064c33581ca8bff157c75a456d826e1172299c4b30002157c117823b030e126426e81370abe13ac23dc4b308bb08ec11a8f6a8687073c000855f045e08ec0c3849905422e6c71784b30932157c1a18b87073f04dc26e434397220d0c5cb85330e0a2e8a1a1c4b305310a8600b82a51a760a8472f8b9a85430a9415082ab1cbe315a150c2a51cbe31220e7c001047608bc15081cf06860db400b81870c410db61528d3b06da0ae415b82b109410db65c882a917190d0e5c982a1039e0a941588d3b18a1073e1508343039e005c5c982b71881073e1a182a1014e2e4c15c82b70562289c6208c61176e)))) (q (q (ReplayFast.packedGroup 6 0x32418d81cd00b2057c14580790cf10a2e5e48ea917a90a065f280791789007602080c1001a1314000801d01722f945f586d717e6157c0e68bed0b6a19dc5fa41378812100c1fe8407068500763678215006a007405c8be108b6013a07ccc0d08fe313424f84d10d9a38cc72e40c1808203e41408001001a030415e82ff0582382409b828a8183003c0068011007e102420183fd080e057c1608e091c661ac469c8c0d018201e45ef42c18582032c3078683006a01e419884a3052e0dfc6fb80a9178a02b45e343319bee2f42160c0cb0042007c00d82c0857b032402c40c188fa09c40608021094600d4736860d1cca0a5c23d85c50b8e2ddc07f85f6850330c401084a316f200fc06080c90022003c15e8c2f18160cc402c815f0d6219043248e650cfa0a5414b828105e610d4766433180020c6c61940f9808203e41b78c31187600842518b79007e000406080c90022003c6178c0b18660c6c02c815f0d6219043248e650cfa0a5414b8331065a3b321b7c40908060ff4203807906de0d0c25180010192153c24a828b00b20044007815f181a11fc7b344958946008401f80c101961b5c36686cb1c12399414a829706620cb4766806d16e90dbe00080c918b6314418d801100b2003c61f815f181e1b5c71a86b081f3010407c836f017200345f4436f8042128c73680350c1e183410a8e091cca1b3c14b836f092911ee21a847d08f60a0224acb7b086a00fc0608011001e313460b847d1d7211ee1798ec286df153c36b8011001e2f0207ccdf701f10a2e18d831f1881047608e81e18472101c357413788fa0a0208ec4eb0bba15742a040f9826e30c45e68c371876127c046c3331cd901360cd8bcc8057309c61586d7183d009e27584bd0abe150a000c00118ca009c5ce82e118e20b7c2df8c6c804f0324065802718da03dc22f8c64804f0dbc000802f005601341d982eb18b200846258027182a122c152808d1a2e15ac01a847b185231e4307815f1c3e382409d8495008102362748075177a0034046402b80023194162802a804f0004632800900262e745f880f918b20b1401340f980122e7400082a518ca047463682dd18e2128c07c860d1cca16b41bf801317e200245ce80cb03c103e600080f900122e7401082a50069078605680a9180d03e60048b9d001e03e45de411d80122e74009808c81f301d4274408d81762fc2015c0bf18d90006632802b18e20004625808d0566186a046c0f9177a00046fb8bd907fa1024194823b045e03240468b9d00ea04740c781190fc902360008c4b07fa102407c8329177a319411d822f0192101c3288007001231b41ba8bf1031e0d744618b3f009628a2000c0f9177a005c60a802b18e203240058015173a2fc4000828d1bee2f6404682b90515023600d8075007603fc729870b0efa2064307808d0bf100060058b9d047603e41178017031e2ef40158c71019237dc5ec8075023a0ae463680f90002319422f8573069503e60158c7118ca03240658011189611f4002800f001a2e7460a8bf1056e137c1408d3105fe31b402c81e308be0d2c0f080f889bf00447648c4a84ff1b1c73041e3847608bc064805900cb003c0c4402b98ca032406581e31c5e137c62c8b9d04e60084296802b0022312c1558df717b20ccc63b8563068a0bfc2b68c3900f21c2401a877d0f2a183c006806504fe2fc22b6c011189604fc60a82a19d923ae2015c52d18ca137c5ce8e2f18b200840658bbd000204ec61484b11bee2f6401580751ba60a82296cc6503c638bc62c8df717b20ccc37b8c76893b0aac14a44958022312c24580c900b2003417f8bf11d72399c1558c6d1cd63162015c02b173a125401c402b8556312c00a802a83c7319411d822f019208e47178c5909be2e740f1852d0ae204ec09f8c29182a15b45de818f093a00540fd89ff113201143f4449d98ca10241fe849c8adb31942b88011068a312c17f82ab0dd63ae2296cc6509be2e747178c59008230e40088c4b055637dc40b807917b1078e63284df173a38bc62c81e30a5a01020f1cc650ae2137c5ce8e2f18b237dc1a281e30a5b004462582ab1391078e2b88409047608bc11a83fd0652005c2488eaf031e12cc25c81bf03c5137e20483fd000a00042b8800b093b0ca41a2449582861226002804088f7122c3218e608737062420480c907fa0164008832086df02d460342a19ce6394a0e7c43f01c506a66198c671a5a308a09bcc37056230c2097c2b705723112084c0c9019603d2053c4bf0bfd010e490806312c1010602080c9019614b2020c04100122edc0538043025e06a43788bd300ee01040058c41000213ac20483fd064608ec11780c9080e061c09b8983000e04244c0855d04f614644c2849506f506a6020804300162edc20483fd0646029c11d822f026a061c09b822f019208e400381fb073621b402387b8825f0104021800b014e04bc0e78135176e31046338c63024a3b4415982a918c231440d485b718d1073e097840907fa0104021800b0646029c11d822f0192073c5db8c6718c6153c1508e9d032600240c381251dae21544c18645008e3b52150c12f18c6319c020800b18822edc05380cb18a20aa4342806d17a5073e0048136825f0104021823b046a032c09e84b91f0204ba09bcbb702c2049208ec8150efa012c3df4109806e) (q (ReplayFast.packedGroup 6 0x1b0c6508ce7001a01d4665467d83da19f22a0c4bf0a81046e25c811a8e1310fc12c81ed041e1bac30dc5950136186a37cc8e90a4e223a378c04701a1186612c843f0c323c82377c061010513464a08b0915fa13446e246ed85523292375c1ed04191ba603188d882371374124811a8dbb071c4ef46098c121b9a36bc249000e001408c81fb046e061a08dc11b091e07f2368c4cf0aad1b3e5318b0912822c2c366c2550d651b2e12b8f008cfb092408c867c8d93092408c809103f51b1e00281868d83020c313c5570c4e1ba235bccc5193e01d467246b5800e0802359c527094a370c79046b18256083a357c43706891a1e1338dd48d0b01440c34681814a084223ec42508f919fe0ac81888cfb001c0fd4679889209ac71146778b46177a334c913042a25a2333c34311b1194e2db85568b5f143c2d746518222077c0c546018932080a29ac4cb0a6a043430086dc8c9b12240308c8e8c931a4478d4643822e07ea0b5c4f90b9205ac08381fc8c43284c10a8b028a3f291410a8b6282ab055428f81a28c3f1724100461d88763baa30dc2350c33370c070460f846a346407043f987f2101419445ff820e08022e3cf211c52073a2e2c3f71e1516fe0ac823c893b12740e744a5887e1292296c0570a5916d6124811903f516be0ef810081c7095407145a181223cda22dc05f04aa116a2b8c65b0c5d15be1438f5487b709240bc83da837b036402b81bc8adb08dc0db4495884212522b5c24b0b5d07d6124823703ea061a2b4c46b1d21158e0a8823c8243151c090455f846e08b40fe455b83de160a14cc29903f90b4619482d1064d14c669582551e3d14b621480da88f7168423d44e7849603240f684e689d30bec0ae44e784d216842ce84df9a6e08f2268cafd00c22502262c1ef0479129602f80e289471b4c32244a1847a056423a449d893a2a240308922893b017c031896285470a8c1724495850e0c82244c061087a038a23fc44904d6177a23ec09501b511ee2ce847488cb012478d445d8092020222dc43901c5102612780570319101e131823c8807055c6df43fd8316063c0ab81e687b7035c0fd436f82ae06221b6c5c30add0d762178f3c86b708fc7ad434584ae3c3a097c42d025d0086010849c868710ec7a4433188723d7a18ec43f1ddd031e1248efa807b031c01e4317818e186217cc23f050508d621f8234858f00b477042c183f23b6215ecf131c7e36da145c41108a50a0e20c8f5c8503024c06d423584b21762115c1271d11085620b8f32814f106405341e19ac602d468e41d1885a104c22841a98872028c070413788a238fc2ec412f876a376208ec2611931040611b822b01f304440c440c19166011c58740a7808e0352046c26b1a7900ae189831d0815009e2738530804b122c141401d89d612f429f4001803a12245c98df7011a00742448b970082000411d80c9046a0c6c01281bb004e2e6c008800d001e2e341b68b81170a01641ae815f1bfd009e0008df7047608d401281bb003a1224020831b011a2e5c00780111c5e3a845c28b8d1722057c1538dff06b60402012cdf7011a007424480410002009401384b9001e03040208b7f17122e7c0cc8011171a2e5c11783fd0472101c0068b8106ea07ec1ae8a52804f0074244808d172e2e240208b9b004e2e7c2a7849f002200345c68b81056633f2013c025014e0002012c01d091237dc5bf808d172e2e240008b87032a00940138b911dc2194c343802b17360ab43608eab173e2e8c2af8e80805700742448001011a2e5c6fb8b7f170e00940138b91008215a40088b8d054e1b045cf84b31d69009e5c38041171200440138b8d173e03e40158b9a81f311f415986c880d7122c035408d8ca2122400e8b9280e700b4360404d8916398200ec041001a0be4020800d003a00040268073023a37dc0e880b9008200345f98281178a12a40464073803a01cc25c8001091a13ac2ad81371ce901ce07c804d0002007424681e10082004460f8c21055630ac03984a9179601e404640f9809a0104008801d0002047c00f80f908ba04bc0d480731ee6085430685471a5a048c2588c5a842b0104006803500f20a0405d8bd4835315a424684eb035104be0208011009a03e422e8001003a1234017812f05ce119207cc04d00020074246811d01f204bc0f0c4eb0ab606a62598475026f19dc0f0412f823e01cc5e9801f023e01e401a860d0a8e06a207cc04105ba03e208ec04100220a9407c8c410556314207cc56906360d12060c48d09d6047423a404d81720132027c08f0eed013600e8041001a3af4027402b896e12342b482c709b50076020801d002200ac15882b7025e30fc0068ba8803b0074015c041001a0c5a00ec0c1008200740158291002200346208be701761282015c041003a00440078c2f189a153c07c401d803a0304000802b004e308c00f804d026e37dc5e980790df21ada09bc001004f08ec11a8026809b000411d82351866009e7b480268057007423e827901820104017823b046a06dc0158c1d186630ec006800f17ca052405d8c35058a0f6c0268990805737dc7b98137003600ac0e6c079006900ae30682150a8e1b3c252802a826f2f2c09b801f0d9100760608041001e00740e6802f047608d46fb81bb029e3a720e6c00f001a3e1c14081cd186601e45e941cd8002) (ReplayFast.packedGroup 6 0x69411081a08ca3124c0c545c784b2171a268c00f0d8500f62688651007a21ce0f683da909f36942d88d9c83ff09340ff46678192093413381ed1d8a163c7a784e70a7a11fa01ec03d15cd194601e89c28baf19640b744d181fa00f62f2803c823708642ec403d823607b401e84d1049a175c2b14621849a0a622b1c24d0856024406d44d184de134203acceb19a601d465344d183da03dc126825d06be3b14268854b849a3d3c14c44d183da04b4375820f01ca12ec0dc411b823603b42f684d0823726d4137835f0bda00f408d854b0ac607bc3108663109e19443338642909f144c284811708ea08040948737800e0512321c3471985188612685d1084e01643288b0914260724664850115e5158e2a5803d04ba093408d8b09142622b40e480450ac5152e01e825d0a9608dc0fc859102362c2450988ad0392011431087371975188608d8a13115a07242e48591007a0164321851b1cfa2c0c310808f0c5e340c37186528c8706dc27b81291e9d152e2e4858f0b16093401e811b047a190c7628b091426072445680451992152c73e853f199e12cc2db8cc68a972c24665854b1986331c26f84d30691175e06b85d689a31344585473f887e0964070473d849a164421185d0839f09640e74737811e2c0a384c00903f51be628d805b03711ba61ea8353050e386236ec47d012a175a367cf2104b210fc77646b3825206e2357c51b0ba91a060d68e888cfb14946f4466986a60f54210828706e5199e50981c91611198e006800f0401190e11b800d0c8504c60dd81b5097e04c232fc4211c6d19463288879008e28c232dcc9d19c601d4661465787922d82328c0451d051686214824b0b410d0e3158f32807b0d0c01e865103da0f6c4e1465186862b9a2ffc01106f5147e354838c87b7092c0488642868717fc07d851f023617b42f287090ca21b7413683db0d9e195c1a189748caf054c08d86dd00be1acc24e8b5c8c1f047c10643db8a3e046c2f685e50e12054c32886dd16de25cc1ed86ce8a3f179428f456b8b2215aa305c5850112376a2ffc0ed0079175e00781fa8687054c1a183db12c50d9e13c836687b7017c1ed4531887e09646e38dc10c1d13a612b80630a5e10ec179860a880f07b420343ed82a612721a8c133028d067e274823c807b03f401e888f023621e42f2819e82d3109c0b4403d807a03f20b4c50d0ba100f6061824d007a046c2f685d70dba17942ff823f008a054c0b4835103d607b4298866d0b860fb45b78f330c5e196c78e84f90a0217442138b4e8bff179408d85ed0bae1b74126803d148a291c36689130cae174427c85ff1462142412f80cb142607b40ae823c8bff10642ff4657884e0164518804704de333466185bb0b7a0d2c66382dd198917fe02387e48baf179408d89f30bda2a740e4803d049a011428f80cb04be158c0f68a628ac7158c1a8451f953e17b454e89230cca2a2227fc7030c7a06a21b2c0a50dd5067e33388ea82d308fc3148657019e067c0b44351847e07f40ff81070112198c067419f811217fa03ec44701d500f607e85e50236067c12f803d10f2223c47581c302a6095c03e85ed0df223a40d186610e021abc2eb88ad11c6165410ac1ed0d0101f6374888e807b16442c2811b007a0d4403e81c302a617b41b282151e66147c5b283e707df149c12b8dcd06890d9602281c31b7501f65238a3d04ae105c04783c90bda1b74522852700fa1ce410d81a30cbe198434f870106ca0fbc1a243518236018c33485ed16b62d745a9852704ae1cdc20b808f042a01f6314862d1b821a8478b85da807b067c12f80cb0b1e162c2c8858502361cf439f89f31522105c10a86290c5a1a8433e844700fa03ac02d85ed153a072401e8151197e298a03ec0a514c500f6022823f082e023c10a83c90c5e18b4312865b0d4201f40b7816906ca00c427f810d07e60d44320803d0be9206622380a501d519a60318a368a63095c585449d8a5214c20cfc873093a054c0e18591023619442f6887503da096c40c884f12ea19a44b986290a4e370432e819f0bae047c79648199032017c0e1888516ca105c3724885894a18dc31586cd0a3d21d63288941103221d431482150a3e1b345b248759b8e1294585449d90e6164454885e5111e08543148dc712462a7c12c849c90e7046c48989f30bda291436685e5148d130e26185a890db047c0ce481991d61b344744709948e244c3668a448dbb071c0e18a4487b71c24252811f07b5198e2b881688ca3095412b897487b7198c0ce411b87b6046c36e80c703da2b9a1edc3db10da032436e811b0ca217cc0f68249103209942df465182362b9a2d7c06301010f6e36e81110a1e09240ef81890ca216bc1ed886d823603f240cc2650d6307b42c78f4f08f61ac23fbc15703a606223f2c1c704ae149c7794739882e1ce23dfc43b1dd11ce604780d28e6f0f245a9470b846e07dc0c446dd9386046e08d81dd02221b742e4855f040200346ee46dd8492046c0ee81110202062c361c00d03f519f6548888f152e16d60478dda8237046c1af86311369150612481190d09046e2f2899913c2095c2f689df0d6623fc12f826f13c2266412b89df0d6623fc06585270dba09244da81ed047a16fc0a8867d0b6a047c2a0811b033e35e433087010b6e175a2dac1ed041e1bac07280a50b6a))) (q (q (ReplayFast.packedGroup 6 0x2ba4076894301e62c2440085e5161a2bfc5c289a48c6b269431a8db697c71b140414be188662f7e5c280e297bb10b45eb41d1877a07425edc43301c52f661298bd18856024c79b4b9182ae06d46f08bd1030d09fe27c873c839b2e441834183803e09fc240417b82f6060c11e401b803607325ebc40f08a1069e22081a697ab0a7c23782fc806b007c01a4b5796ae2f5454c852515352f56297852916d92d5e5ac8a870a4e2d5a5e9c08f01a108b611b822d03f52f4624c8284979f003c02048e99b3e334c1828d80891721e428088e888d318746e18d2a81ff03fc24584688d2b10dc2e1834f081e113435c8dc10d4a17642ea838d04461a525e6c44b0be52f2e2ca812e9793071c12b8ef4978f104c5e04bc584b63ab25e1c43106892f0612b8646977f09740ea8df0977b10c42294bbb84323c0a5dcc26f029d0d0e1a186ba976f38fc1e14bb587763d12461c12711852ece11f873882c3059c0b08d6697630bcc381c2570a5e018c3df4487890e1c0a5d7c0470aeb0f142ba4bab82c601aa5d4c05b0d9d2e9e217844e974b16dc2a94ba3839212f625e84549743088410c816e973f07242aa4a2d945a1aea5cec089007e03425cdc08f0de10a0e11f828286b714041ad42b18562328a5cbc44f17231a4c35f4b8d877a028c0b84a2994521aea5c4c3c5089e380c39c4b8780c63bda5c2c63508190dbe287836e9707094c06d4b8184823c325bfc1ed04b608325bec2f916f7380c22a4b7980b6037a5bbcef71c1618a22bac08f0ae92dce71f844c96e307546fd478588820ea23bbc7851ac11bb60b08cd889473a641b144838906058c25187768b6316c42a942b7856e1bb25b2c6bb08a9269603081ce91ff18ac35d840c8f0b35dc1c58d1e8f07269404788588eff133c480477782c6398236cc34f1cde376a34ac32d0c2d184e30984b08cf729842cd8a648ceb058c6604207846e081a323c52706d90fb603383ec88f7098423d44b18962191a202c43308a638fc11a43fb880a0fec1b9460388823be22c3c42106e515d67a180d0897f103c21686031bb512f62aa86e30d7d09f6209827d0ef5121e34a840d879e115213ec41304fa17943c5427d8826103c3c1848706a61dfc2f6840d04fa112c1a4828707aa0dcc2c88776890f104c2f6878907ce1e141dd859b0f022dd447f427d88261e045b88789081e1e0c3bf8411081a1dec2f2878b16ca0a9414384870aea12cc2a284bd097612fc0c982e507aa1e142cd8dad1b32362c6ac84cd04fa19d4163457588262dc43c485e50f1614942ba83cf1b4115d62098b710f1217943c58525081e1e0c1d983d50f0a2dd42fd44878f060a1c15287890f0217943c58525048e2d8c5b985090b9214fc23a8db31b0e15d4243827d0cf61b642c34b6588261e045b887890ef617943c58525081e1e0c206877f048e2d8c3be84cf16f2318c6d485451bde09745bb8b6509bd2dde2098b710f1217943c58525099e36a425d84bf16ee1de25bcc4db097212d43bc825b16ef38ec3bb4b718826103c3c1877f0a1a2dc25bace3f08a92dce190832508ae10142c4800d06f52dc639e877689ef142427b4b658ef207b43bb4b638a2616342e84b61885a0eec228449d80ce12725aec257026d1bc620c86f08c3b095c30e418d8476000427c822f03192d4e21b8f14968f092477f4a9188622a442284b3f847e0352585c4310866240a581c2f914152bf62188433085a25c24cdc05f13352bce21884330f41038e02f80e295cf196c03c807718fd277e4ef8d628d6f1adc5738c8500f632e24efc9df19d52b9e03b807919012a7e11f80d2953b09342e84a919e0a1ae2547c1c314492a2621585d094f7005c174447d849611f23bfc41308221dfa53cc2b71b01101e06584068dcb143c39e450388261b92251c4a30a0529de208840f163d29d60b1816119a9298e45f8b25008e204a466c4130822103c46648638826103c431470b84921c2a529c24d1e9e174209bc431026d0c862138320947b07bc68944a184921282516c62b01a928a631582f8944f363c6ce82b1194d125e24b828e82e310cc0b880e088f711ec2ef4a13889603f24f9c04710e127860598ca693bf01e465349c99ae226d666281671a5d11ce12580c908e60574262499b84aa3cd24ccc0491e71262e64f8985817234020f0c1e119390aee1e680330575260e216838c8507012c28082828d0b044c342461b8876018c30d46e19b9606822ebc5d70dc114b6127852c8503109412780510501129612b84a49303389c77b41a584c206924bcc013030d25d628884088c3714bc77b44ff84b213fc780460f84c2049c12c843f0456186c107452384a208f2265c421065225d419342278a46132c2ab41eb8a16145423d419d844e07ac307819c8dab195436a4975850e0d222c0c58103e5258e0f8820e92c3074c09382611be125065a3804711c5171e6e38dc10b8d248e08980550315246e0a38009029923fe29285d491d715e42d448d988323c6a461c1d9037119de1328676915b0d3c1b148199b820d122b8c26310310a0e78e8571050518f6130812703b222b431e8703046a3c842ca851b1e5122b60ec8259087e073c070805b0136223e08e8237045513ce0d884f2910b076443ac12703223cbc072811c840f081c0da46c38a3617ea0d2cdc71b8214c411b85c68343) (ReplayFast.packedGroup 6 0x30c1e78e0c86ef06a421684310ed50c26132859d0bbd036e06d81a8857705647724273896a1374138c48f091a2a220e6c27104ea10440e6828a81b70f3c15d81a901b609cc184870f0e5e09641ae8760863f17b407d430981b609cc1f480ed0ead09ce15d81a907d209cc18484550d72382c07685ed0e660ee439543098bda09642e1851f06120d743b286cd0e761d2c18ac63d13a10c26389870d060f2dd478942cd84e209dc207836284e709cc15d81a908620fa404482cd0eaa0b0c3a0427384e60aec2e983ad0be509ce1f482bb03522e0c01f8253085610c4138827306121d440b487070b0a0c1c20787550ade10e43a7430784e209dc22887410d760b0c34f83610ea90b361388277081e128c5eb42c386a610942c880950bfe11f215dc3ad0d4e0fa415d840f05861d541f482bb08220b0c3a88bd907d10b0e2f280ed0e6a1c54161876685770fa415d85e501da1cd438a851f044a0d743b342bb859a0fa43a0870708560324138827704e6115435d86bf0d3e1a3415d874f06ee1d54183836106c61d442c2808915122e0c18f831b062a36041ca8d7c86ef10ac1a98591012a0f541bb42cd81b61dac2f287568587018416682c2842b09ac2d1821483530eb40d4468b885e1d9a28fc27704ea03142198e0c860f1044138827704ea147c18384f9151216141b0863f9d32115228fc69116c90fa61f4871a88730aec22a868b0d790fa61d6871d07d21c642f6871f059a0ee219ec69906790fa639185e50e310f761d680fc859b1a5c22a42c384e609d4070c42f066d036e07080db0e320b0c2f28722858709cc28f82c307d1036e06d80e1059a10e41ee87548c2f16141b84439814603b4396843908fa1c9221cc42d007e0c240298728861309c413a841106110b3616680e087bb1d2436e8740859b09cc13b842d071e0b0e70086bd081903861d6871d075a0b0c1d6843918261aac31f8711066201843b140db875a038406d871d05871cc41d680ed0eb10afe00880151705036e06d843706b20dfc1d6827104e6103c30b82bf188630f41ee82cd05862e2a15fc0db0c2e103c21b835906fe0eb415f83dd00160b0c5ca42bf81b6185c207843704e60afc161c45104e209dc13986b90d761a9434f838f015a0d8a15fc2bf18a60b645c742bf857e0b0c5ca4617881e10dc2e1827704ea3832184cb970611036e07083ad04ee09cc13a80db0e3a1c8c38b842d0c2e2f742ca86b908fe382c352851b071e026c046805b067a1c6a30bc27704e6260c7028bdc83531d141d6803d0e21036e0d4842d06fe103c129842b06b20eb4138827704ea2f5c1ef86b90d761a7c1b1808901b600446238c430c2d06a61d686a681c30eb413b8275018a10e40518c130d56380431f81a901c20894356840f0d4f1db42f287588a3f1a9c111851e8d4f170c13b827304ea10dc2cd86a6875b11842f783ad0e9e1c1c01983d108c61b9a3a9c59106e11b9e1388ca700163602338c6710dcd147e13b8273086e166c28f8f008e4f17f437e8f00875b178c1d6468f8d461ce21dcc43b04e609d42928334875b17bc3a983b90bde1c9c221875d0b8609dc1398275087617ac3ad8525066a181c3808de51e0616543a482230b3603bc34787570e32105c1eb80a507590ee660a85ef07721c1a31cc0cd01e90ee62f585ef04b209d41dc80610eb610fe29287be877317bc3a941a9887e09640d483b90c72380460943ad875a1d523a6cb810e9930562f185ef0eb9304e13b827301460e3a608c2411ced2a2e545806300be2592545ca8b00c224924bcc0d712f1169e2b885a6901f00f440746dd849607b436e41ff83da07fa607cc0507d61c0a1f4c3e907ce166c1c64c0d8a1211d253ac41f0ba1058653a81609817074c08e4c0984c207647954c0784b607641158f2f024e08dc2ca86af036d301612b8c038a5e0db25dec411177907d60fa8abe9803055c0df4bff8462378a5fecdf915112fee6f58f02804b3b2401241bd86ae06f25fcc2571ba12fde2318e8697e737046e3843f01c23c2411a4bd384ce148a08ac1150fed01a621385d08077008c01d806896c7075c6f04a8984a62a220b0c161198528f620b8bd28d0f032c34342078462081a1f6c1c507d9069e1e981a693ab109c5b148af95fe22ba10fc3150465067610f819c837b03240de4239847228f24e8c0dd089603ec20785ed17e627544e886650bca275a5f9c41317e617b443385e510d219944304bf397b22fca5fac1f10b052fce20880dd0896273407d8411079e0d7412c85e5139d2fc6129851700ae14b400983fc97df0f3c1ae497582ae25d25f6c43b16ed0dbe128836e97d7071c5f345038386018c2814be9849a101a5f3cbdb00be323a1b2c26306c91be623f81ab0119066e0e786f91e4106660cd81991a912e0e2158b829723037407a436b86d6344469a436f83ae0dba573c26102ae06ec064824f047a07c40288b908cb7049c71d407b8cb62b9c641807b196d2f96024804710f928b610c8a2c8c3f187c64980b919f1187e05780b319110a160dd8285036906365f2818d17ce061430f4be797ca055c0078dbe97cb09040ab8119030d07d601e881a831b055c120825d001a07d40c6823c944f0f4451344098a2e10225bbcb77014d13de0ad84f696130bcc31286930c0e01fc1848337005e09e414882ea95ff)) (q (ReplayFast.packedGroup 6 0x2f9c52a419b81e62e0c2f285c902fa066c136856b1702171c353831a8b8f08dc2e3431b8b5613e401f854101c62f9c18d867b1ad9066e01f83df092a115435c86bf0c4a195c34586a70d56049c31e86c1033505f62f285c909f209b45c180f30192091c02b85150a1606140be840d04021ae46e387030a82038c5ed8e3d153611d412c812b17e51a2e4c28084812709bc151404381260a8c1378653008603cc28f817101221a2c56888fd0d5b0f3c22a86b9034a2772345c0f315a20f3c0798ad111fa115435c8dc70bbd024e3568171054603cc06b804304de17247248b710026024c24a868b142218fc4e446ad81261ab2387c5df127d18fe31f8a108e07055c3818961181638f47208e791e5d1c0e56885c7881a1ae449f85c7160d1ab6151826f0ca6010c079824702e2182432b868b824e001c00981448caf12541ef85ab142218fc6ba85b31aed18fe0e48b048c13055c4bc419b9b82371c4b7819b16d90eb6188834681c72bf41d68b8501c5010e15180f30a3e05c402180710c7e194c5ab85450c1209bc67386a706e239241e78cf28ca71794151463f8a3e01c40b88043054603cc1a385e516ae151467743ad92b210441d6462799a6358c03b8cea8c132dac5b48a970d9a25b22a0cafd12de24845e489708a57276c47e89dd0d9a265a28fc0ed054512561e7865685470a8c2f5849489d30cfc14383d905cd125627482a302e22ce438788bb0d162cec3568b391652125429589c10c7e094428b87f702222ada24acb3b0a4a032c24a8a6f0a3e2884022823f0a822cbc3138b15050e0f6455b85910e7a0de427c80890aaa18240674627899e189c2b74541808a149451e86290c5e370437186531bc91256292843b00c61c0c30e8bc90a822fe417886fd09f22c5410d862b067e1ce424a470f96720a8c0b8868b167603bc356468b8bc60a8a2cec0490e1d13a6151817116722c84274894f165215942f18b3a8acb018421e89a50a4a2602274c17116722c8415180ef1176178c59d8b290a4a13a431f8a210a020be4304855489d313a4065851f8b3a2b92274ca6f09d22ce4590851f129d13a653781710a562c8459c82a30bc62cec2938b290876018c274821b16ee03bc45d42a385462cda29ac88d181e235a151c1710e3a3d343458a2105463cfc45d42a38546168455b42a38d16288438e8f4d167614d40b88b21082201245de86bb0d7e1a444e08b29181e3d4472d8a6f09f22b94151873d156d0a8e13c8b29165e0f7c13d8b1509b22c2402d84ed0a721594151468b8a6a143c128868b0e3f0dbc0078b628d1705c438e8b3b0d1629ba38ec5e10a691c6620788de884b18ac35d84248d5b1ab44a743ad875a25c2387c501061914d659b85f302e22ce4387863f0e3203f40b88a21156e103435f86e30d761a4432c81930ba614d42d08b208a6b10440248501099a3c6c186816d0ab2155417a85348e3305c459c870f0c7e079407e8a6f01f61c6455b471b8d920cea0b7c0490a0205ba38cc171079e094c57286dd080e0f7c59480630a5233942798d728e2714a4745470f81fa05c438787130a551c5e2098411119d1c3e38780fc8e2b295456a8bc711391c3e3878713956e03243188ae48e23145428584748e1f2cdc0b88a6f1672103435c865d1c162ca421780630a520cec2a086c98c26068227ec1ed0d91133626684fd0ab11c3621780630e0f14a477b46e792de1b060e489108c7f18fc51046ad8cca2ca2355cb6d0392290a353c6a7153207244f846a7838e070c5204699932e071c4ed468d9242071c4b7468b981e2ca231fc1c9167114ae53781c71671125624a8b2e808714ac021460f91ca239c06dc8e31782223201dc0db007503fe06d80fe8007036c00145f581b617d22fbc0db0bed17e606d85f88bff00cc04145df960e269457d40e381c629822cec631156d15be01980848a8300cc26786c08a57017c0308a868a3f0b34594436184f20d820ebc1d712e910966db8424895b14ac2ea84ad0669132e0eb81570a81128e178803f099510e65698bc114a91096229843116b1102652189f1178229021f4c05f07bb09541dcc3cf1e690eb64908bc112dd0e5601e8ad0859b10f42948067130234aa0d4c43105e634ac033852f1de105c640681710f360b340d4437782ae258408e851b00b63bda166c80d059a05c4076879a859b0ddc13e81710f3620ec1668839104e36dc29286b906da20346e082570ffa37943ec8595110a1eba0b8c17106ef179440642cd8bda203213ac1ed0c1d05c60b887ec839b055c5f881d3081105c60e68171106e03cc4064171839a20ec06e844b01f60f3c0b887fd081e07b42b5882e839b09d441b85ef101905c612c8171026e07343fe428b94520a2a13bc0dd01ed09d606e8d46844b07540c641cd8b2a026c5e241a981e220da06dc0db035203341ee41a98bca0eb41ca80db035207343b4808f0c7e0b320e6c395044a1cd40d48377088e0d4c3458423072a089439a80cb01b606a420980c304ee09d42288e0d0d7608743a3862b01a61cf42c88089039a0dec015875e86ef0e5406d81a90826030c13b827506ee114470686bb043a1d1c31580d30b2202243a64225835210cc06d8413075a147c2288225043a1aec0b8862b015e034a0e6c1a909f207321d6c3cf03510e560d4843101b6104c13b82750b86) (ReplayFast.packedGroup 6 0x66c28f805503ba1c0a392c51f03360774225805507ca1c0e1e786b6842308dc0ac82110b3e11d2357c3550e59147e0cd85ed08960d1c06c42d997720514269813281b3066c225872f05b20362250c1110a3d0b660ee83e500aa01ec16c84a0884b17b40cd40d988961c0c39987030896066c06c80510e49036638180050896066c397835f0e0603641d081dd07ca179407c84d30266051408886af154a2a9c5d88a4a81f329ec5dc40d981b20e740ee8243043e0bf40ac80f908491c0e397819b03ba112c1f2803700f51a3634683e90e051cd62a68da08e6715c402880f68e5f1cbc002819b03ba1cc61e786268e5f066c0ee83cf13bd160e09985828e5b167c5fa4583829a160c0a2470f97862944789868c80cb01945b8405f8e5a017c387472d92ce018c493435182260bf423783508e57073c492406b824a01ac68243198dce24920bbc187031605dc18c472981ca03da2a7c54f1cf5154611b84d08a9f15446d3854f1b5d15462a685511b511c9607b826d00f9186e585844f0d72382c4cd88fb11f2186c48147239a0202bc68f471d9a0e329c0568d268e33240c4788bc112011c56137819a8b03160411e470f80c22a32381ca650c6a297a373c965181e25da370c2b90566328a357c8cd158e2b3456786af11451b062098b888d5f10bc5d742e585ca002c17646ad898a11d2355c08f16891a9e21782f3066d1a6622285a30cee0ebc28d829106751a364978937181e245a345c28d00aa0c92304cae1181e29722c1c49309b515fe0ab8bd28a4720d44198bc10fad0c6618c840a8337066c509404f809e1faa250c51706490e560fc8a88839b004c0c541ab8e2237820cdc44b01f6066c13582b7088a07341ca8157035615c40288b830026160a0d5c1ab0d151096285846d151106ae07280c904d6055c2918445049e18240d586f90cee15fa1cac2b7072907362f081cd072b01bc2b88aa286df2784693419b8336204c0cd836f05861f8a1b7c19b084a112c3fa836f0729109622580fb0336032422584250b16163c3fa8263014a1284756468b80a22e0a1cac431101620241ca87ce8d0b07b410b467b82ae074c0c34657881e2d72250c1ed0b4a1282321cb2d00c629ca31fcbe308a9183e14d84d305c9066e0cd82b780a2158a158cf31056e0ac46be45df84ae29720efc4550d8a02120cdc19b0896077c4e345838856093c0648523031e07cc28583551dc915065ea840a82ef0c440bb807a8337066c22585408ae701bc2b845418a5a145c02b8013002a062c19285730be514d62938b4083370a040cd449582ae074c24a453180a210e60038b828337112c07d8439033514ae1aa858283bf17cc28781df00a2044c0c54495849e1a1221cc15704ce0324212836f1db2148a0ebc1d703990dbe12780c902ae098471e85f30a1e0dbc544849b0b2510262078408884b2a2428785f2881310445a24395976e18720cdcab1149a2ec455941898a5e1b8430e40db8896010c07b40d182e20a8c2f7839502e2010c15185e50bda03440c485ef01b6104c0c28a430812103421886b91b82261c093826f01ee301c0cd888481b7062447380db0862103435c8dc110ca049c0ec863d180e213443a819b81ca165435781b8831322ac5088185882605e647f8f3281b7239c47280e311190346151826f01a2063413685ef0086091c07b835f02ae2aa471e89a710ea39e44b040d1854609bc13685ed0bca17bc021824702e20d7c06d80d115a206142098178830b14d447340db854617bc02185ed0bca036c568871702f310e456a40db82e2010c15185ef0bca17b40cd80db04de091c0f684d102fa1a6432140db854617bc1af826f04da17b42f28043048e05c40c280d115a205c402182a30bca17b413782470bde09b41af818501a21c5458240d186e2145c01e873d0e160f7c24a823d031200fc0bc851f0112036c2098b7b01a1036e47388e50e32036a0c4c17d0d322d5c2a28d72830b2aa40218171054606242f785e50bda066c1378247007a1c5c30784250a3e061408880090e7a1a641ef84951315109602182a30bde05c401e87170bca022421280d08a3f08b477e8200831317b42f285ef03122b440cd87170a3e29540e38ad28a3f16ac1378ccf160a19ec5e08b068337250438b860f008e066a0c4c5ef0bda17942d5826f007a1c5c307817d0d3206242c8819b008e333c2d98ccc83372d245a58bc114fd06261ef8495198a011c578417d822237740c585c90abd038e20680939c7e2f0a021c0430bda0a8a021c2a3008603cc4ec851f05461794021809302e214ac47e86ad1366010e28f82a302e203cc1ca809300862e0c0be819b0bbe003c2f282470cae038c35385410d55038e12386570bca03cc1ca826d00ae06243fb863f081a08dc07181c70d7214c45b646578d1a1fdc37345df9706003c07985e5072a2e0c01f893117ce295420686b90d7e371c3128085005e051409385de8c7f1794079839504da091c02b81890fee103411b80e3153614c435c419b82e20a8c28f8043012603cc2f2839502fa09b4064873d092a115435c8dc70336171e11b83da863702e4042419b98221c3a0bec4f90bca2e0c01f817d0336003c206831b0d4e1aac37385418c7a18fa18dc6bf0c4a0c6c042802f028a049c35f86250dc60214582802f0ab213245dc431b8a82))))) (q (q (q (ReplayFast.packedGroup 6 0x104430e8bc111b60be451c42838a8a0a0c1ad8aa085070a0c137850b1ad2330c25880491491142e0e181c714910a0e3c587c90506210221cc439154112fe44482f913d90d6e546889306b627da258c5290a4e23741418a3a888b247c292892687bb2f0429483dd12cd10e64bb8d2b16bd06566b48d55032a33ba0d4c5e50069017e02f81a882df07240b7442584b630421f8c04f01a10f560ab8c0a879b098432d43b5876a1a521e5c3bd097d0ea602787c0874f0be4512437d882610444434035806a377a1b4c4550d7618ac56f8b0311490d7e02481c30b5d00d62b980348697023c55a42d980b6101215fc3cd0ade0ac620886230c4a1a4435f83f0846720ac3ea8527105900d603780348423084453881c913d108460e381c3144507362938b2a806b1fd402780350bc20734304820b951e29ca0e6c60903370f3c3218a2513322c9201ac04f089607941a38a131bbe17cc33c819b073e0734035837f01920234215820b054a0f5434486151a9200d464e41cd809e0e7c0f2844b079e2a8c6b182c307c9066e6ef844b142617cc1a3819b00d60732105c44705360e941d3840b08fe13c42a141cd88560234064820b039a0afc17341cd874607341ce420b888e0e941d3840b039b395423f419b809e07942258aa305860f941e78627000a277a0c6c013001e2e0a035c0050871013e0cd804f03aa06340e6844b01ee01ac0cd804f039a0df43f041cd80d6066c027825d02ae090c06587e11c7a0da20d4c7df0f42019c416418788d21fa209ac4b7075104ce29787e8809f066c2f6819b04de013c03585b7026a04cc13e8112826b1ecc3d287ab0f6a10445e041338a5a015c0e641138f661e945e087b481f303e416c8133178220ac0d4882281f31e7c3c78bc10f41013e027851f0335013e0278071022600dc089819b03ba090c07c825b041604ac09a82110a2a00140c34211800a062a105c06b009e0ac4225834b0226066c07c825b03ba090c0ac820b0b2a16942d185450e220f2c22a86b91b8208442a7879f046a2102108c0f90b4a08ca105c1910a2105662cf89628227066c0ee824301f2096c225835f02560564089814f09ae1ccc0c3c187031608dc10885c90e22082c295415981f20d7c095819b009e01ac225834b056238840ac823389b6066c0ee80f908961ccc119415982b22ee21afc19b03ba044c0a242d98fba1e3c3ea82bd0fbd04ce420882d0f420b3441240f981f2013c225853101ed03e638182d90336112c1a38e1301f212e409942d9833607740a2811100d61f82158c81d102a1f4440b82cd0f29056600b82b0809f01bc0cd8571009e0774121851105b1013e0cd825f088e03ac07685710196112c0ac834705fa013c16cc2d90b05013e089819b03ba01ac0028007079e062c0be85cd06be0e741a9804f1a0d0d461a883ae880b10bc77b43d59a9212c46af417784b638f2035c177033601ac0f9c51700aa2dc20bbc19b00d607540bb8157048609740f98e3d08960da407b837d80da07545734369814a0194388812d07a907ce0cd806b06d207cc036830e86d3066c121806b03aa05dc0ab825d031a1604223835f00cb07540ab824300c90d7e2e6850b1dc907ce0cd806b03aa05dc0c685b706be07cc2f68dee86bf09740ab8243047909b62b880a50366084a0f1c0bd191105de000804109f2078a035c06f00d50366209857480d7066c2f6819b04da09bc03580d908960d1c02a837d08960d7c0cd8243088e15c40758177000e00240c3822d133d05de1e786b7073205dc08c899e80d701bc0354233891a194210fc29b096a0eba035c19b0bda03641b4819b04de087c225823300aa01ac1bec0f70a5a073628b81cc80d70bfc152824302be03b4003800900161ba40358187045a1e0a119c369000a0364119837d079e16dc30d84048763001c004820086fb10444e888f88467112c1af8369033609b41378243088e03ac1198009030e056417e837d0b9a0e721bec26f0e610dbe222867686d3066c13780d900f6112c1b480f70bca2c2c1e784550e661ae457f89b7103226321b4c5710bca26bc4db8c0f131908ce0028e4c843f087c22584250691087e22580d9043e01c4223819b1c62032c01c8243079e0dbc30f83e507620df41b485d106e208ca2d4c0b31a4d087e06c80390336112c10f85ed069110164ca899d0c6a23c210fc19b0bda1c5403d803f033609b406c82430896138c2d485b7080a032c22380eb00aa0f3c4ef83e50732108c223840b001e087c33f82fc8b6f17940cd44058b6e10144e8877e8b6f272c4c88beb11ed101638c83e90b6e10144ce45a99aca32a403c8cec8a23044c363446f88aa1b1403f43d58b4a084a1a8c3550b5103660378511006e066c2f6835101b2112c1a485170d150d461a8857101b2112c14080f686a3066c2f6851101b2066c22585e50e4a0ecc1a8844701ee033416188af0d1a104457b84550d723704387435187aa0d7c211835303ba102c005800706a20bf41bd846f1d751c9606c851106eb0d4c211800b000e0dd2288c19b03ba14440cd844b0e4a17b41a381dd0e6601ea392c19b05b2066c2f687038336160e0ee81130b062ee425c81448a3f0774288c5171245036638180370a3e03640cd844b03ba0d24288892285b3077408982d88e070364392819b0e060b740898bb88e07) (q (ReplayFast.packedGroup 6 0x179407e409d8b4609b41b740818bc2009a033c04f1415009e0138067000603b45e64067804e112c04e80ff01fa000c0118049009e03740d480f900ce0f3c28081c9081a0ac404086bb00b618ac2b88438835301242188bbd1e7e1ae435d86bf1b821a4431281a90a0207247a8808100b615c445441a98862219c10788ae81ff0274013844b01fa013c001802301fe28240488a1681ff013c0118003177a1ae435d8dc10d2203fc11a804703523d44507809113fd08d6218886f10aa083e0528c0683532ef435f86250d7618ac35c8dc1009e104402380a704320db4781854d0102016c2b88a0e81ff281c0488a14813b000c011809d01fe1dec104828a81ff000c011804f082206a421884530d721aec6e0862b05f21de40528c070ee1027602787bd0f721eec048c0cb0ae20294035c425035a2dfa013c06b004e000c0768aeb0822013c013800300d6008c0768a0b0a9210c422986bb0d221fd402483cf154626b404e805b01ca11bc79c8ae10122045c05980b91ea2396c67a84fb090502760ed842b013a03fc29b855d14a503fe13385c7037501ae02780270bda03fa013c54900061044011819306fe15c402d81a501da082422986b90d761afc70586910c4a080c107806b10262cb4024807f05e610140708f51006612a42d686db004d01ae2e180230006080c20884530d7e189435d86b91c1610ac076857100b6111c13380cb06fe083c11a81db024e0b64205834d00d61f8c024807f00662acc55782f301c213642fe86130292003c5d642d99caa148417e4235800603b44d0420384a6029413380cb03da12942b180910d0a3b1400785a51e9e080a107c00301da013c4fd4209885e10c459641a5889617b407e40ff879e0da204ec1db0a721aca001c00300bb112c2f280fa800710342a7804f08221aec348800300ba377c04e891512ee0124280855a813b017400186bf0dc6189435d86910cb2104401180ff013a012428081c91e3605b42ac8085020e1324017893d11f6049c0a5409d81fe008c027854f00061ae4705890911de0764487809d0a4a0b6207fc0230a9e000c4a1890103b20286036809d824e04740dc815b0322169429f405d80061afc37186b91b82153c027879f0f1a1e843cc85011bca14945d24003889603ec104854f009e008c02e84330d761a4420881930006027458083a905e6167204ec6bf0dc6189435d8691013a012428081c91e3602042aa89d300b6146c461409d84ba1ae47058dc71476018477b80df0a36026c4c481d9024e15b4115400388661aec34886b91c16371c2088b5f0ede2924179848900c23bdc35380490442037c254830d062e028404e802709c2000a02ec6b91b82013c0118f21046a069425386b91b8e073c02e873f013a028435d849d0a3a1a4432c841101fe0ea2104c44b01f6153c6a382450192008c12e86b91b8e10cc2b788030f6a07640938159040e1694107820909be09c4035814c841f049c0ec825d0d72382c115888f046e016c0db851b080a20b2103c1271e5e083c04d8b79040d15be6e08023034a200478987fa834b09bc0d2455b9e36259a2a7c44b063d150e1308e768a6b001c384452b8ef20124437452182b606da252c0c904a609840f68ec5025a3d3c0488f0c874f0e9c45f43a98752285a24ec6bb0c5612921d4c2bd141d0df617c8a0886bb10c45b985d4845303b446a406791da03b44bb4035818608a47994023806a008c03387d307520df407685e5123a2a0c12c83cf06ba29f21d4c02300ce00d41d485e515050ea60118067093a1f4c1d48034893b008c027806713d61f4c4438f4114f90ea6076891d0c6a29f2033c067004600d429583a907d214c407683e70bca2f7c4af43a98a6a0ea4607804f08960d1c5a080ed0d9a14821d4c5350752208c0768153038a1e5c24e881e8a6b104c07188d28a63104c298452b8bda00d225fc0a501ed0ee60528bc480cf00d4011804f00ce0ee422583470a4203b425f804f02f20fa429585030a63179446a452b809e12c20bcc81f145605e4465452180e225744aa8797121a0724031826f19c512fe12b84bf06d912c62f28a3487d3179441243b9806a008c03383b907d203b401a80230772148402784b10a56140c2f388d48a57179c51a45218bce20921f4c5e712bd0ee60338023006a0ee44aa8c0f0f2d0ee61e782570862013c548852f103e28ac7a280ed1195019e011825507720fa4033881e8a3f17945a845118bca2d0a25fc52f0a6912c62f38b42833303b43d04197885e10c44b34195832a0664671819719c1129645782f9142910e645882f9142d0f763c482f90f8d0d6e0e4850100922e82141cf4f0ab506a63c587c901f30f3c5be407797ca1e2c02587c88047013c0d48411006a112c2f68545068e01dc07c83cf08aa1ae435d8dc71b821964348828306b610e4011826f07b910e6545872a80471114292851d0a421cfc0e7823500ba27b4011809d01ff165c02481c90a0205b407f830a87bb3c846b48925039224121adcbc1094a1b9a141c0710a8a10e402f8cef07ba09bc4fb81c919c501de22580350bda0d1c0d48545009e03b402c8283079e10c402784550d721aec705862b06b612c425f852504de01da258c7dd11223d144fa40779ad2335c03b84051112011c3ea407780b601dc2b887cc86b71aec31586b91b82) (ReplayFast.packedGroup 6 0x3a4559840b05e60d347064081804a000c01082a31e9a10442e183bd08a21ae46e087f50fc61b744058f01069e088c70682f3101101fe3de82f90ef501de010844b0be60094001802105460ef42088077099613f42cd85df026d01de01080250a1e000c12782a30e3e01965de86b91b821b2c52640518a4a2022018c28107bd00965098021804a008407685ed00ee000c010804300a200c4032807f161a251420883bd085a113c35d8659171a088410c816f142d01fe20883bd085a113c35d869f0cb2091406481ed084a15ac0a8807f122a25dc4b580490a0207240b681070abe182c0fd407f84b610441de842d089e1aec32c86b90d4a371c22d8b8d01460864040816f147e01fc4fb40818146096c216825516ce01fe0ec8bcb040d019620883bd085a113c35d865913c6240c032898880ef000c010804300a200c42f680ed08220ef4216844f0d7619645048adb126e01961ad8b8c80a3008420887b50fe6000c021842d077a113435c86a5100607b42b588350332028c033812f0fbe16541e6403180421044018800300860894028824503ba01fc1c3405181da0192018c0030042010c018841100a101964ce80671205014655683bd085a11444d586b91b8e03b449b845b0662016c1ea8a5a80631044001802100861fcc07680508043000c032808100ee10442f6808b014e23b4473872110fa072421683bd16c214040ef84bd0d721aec35f80310d4a196434886e302da3c6c186830b099a156408682f505ee127c3208e650bee17d40108599013e0e4a053c0f9148610b40e880d90d7628fc31585910de202245c084388117228c47f837c8103104403283f1077a10b422786bb0c56020455688b104861bc404489b703ba1282040c5ed082201941f883bd085a113c35d862b0486000c04581ed010207741c38551168d020643486f1011e022404089d6811710441f883bd085a113c35f86250d7618ac22589ab03ba03dc04588a3008e1bc456d8a5b038e0c6a045c8750de62582032c41100061e2c0b881d10d7618ac17c87c91006000c0b887f300a217b41218407044a15441c3811280a31e8403382250fbd009601280ed0bda0194028800300862ef435c8dc10d7619642088203014e24240458942814f000c021841104062ef435c8dc10d76196436580a708623c0405680a9180d02b610c8221177a1aec32c890102de23ba053c0df124a022e1ad8f0080a317b40018043177a1ae46e08e0b0d761044101843100a2250c107893c80a3010c12280c90116055c0ea81770bf6146c5df812d00a206aa045c2030d96091438c81dd122e05f403fc0d70941019607680030822010c1de8203086211442f686b91b82382c35d879f041e1e62012c2b10822009402c8d47000601fc17e80650a5621bc42d85ed068622bc0ec81c90b56166c667406580fe104421883bd08a2112c2f680650d76196435c8dc10bf61b2c780851b044208640b788671122076460381270e5206e2032c41108620ef422886b91c16370403286ba80ff104421883bd08a21ae46e086bb0c56382c03f85ed06d20f7203fc62b048e0be43dc87bb03da101c03f87c30bda164439e81fd09de373a03fc69f0c560ef4208834f011e28f47ab830306c5019643d820f10ed00961588431077a104422686b91b82382c35d85ed1a8e032c18a8317004a019411a88ae80cb055c12181770d862efc032812d0e21009621883bd0822113435f86250d761a4431586b90d4a37042258047014e1bc451e82190116176c2ec851b094e0c3c1a3805b00ca01fc27c8033006202b47a8830d06160fcc17b8025071e049414a81190d061d0c2fc4317856217b418a8431077a104422686b91c16370435d82fd062e2f041078888870f07740be431788620ef422686b91b821b2c44842fd88620ef420882fd08990c56208831508620ef4208844d0d72382c6e086bb044a0c5a1b4c20f0f010c5e3f8820f0fd10c5621883bd089a1ae46e086bb0c560c5c18a836917821f2c145873901a6148c0ffc0890b2207fa1b4c6cb0fb90d0e4578bc111010c5e4008bc10f990c563c48bc10ee90bf635c8dc10d7618ac14580a68563000c068428b84323c02136c59b076909564bb8067154108d6454820f8b860bcc2928de51e060cd41c382230bf9080e12c8b8c81bf1b2c48240a18782166c5ae406784aa2e32011c5250c31000e03380030142008c06f8adf04062ac206fc44b00ce03ea050ca1300cf028407680df0bca019a06fc023014217b4001820f01da10c406f8413081a1ae46e0826c81bf037c02781790862114c35c8dc1009e37942ca82351e7e09b645380a5180e217a11aca0d077227f2107c003004602843fc80910fcd037e218804f01da06a2050c0a10006037c2f2895e81bf000c2f680a107d2013c28f8433081a1ae435f8dc70c4a12c40e485110dde018405980de8353234c4118f3f146502862f680230006174c0d488f903b2028449d41a984b2000c2f680230352083c20686b91b823c0c40f831515dd083e00185ed04b206a401182bd15de18f44e641a990462fbc5a040ff921a2ecc11f80d312ae027604480818b222e02033c04f000628d441283cf0a622354013c34308a9000e04080270006008c04e80ff0bca019c2088aff15c21fd4280840d0092192435d40678bca019a07fc44b004e))) (q (ReplayFast.packedGroup 6 0x31c0448585079506f665381af8dc203e20d5c1ab017a02fc64641ab9a1e02e465a412f886e0edc1a78f01025e1bf4178869f06c20c820b5c24d02d5028e0518618835313240a3419b85f616220ccc5910cd105f60ad8df282f70b3c18441798a26294a0bbc23d035e085a0b9c23703de0a12082c5c90531040e08181050cd905b6179843e822b3c0434e8114825f170c1a7872682571064280804b05f23b9c78d411982fa2e742504115876e22b2089cbc907ce1f92083c12b1e9d03fe1288515091e174207ccd831b3a0ad465440df84a2145408a40d985de12dc17340a985360baa045c21916ed0096124802480e7022c039802115bd01ce0398021015203640f683db1375036608680a9815203b403940a98116377a039c0670042000c6a380a70bca22d432981d10d7618ac20985e10bca093420381ed00e6286c11f8bb301a62c7c044873d0b2213bc300851880e71794065826500e626ea053c0211562022e2f280678042022c592802101162bdc00180210116019c4af82290116008400180d900ce257c065824704b62d2c20981d10d7618ac34f8ac703da101c07c8b450d562ecc6ed8a350b0a031c4e7406796960ef421680a3014e235456386dd08122d145b08067069e1ae454186a5072216541e689ce814f104c0e88b8d0d760864315873901a62d1404e8ac68117022c06c8bcc8117022c0768003004203640538af115ea02a420988a6815300845b086b91b82166c6f28aee814f029c04580d901da008405483bd01be104c2cd84550d7237046f288ca81bf0084054824716c21ae46e08bc301be101c07f859b1bca05e207fc247004208942a88387132503e639e859109de07f40bd8dce81bf2d8435c8dc10b36379456040db8b221882054cac511a6074435c8dc1086206a411286cb1501029e00180d900422d2404580ed119e1c5c21883cf08a22b0c35c8dc1178629fc11281711e8a28ba045c0210006022c578802109fe24ea045c0d90116008405383bd09fe115401086b91b82166c6f28954814f13fc4ae408b81b60364010808b01be029c20980a8814f029c1018b610d721aec6e0862b178624b448e822501fd037e4ae88d30826080a06cc02101f2036406f840915ee1b7456340f981b2037c07c80ed14ee036407c80ed00422b7c06c80f90dba041a086c021156103e606c80030042010c2f684ff1291037e01080df0bda2c9206fc0d90862170c010800301f2010c1de8b610d72370435280df01da2b7c36e859b1e0217ec58f8223069e38344c1832d163903e6010800301f2041e01080ed156103e602180df840617b44a440db8006010a06cc02101b2104c2f688b4813f027c31440d98042351c06c80db16c21ae435d8dc10c5617b459288b515be1b2c0f68a690d0e286c799880681b717b455840d98042000c2f68b20815313fc42540a791aa080c425409f8d4a3c6203fc211073d01ce12881ed0b7e029a018c249080d008601880d900fe008420880030896027c1e784550d761afc34886e3015210ac2f0834700e6036c23f851b0a7a14ec08383df1b4a04347a78a5309f2037c07c410d957627ec2808ba2820f112c1a384550d7e1b8c35d869108220d642c48a8909f2146424c812501f212f42a981c9143a133c6ff8f0681f3288c2328b2a81b701cc03f844b015203640108031013e000c1e785e1068e385c07c810715fe036c505410784a607b433384e7151212640fe40f9957627ec06dc4550d7e1b8c35d86910822012428081c90616156478d81df057e09e4264802f05d22c42039c07f08960084018809f00060a8c1e785e1068e115435f86250d72382c21681e50422358c1ef810700e6146c25e84f90a021cf407c89e880e701fc001809f079e00c405480d900421784225834703ca08446b183e3054a0f7c23f8d691c2e357c06d867900de35240398ce281b7115435c8e0b0d7e18942f081070dba036a083ca2316560d7c53840df9512368c27c85b08063008403f80d9013e112c00185e1068e284c15b8aa309fa1784128844904d6032c018851b01be055c29e853b1c7a1c4423a8a89093616340de818e81bf10441f883bd085a113c35c8e0b01b6037a07ccb871565037e5958b8714e100c622583f1077a1784208842d089e1ae4705847f03d62aec06d896104e600c474240db949a1c3455940ad8abe101a045c00301b501fe05680030116027c0b8807f0fea21cc3d4407f882210b41de84510d7618ac03f40d9813e377a056c0ad013e1fd206bc173045902b604584fd0153027c50940a783da099435880c6813f1794010408b804217943f1408183da04440fd860b018d0096088867a804300840128bcc80ef074c1bb40258822000c01082a3077a3d34012844f0d7618ac35c86a500ee0e9c4e3808101162bac0f683cd045615ac2ca809b1e322cd2045c021004a204c03b820b033502060108025157901de208800300420a8c1de8f4d004a113c35d862b157a1b9459a807709fa2baa03bc8bf14c628f2032c127037d009601280211799009603b800300420a8c0128081177a1aec34880650116166c505804915c2104478d83b509f21cf4571408b8dba21cc2cd89bf076a26f2032c00300420a8c5de86b91b82009406485c3077a3d34208842b1bbe01941338aa30bf63c044d0851b0446076c09384ed05b2) (q (ReplayFast.packedGroup 6 0xd2416e82c5084e111c06585130622102c1aa839708ea131c094819f90c6216c22a86bb0c5606160c2808f1361061642d80d3047e25f2001c44b0546000c0bdc5a101f905ae0f680da826723b423488da8237046c297852912ed046e4b3852712c9035679d8d2a818f18ac182830101aa08742fe4021804217b404e804f122e00842f28a5b14b21f2c3328a50813b013c039844b0127168407b404f8126013c3e580c714b2103435c8dc1079e027452d8431023621fc7a289e507e217ec2928a50823703b40bd409d8bca05ea027c17b018e024c2f280670bca0f3c02780ed079e11541f887530d761a7c31586b91b82090404e84130236166c78082190e722a4c6f28a8482372a5430b85b4813b222c20788810102215a027c11b009e1edc0b880ed0eea09f40e8823f0f9a1aec3158bb301a602743eb411b809e03b422a86b90d7637043158659023604cc2098f4713ee279c4f88f01043207fc069413391262244435888d03923c04440873d044208640f6816a82371ae435d8dc10c56046c7a389f713de27c414587388237224c445888d0b360ed4444404f848203b4027844704be032c1e7811b0fbe1edc3ba827d086208fc3e6845103da1aec0cf862b0cbe04ca08dc0cb088e046c015c0970055046e1e7804f0346046c218818513ed046e2098f4508a227dc4f389ef0d720ee43608dc10b2a046a0d1c0ed0ae622020bdc0930043112c52680fd0b42008453440c78bc217b406341338e721f5a063c0930f9e293453980c70546166c0bd89e90dca04ca0bdca5d0b360f3c2188f4511061b74099ca6d076a29aa063ca73079e10c43e7804f13d23d144418a5d10e6263a053c1c50e2502862168bb5140d024e05085e5018e024c0508a130412013c021842d014e0ef4076852d00ae10a42f0840d0d72382c55d8ab3026614a41f581dc82672aec0e38ab30a5207ac25e82f109f2005419440c7818e02842f28a12818f024c10480ed012602842f081c3014e10a44fd81e515760f3c20686b90d7e06347058625018e10b455980630a5205ec0d185ff03ba13e401f8167155e0bc41688d2e818f024c5ec8ab51566018c0fd40a1812604cc0fe83f1018e1fcc13e80a0818f07f41f8842d0896082c0638adb11460f3c0e38067081a104c35c86bb1c161a7c1b885170b0a16d456781cd1599031e12b80e3018e2282105c1fd07e2082c2f68abc8417095c2f68897018f104c063420981da1f8a099c0930412082c3f9827d04ae04cc1b6420b841628244518f411599082e2188c0f11323cfc4ff41c3838e070c5034209812607f607687e31566303c55e41fb8a5210bc1e186b90d7e197470586e3067606842ab84cf0c2505ee29481c50979027e04f87388127024c2f2817a83d7077434b8ba683bb018c19c41cd80c6068c29484a3067105ee049844b01fa0adc22580fd0bc2079403f817b039a0f3c4088529097a115427c86bf0e7a1b8c2ab84c903ba0f7c6b985dd0b71077610a87f4839b112c07e817b0bc2079403f842b0496112413580cb00c6073415183bd1e7200fc5c1847d07be358c1a3847306ae102c0cf83ad0729073622580fd02f617841e7807f00c6115435c8e0b0cba18fc10a837f085e00cc57f85290e35060e309833a82f71784215824b089209ac065807303062b840f6817b0dba067c6894183842a2b820a5c1831aa104be29781cc823f166c57241198b0a04ba063c3bb03d5024e08c80c70bda024c07688ed03ba239c2168073084e1e2c2f688ed081a1afc37186250d72382c32e81c7079e23742a280630a52068c2ff83390c7e068425e8557007e232443482f1005e047c27c84c905a206ac009814a83bb1e2c20686bf0c4a1ae4705865d06fe071c46e81fd00c614a419d85ff0d91024e06385ed04ae0774049827d0c8e1e22049c5ed079e303c46d809308a9077607680c7889601cc0ee88bf079e07ec59a85f3102609340b4850d0b0a0824596864307861aec35f89c70d3e189410781c104161c2c06383f0841f143420781a30bfe00fc58d8b83068202241b38324840714a459641dd889601cc0fd83cf03ba0a8c101880b0b36195a101c257181e2c9c2cd840f026d0776225807303f60774405840f04ae300c40441dd809e0f3c60782570862287459381530386103c1e18b5d0d721654570865d04c607b42b880a500b621b410b41a380c63ce208cc20300ce104c0d18c050826204c2f688410a5236dc35d862b0bda21041268413079e1ed410787c903ba0462107c1c5176612f413f88348347140c60784131b6e1aec34f824d0896068c2f6816903f628942c28b350b6a0fc20d1c3cf0a8a104c6db86bb0d3e1ae4705865d181e018c2818427085e032c225820f0346013c1f8837107be16142c58211067233cc17880e91a25084629485b516cd068e0318503085e29242858a3f0a521b0410d82190345083e60785910e7a0dc427c8a490a1614a425e420380ce104c101820f086217b440483cf1e8a2d7450e859b07e1083e2f68b2c8407080c1e782570862104c5488451041e10c42098a911e8a08ca107c5270d7228e46e086cb07e1080e4168203030a28ea101c3f106e216142c88b55011e0f2a0fdc24d03f500ae213802a83fb10c421788dc8057164439e83530056383a0fdc59102d217ca0f5c59b026d031e088824903f6) (ReplayFast.packedGroup 6 0x1aec34f8bd9156a103c1298449154605dc03485851bb602240298b8280bb037402e410d8bca04320bdc04f00b905de27c85130a12155428d847a8293032c2d1836f024e05dc37c853b029207c400d4179814a15c402d869882ef09a42d1817706dd05ce0018acb11423d0450341658972084a0a9c9f3143500d60a9803482c3166c575411b8236021c492415b825e080a0a7c5df15d505361308f288263105c2da412d886e3c92094c3b3035d048e065857e822f008452b410584921282081c52517f503a60b08124810f046c222403b807626d40b28674807735143768d7080531ae46e3873f0d7618ac209823f00522cfc0438dc7018a170c12c81030075038672c83250b920fea06dc0451985034e6948da507063662055c5250aa902a6292835c813b1e8479f8852812f07b4115403b857a1cfc01d81ce812710cc0cb407980f22cca048c12d0d09000e0018072811b115c29f40038896000c049407d837206d42598d3680f32c9c2928b3480d7045c35a4003800601ca015cd270716363a001c5a1034a000a014c23f0826034a00dc4d309ae11d2001c0730006112c0bd400384de01e4015800306fe0f3c00d809d00f203a40768225019600a4035805b048210b4133842708aa1ae40e18e0b00fa131411e823905e20bec19c851b036e04a40bc847480fb06b408b8737045901e600d809d044a032c014806b00f20a3404b8421000616441d8867306f60ecc1a684550d721a94216807d0f4e02444be407d80fa02cc0578c8680fb0e442d98d2080f30f3c04e822501da067a014c0e50037006c014802b8b220812014c09d04ce00a407583f700060dfc00d81d9111e02342d5844b04820bfc1ef83cf00f208dc0f781b5037638540948ded050a2a740fb81f900fa0014015407d86d61ddc5dc84db054a056c16981d1054201f2048c42d03923d14457407d9b1a0e2c6914079813a099c07583f707fe000c1bf888f011a16ac0658ec5047a01e40948a530506144c69b4079813a06e429f84b3123500ae20085c51bfa0b541a4402980360274001837f00f2076412081ed110a049c0dc86fb0531006e00d8241013a099c13780db0e7a27540b9401b80060dfc04e807d011a00ac04e826700fa03ac200808d0036000c1bf83cf08960f7c2d58da51a4e00a41c5829d1b1d01f600d824100f207b426882990b920c9400a80171bcd01e6001837f0155006e001837f013a099c225801b011a03ac1a48401005200ae0f68e89178a18840968ebe805309bc04e824104ce0a240988237020a13446fe401b80060f3c22a86bb0d3e09bc1bf83cf08960f7c12080ed015607b429a84d105321adc3d687710b0a09f42da4003800617b415880d10196111c04e800307e2006c03c802b0122179407683cf08aa1ae435d81c31c1618ac01480e504de01f40548e2d075e12d40d140a981ca06140e68e21123501f6072842f0196111c04e802b00b6109c03e821f03460a44763833b01c2146c17884f706463d3c331407d81520612014c0cb088e00ac22583e50766027400183f1003601e40488427048203b413380cb03260a940cc84550d721aec0e18e0b0c5610bc03e826f030a02a416582d705c6135c2698029036606b427b86ac8053016c0a28029001e0c8c1788337067212a414b86890caa048c68d80b3193502a601b814e80fb0fc4001801b01ca01e60658447013a099c04885e5048203b4225826f00f201f40e283cf013a02a46758455038605347168d8f06661bd46d0414d923638840a641c586a6197c2c8873d0626161a0a6c3cf19d611546c781c3066636846f7814c815304c411b810509a20f3c3138cd31ac6367c0b287a280fb111c065802b07c901e6137809d04ce02442f2824100f202a403e8037079e0b9c00a815b994e02e4683407d888e09bc133807d084e179406583a50536102c17d853f1e9e045c2af869a829b394471c40a983f602a203cc26700fa109c06583a1073a0e8c1cc82fb051201e401b82e909ae134c141847480f304c40fd82370a6a0ba200dc44b06920534001826f038a027413380910bca03b417f83f1054a06641e78455038607ac71782d305c207ec08b84d303fa01e400d81de80f31724284855f0a7e06ea00dc42f08aa1aec31586b91c1637040e2809d0006024421385e501da111c17f83f10196064c52981d109ee0bec7ac832f06520d3401f807904fa006c5cc8b951c19006e197801b0c1a1844732866b0b5a07740e5407980f2056a0fecd5d054234ba0fdcdbd1c8a06e20f5c00304820274048814d04de071413380a9022e00dc5dc41df99e233a45d58cdc83bb2cfc256878a82b7115435d81df03a20cbc0ad41d19afe366c5d58d3482b7056c7a081c9115d056e4378f57142d02a6098823702b6188429a8f4f051202a20e2c09d04ce053403e80030122109c07683f10196112c1d9839d05f60c441a4873d14a60b7416f819f025237220a6c44b0692066400185e507e20534076809d079e0244137864b08aa1aec3158185088e112c1a481c5039a0b240a7c117029d073622383ab075e0d54261891a838b087c71781a386a20eaa0a6c0ed013a0244225834903320ecc22a86bb0c560b7c16e842704de05340d984f70346294c094818483871aec3158af911522ecc507414d829a0616431818510b5068e27b83b30896)))) (q (q (ReplayFast.packedGroup 6 0x46a009c069005202ca000c24700021ca4009800f0a86051a009c2370d01003e1378261024e056c11b81b701ee1ca443a84bb0bba1c1448d85611bda14fc27284f1006e051400b800f002637f4020808682b71ca41154159836a05f40dc41538e4602f405b8cf6826f04dc0a98045116905561a588968293071c5364137808e012404e41018202134208fc51318190236046867c81b3137406c84e281c7047c053401b81c6006c59e4129883e03fa08fc11f150614a45a1411f8a4e149453e40e38036056c53940db84760aea053c0a70bde2c8a040c249010102ce40885ef037501f609e807c815f047c0b08b3a8143166c09686a91bc9027609b809d108603c4438409d826e21c404e85e910f9027604e887b0ee6199443b409d81ba03d42f88136811b155411085d6811705dc332805e810b02146dc80ce810f021c67d80b91929021e05980af1915013e712808c8083146c5b880410bde016c2f2804f0142021c3678196810f029c0a4805b01da0714071823f17d9013e027809d02aa07245d4819f01da04a41a380da809f1404043850100b61b3c0b480ed038a056421d808b02d901062f781b302e614040dd400184de032406580f708c601045e7823b045e000427c839a804f009c02741cb849a101c22180cb083e13bc27a8a9d0e7a15ea048c2610b4a0242034c0691575000e00181f4838b000c24541c380061ffa0dec0030fb506ee001883c8367000c41041af80062aaa0d4c00315d9069600188308347000c4b441a180062cc20cfc00312b506660018932832f000c4b9418d80061e720c3c003162d06160018a0482f7000c3f7417980062b420bbc00315b105ce00187c482d3000c4894159800628da0aac003146105260018a44828f000c4d44137800621e2097c003118904a600188d08237000c44f410d80061e1a07cc0030f61038e0018b5a8153000c41440a780062d32050c00316dd02760018b4e8127000c41f40878006291a041c003103501ce0018abe80d3000c2f78ad680cf0f641bc405f80062b2202ec5011291014e0de812914f203e2027c003157100f600189c2805f2c6c5888a6717622c3a014c0030079009e001880e804310d42948063014e1c1c2aa81a10aae055419d822708f2141c01686d50901006e097804e8007000c03485ed079e01740138069005200bc02984310826006c010844b1e8a114404e86b91b8227e425f805e80a710c420980a11e7e0f3c2cd80a913fd00be0348247004e10c402e841300420fc40ea80730a2e0ef42cd8de108a204dc01f8a2c805301a40298423004e10c402e8413004200bc3f88067079e1f8422881f30d7200a470587910196020c04e83530ae2111c20580870fd1020e2cd80a90fd1009e034805d0826008401787f3079e019c01381f3141101761e7801b00a601744508423005e228c21880210896115435c8dc1112a21640ec863d180e049c422872903721b0c041405380a610c404980e3078a1fac79f8a01077a0fc2071c093004200bc033806903e6104c029843108a21aec31586b91b82006c0718f4502e6280406a89fe81c71ee45d987ea81ab2eec39c409d82e23d1450140298042064c3f880290f71024e00d889b078a014c00d889b081e2284010889711320c1c05488450b2a2254442885880a700bc3f9801b00a6228c5678067078a115401386bb14121a7c1f883710b0a04c2041c4550d72382c6e080cb0862006c01080d106a6111c2b880a50816016c60382f101062182043c05b05e2020e292833880d3284c00dc01b005e2f64033401b8036000c04380930862006c0178067004201a400182530bda05a455a8ab307861af4551860504da010c05280831341024e0178003157a03b400d4087878a03b455a4069803603b402e405f93f2301c4bd401b8a9e017c043805f000600bc0338021126e2af456d8057031a282400d840c80bf017c001802f00ce1f8c1228bd080bf01a402f8087804200bc0338057079e11546ef86bf0dc6000c0c680210126241c49a892f12520724292808711e5024e35c8dc7134a2a9c31e89a280bf01a400187910fe21fac207805e80d3000c017806700421fcc49b8abd15b62b3c2198057031a0f0c504801b955a07244d586b91b8e10cc01780670042006c03440878aae076409381a8810716140ed81271e5e16542e084c91235006e2f6825d085207640938145028e081c0ac82710b4a139469b801b05b60b840db84eb08ad01a635f86e30d72371c010825d086600bc0ec8127028e081c2648d4117f9015e02b81d70a2e2dc202fc2bd0fd1013e538852514d50086027802080bb00bc5e64053805e104c20788e08043153c017805300ba0c6401080e300d20fc4029802f122a017c01780930139017e029802f124e01a41f8805d0a1624540c6807100be151404383cf1e72337c0b384bc80d3014c034802f077a115435c8dc1023617ea034c053005e000c49b405d805e2bcc029879f0f1e1e84243834480a7000c0108be1005e014c3ef87dd0faa121c7894053830e00bc420805307e21f241f6882c80a700bc1de80d5105900be2f080030bca01744958abb02f6112c08680fd0bca2acc21787e30896094c0eb818d13f610340e486b90d7e382c31289a100a62adc5ec8aa30ae202940bc805b07ca020c017814880a7179420686bf0dc6) (q (ReplayFast.packedGroup 6 0x51622f8000805f125401740ef88c20002058c4630001022e000846101620002041c4e9000100be07689a080030004017402789c6004c26d40018106022c00080268117037404540ed8bde03b40454079834217ac599880b164e178c59a815b00f2051458f4079834217ac2f1807904a203bc1b8851702c605842a2812303ee1fdc4df4161834217ac2f1807902ca05842318461017a36820b2c1a10bd62ccc4058b270bc601e4077837102c607e40918a6d00de2fda0b1c09902aa11b4238853f02c3118c6864145956a2c9c40581a10bc62cd45d88a6d02ae09442038ae2824336ac6c481191b45047e2e4811e81fb03ec0b284da81f7138c00984e481e3318463180f1172501ae0208806809b01043de402d8dee004c282401f8e6a358a009c491091a135426b8177003e04ec09e8e2102e6000c0b6802d0dea004a016c1770922135c00f8e21027a12340b6813b02e6000c26a802d02c21774009c04d0a9a1184009404d82d232b2016c177091e124426b801f1c4204f42d980fa803f135c235829f02ee123400f848f1b62124c09284911d6619042a38d5309aa135c0b68d93028600b416381451a5a05f200fc1770926124424784d509ae01ac00f8ded0ad217740c9804d02f6058c0bc814301fa058432084af024105e62d98d6c82c735ac0a180fa809b135c235829e803f01ac0bb84d71c5a124c0928491091a123c26b801f0c9e38cc07e8143009a356a00fc49109ae05140a1801f02f2326a00fcd33194a365400f84ab090105166a48d331abd01ae2498177024a124424784d509ae11ac23b81c102c6051414f8e610c82151c0c1818502c6398432286d30c82151c03582c71afa36542a683e100d2198c668406b9aaa15340358068830711ac14f8ded0ad217740c981831aae16cc6ac4185832601bc0ca4183858e36642d98d9682fb064c2b48dae82e705cc6ad417b9a9205e40a18c9a809b01347598d6b02c636c207ec1251d6603ea001c0031b02328c0898d7c800705ec00180fd1b1d05ee65280f7194d05b60b68d8482f3352c07e8d4c82d305a46c3417789ae13541954173993a03f46af416d9b2603f4655416981fa365207dcd97195e03f46c4405d921601744a8408b863e03ec0098083005e1794045819882b71994099411b83da0f340938299006e35046e4403d823600f2069c0d3135a032c01e811b0c62268208dc5eb02b5034e01e85eb023500ae069802b070a0e0469241619b16366407e8cb082bb22f40e3888282b727140e4897e821712dc08541598882197a0a3c4350db101062f7802e800300040204035847e00d2099c94d0bde068a08fc6af023d04762f1802e823727143d481c7131d000e15a800282330acc001411787a2000a08ac3bf0005044e1578002821b0ab400140fd8556000a07cc2a9000503de153800281e30ae400140d9899e000a067c9a515d500860108a52818f178c04140c19a16046c65e40b7817a23a205ac3c7000502c62318086806700cc00140a9912204cc428409381b2014a014c029017e16a2031c71d00c602c405d8c9280c7341c67c80b51911014e02982ef0005017e0a084e28053329c05b8c928043107c041400f8526000a000c0f70002008470e8029001e095c2f28176801f0334014811702ae09bc0a3800f0239000600085ed1c390006014805f030a011401082191c3a033400981c90bca05dc12c82570a4a03f40cc8117000205e42fd86fd0e0218ac312831b019d008670e85ed0052387400985e502ee017c21d8f030a4a1c0433086070dc6024c0e38063031200843688182812700a470e85e5019a03f4049819904be045c1378147110a049c00781588127033413b408d81de03b4013408785da289c0014083805200ba039c27b000500be013808701da06340bd81c30bca024c01781bd04ea03e2017c0870bca024c07680a90319000e0018187005e178c58d402f80062c440018aaf018220142e980731432020c3a9802e80e7000c0638b19100a149455780c100e603c411f804503921cf427c808c8107000c40280c7163219944a380cb0105031e00185eb030d030608680031626058458a834f086e056c4a380cb00e603c420b8805030e030c0478aaf02ba28642f586311632299c6fa8119068a045458780c10dfa031c089411986e2145c231811882bb000c0ad894700e603c4589818702c22c54557824d080e07b420b880502be3ccc31486a5025a026c4dc822b039605720b0c003030e1184001815b128e061c2f58b1902c2093458985d3021a15c4203846307922c442928da1036215120b0c003155d056e00180731721000e2f7800281e7011c46c408395ba18c455740738106000c03985eb1631020e079800280e7056c041807302b717bc2f18b1b01de20144a386651621020e0148082825f14045cf411b860a3412078c0f102362324097877d1092231c33288c0825f04bc2f888b2823704bc2f488b281e304bc07888b2821b2b742f781a881fb021c07bc029035d02a623480a8810f03dc07e85ed0bca021a000c0010ae1021e0e18087034a05ac0bd40878386024c0438013021a105c047815b0dfa0d140de817b044a05cc54f86a30235056e086808f0d3e05ec08dc10d082e032c212811b0b0a376c0b8857106ca06b4037411b83da091c14c4087887602a2020c19901da) (ReplayFast.packedGroup 6 0x5f40ae8016815305f405440338066005a01ac035002d03ce07980168337117400b4085810a005a00dc17d0035033e0678016832f277c00b407f82fa01fa03ac075002d05be0b78016832b2ec400b418d82fa0ff20c1cbc9002d05de326801682e3199400b407b80f6005a0b2c6f1002d00760be801c82c705f4379415f9d0e005a022c045002d0186030801682b305f46f7412b82fa37b2024c049002d011e0238016824305f459e411d82fa22ba087c17d15d103ee0be8b3281f305f44a840e982fa29c2034c17d00d1038e0be8a2281b705f445e40d582fa23b2062c17d03c902ce0e48016814f071c00b40a382fa1512041c17d014d01ae0be8017123201c42a2894b01623a1a018c0c90105008e0be8017014e071c534401782fa02cc05181731012149400b8171016203bc1e080e31a2a368200bc17d02ca05cc00b816300d602cc40480230f2602343bd812b0f7a031406d87e300621fd2062c17d002e01ac0b980230f2602343bd84190186028c21d82f30b8602cc1a683530bfa0fd440586fd0c660352011c17d02ca028c21d80b30a4a005c03582f301de05cc2e180c51e26008c37e87010136181c074829102420eac405834d1e4d028e0b9817b1025020e318802e80df0034374405182fa03ea020c28702d219a40af819b02b1005e0778041101205f40208051011a1dec08e881300de05c42cd80b31bca1bf4315869f002e202c5d981310c2e1ef200bc17d00de05c408e8183008202cc409859b1bca1bfc7008051078210dc29280a30136013402d80f9071a0a4400b87a9006e020a07cc3f3071205da051c17d023a0104059881300de05c42cd8de50dfe38041e08017086e02841c8880b0fc60d341438591021d024605880f880a305f4020811d102602cc3c9805100de05c4020811d0146204a037c183008201bc3c9811d1026202423487cf0f5209d43f1406f830601042b880a504c6032c3f1802180de09340f680911d8a047c0104017816205f40778041023a204c05988090a4a05f405980d9022e367400b8da0831302c40778d9c830705cc3fa417981de02c4669417788760cf42ea4167804a00ba026c263009905860be8dbc812705f4049415f830a183a0adc17d1a85052e0c2821e829305f426e413782fa219a097c17d138904960be81e8824306240cf411982fa138a08ac17d03cd044e0be866e821f060c1b941018492040203bc8bf087614942b28bb11dee211c441805b0226043c11088a50ae20a8c2fd86fd0cb205bc04e807710b9043e45f852508762ec40878882822722fc5d888830a4a10ec10c810f9e061c0442e86e3025e027403b88a4821b22dc0bd88bf0a4a05ec70586df025e02743038701117e3c4c5d888a5108e220c0658631112d042e2928d0c81c7166c07140ff816200a2056c24d015903de0588d9c807b00f43d440f1814a26b2075c0ef194d02d61a981890066045c06c80b5026a32ca074c2f30669038e1e08da481a305f459540c18d1e04c200fc003003d02de0588d62816b06241ba408b82c605cc07f81e8809704dc035804b0f7901f60b0832680e7033406e805f82e603d2026c17901d500ee0f18ca6805707a460081e6802f12cc013400381de01cc01d848d0182000c05881971c9e05cc03e400380e600ec05880ef005600b40018d95195a044c6d04003816201cc01d80ef0056000c2b3801109c614cc00b85cf0cf605ec06880e3022a0132015c073007612340608567016203bc016802709c6017c06884b9028600ac2e48e41000e06e40ca8201022a013452740738b92042c05880ef00e603c402940738982042c05880ef0016048408b884e809b02c4077803b091a159c29980c102be36942e48da30aee01340018017092e04941ac810e809b002c02f8d81024a01cc087403b816203bc01d80f6803f02c4077801f11d2013401dc00b0115007e05a80b708ce00b405880ef1b3e007c0538177001200ea05bc0b5016203bc00580f6807700ec0d040b580d602c40778033194d0136248800b002e00b405880ef194e363c66981251b42367c0b38485095201340c58eb702950136019804c80fb0524001837501ee00e40a1810d0282004c003800502b60d5407480b5016e03042b383af00fa2e0c07a407d800603dc0a1810d00260394073862700fa02f408c8d0481d300140748567014e072450d86d71561056e001800501ee00e40a181410026056c0c680c101d303a40d0c18b143506360ad8003000a001c07b8039002602dc060c56709c902de05b80c08293052403540f19c5a068414e8353031a03c20d0ce4f051e002c235829f010d05260018375101602d603980b51b0103e608a800f1b1d03de07b80f8821b06846b140f7821a03dc6c141299446011445e4119829204a207bc0f71b21043607c810d023235f2078c18301e2150209ac18d004e03ec09a41a19abe03dc6ad4129966601cc05340f99b02363c07c8d9c800304a4000419f8c0600020acc1590001019e0338000833329d40004197834e00020c9ce8d00010636220800083130f4c000418787b200020c2c3d70001060e20d800082fb17ac000417b8bc600020bcc443000105de2f8800082e717bc000416d8bd200020b4c33f0001059622c800082c7107c0004161883a0002027c001083a12cc027415b8f0a0002025c04b0ef5))) (q (q (ReplayFast.packedGroup 6 0x246449c811f0b4a23d41e6892a800700bc4a980f91296028449c802f01f2026c47a892b012e01aa000c00d0002003c15183c1000a05e4001800b018e00fc0328045007e000c0058169001e000415180250c72006450f8a25011e004404d8a0b009a2fa427980070216287200cc00b00020a8c1b8801900f10036005800300020a8c1e08025001a2ad4013803f008a27ec0bd83710033161400c80c0801b05a4151818702f62af4559859b0a4a36940b18da08017000415183c1019a006c005800105460f0403c808f003e008c023817d0c5a1a8409885bb02f203dc00681451a11008e01780010546002c03c802512922ac4065817b00462c9200fc0010546002c03c802502f618e4065801f164a2ac4011c4370022026c56f804d17d218c402d815114d2008c1f7401f801e000c171800b00020a8c1e08047003e05e2005c00b004f003c00082a3078200140bc400b808e2ac400780070b22000c007800b00cd007e00082a3078201e4006808f003b02c4683401b80b2009c0bc401986e2161428b800302d2087410c80010546030c032807d00f20bc420b808f16a6051c596400f8162003a009c5ab015e03bc6d240118b3610dc78c809f1c020864791400f819a03d4001800105460f0400780ef00ea00447a5400f81ca03bc014400380020a8c1e0803301d6009400082a30782036400180cd000205ec15183c101ea00e409e846700a200b4007801b029a004c00280af008a333a007cd69028a35ca001c0cd000205ec01282a30782000c07a8039027a119c028802d1c5a029c059801314d6006c00780911b29004e133814d1be2282a001c039000a036423381410006067c0c5802680030094000811701b2000400c8013000a045c716801e803300040204009805e034c47a4001819a03d400081850032034c078803b0011006606680f5002600040c2801901ca029401b80b1019a01ec0cb8aa300b204042de80bf0b9232ba00cc0370013061407f4001830a0004004814b0116050c07f40098032000406680b101ea06140bd8e391cfe172c2e4800905360b92004c57911d6169c1318005027200241068237031e00dc0924019800206140588063002a014a000c185019a00640588001003a021c6b78e38803b017c07280e7014a002401b818502f6049408a825105ca055c0c68e07003a06fa000c1850162004c00c80cd00be0294072803500023adc073817b007a0584015403d8026061400c80b1019a017c0528035099205ec0e0802503a6028c0a78ae10036040c5318cd6806b07040138a0b047e0212013c0cd009500660588013019a01640c0817b02fe06640c2805f0196029407381751db20b042c78011000a024c0e980a3003606aa009c0270026006401a803702b500d60098019030a009c01a8037007a00ee0038152806b004c00c80cd00be029401b89ac8033009c0098055019a05a402f8185004a00d41e4804f00c2006400680bf0075018664e81e10176039467f800d00f5013e0598a1e8033009c0098055019a05a402f818502f6056c062802901ca01dc09f813b09a60a2400c8193009e02642848bff0a9501560378064806b004c07580cd02d2017c0c2802901720394683800d00e9004e08b803301d600bc0128055001200e40058013000e001408b803504022a8c49580a501f9015608b80d9004900d62e480d907f20c940a28134804f00941b88035022e00cc06c80b501d604640138143000e041423840358512145c02a8192804b00d40bd812100c203ec097806d0dfe18b451e803f00d20094068861d01d101b6017806101f604bc01a80f9082e1a84034806d0546043c08880cb04a2098c0f680a50dd602b42df810680db0204087403582f6048403080fb019a04a451e812f0c521a9432e8dc1082e043c03481ed006a0a8c09686cb013608ac0744035805e03e413185c301c60d942b880a5024e016c074807f04ae067401a4065850e05a40c380e080c303bc03080690b2219ca030c06901061cf42c8824d09f2018404481650c5e1a4c07980d080c33c34087402f81ba00bc066805e8083045c01980ea805f01040b6802f17210106017804101b600bc03980dd008202a403080d5023a0c742ca86cf0a36302409b4041805e01cc0b88173117d00be0bd8073005e05c408e80ed00e6018418e85950d9e146c0b8801b04c204bc093806d03220192017c0ed024200bc51280bd012a0104592409580e601840cd80490c4605dc32c8221043205ba020c0ed00e600bc030806d008101c60198149194d01b606e806c808302f406480b101de338c6758125022e0f041e4804300822cd2017c0ed024201cc06e802f164a015c05880710146057c539402f81da04840398061087a03741668a730062055c01780cf0c6e18ec34886071dee271c28d816703a604447c0803f080608c427c85c91d823c6c04a84151669052606c84671ac503ae05880ea81b303640c4408b81160522039c17300e622dc57089bd10e62aca0cfc11702f102f609080b3144902460a2816901220a8a042ccd3017e02f4042409186fe0a74048407782d20a24029401780ee005a086c10d002d05f65cd8016816b005c0be80b4811705f4045412982fa04a400b413582fa04d2015c17d005503f60be80fc804f05f4013404f82fa013a02ec17d00b9034e069801682bb) (ReplayFast.packedGroup 3 0x36c45b810d002d0016017892b011a026400088b902aa0f24077801c8007000c00080f501de036c45c83c9001202dc07780b10006000406d88b9079203d4004807100160424003826303da0014089400780022292002c0f517d2093405880ef021205ec002811b018a001c06b400b8002000c44b4009838205740598009013a145c1b8812301be15f43858592800f00540038f4a800b098c05280210ae1000e046802f02f604cc1e48003008624e40bd8005005e01ac07c4005805e00140bd895301f2252c2928057121602cc07780b1016e3684092812b02b221cc2c94005805e05ec4a980f9129610ec54484f90306)) (q (ReplayFast.packedGroup 2 0x160178001108e000c00282c3125500160bd802f05460f0400088470006001436e80b100250016017892a80070014046802f01f2000c4a48133082a05ec4a980071216017402480b3129602ac3388f1a800f00bc001800502f6001c48c80311271001e017894912a606544a540058002000c45a8005018e) (ReplayFast.packedGroup 0 0x5cc00280030002023444b816b1149))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24591 : (runProg 6 (evenMask 217) (s24591,get4 s24591 0) p24591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  intro h12 h28 h40 h60 h64 h66 h72 h76 h80 h103 h124 h126 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s24591 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4845 u27 27) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1357 u92 92),(R Z5436 u26 26),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6262 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3328⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z5103 u27 27),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1735 u2 2),Z5555,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u49 Z2527 49),Z6724,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5204 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1930,(R (R Z5686 u27 27) u103 103),Z1930,Z1930⟩,⟨Z2750,Z7231,Z2750,Z2750⟩,Z3884⟩,⟨⟨Z1137,(R Z5317 u20 20),Z1137,Z1137⟩,⟨Z2197,Z5962,Z2197,Z2197⟩,⟨(R u113 Z2939 113),(R Z7741 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4760 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4871 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1474 29),(R Z5458 u32 32),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z6414,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3385⟩,⟨⟨(R u12 Z517 12),(R Z5123 u26 26),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5583,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u49 Z2577 49),Z6825,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3710⟩,⟨⟨(R (R Z958 u20 20) u27 27),Z5229,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1971,(R Z5719 u32 32),Z1971,Z1971⟩,⟨Z2792,Z7340,Z2792,Z2792⟩,Z4185⟩,⟨⟨Z1171,(R (R (R Z5341 u20 20) u26 26) u32 32),Z1171,Z1171⟩,⟨Z2224,Z6018,Z2224,Z2224⟩,⟨Z3043,(R Z7799 u40 40),Z3043,Z3043⟩,(R Z4783 u72 72)⟩⟩,⟨⟨⟨Z249,(R Z4900 u72 72),Z249,Z249⟩,⟨(R u93 Z1527 93),Z5495,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R Z6538 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3488⟩,⟨⟨Z618,(R Z5149 u103 103),Z618,Z618⟩,⟨Z1847,(R (R Z5617 u26 26) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6952,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3762⟩,⟨⟨Z1031,(R Z5253 u27 27),Z1031,Z1031⟩,⟨Z2068,(R Z5792 u103 103),Z2068,Z2068⟩,⟨Z2835,(R Z7543 u40 40),Z2835,Z2835⟩,(R (R Z4427 u26 26) u32 32)⟩,⟨⟨Z1201,(R (R Z5367 u20 20) u32 32),Z1201,Z1201⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6090,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R (R u60 Z3073 60) u64 64),(R Z4804 u72 72)⟩⟩,⟨⟨⟨Z309,(R (R Z5080 u20 20) u103 103),Z309,Z309⟩,⟨(R u93 Z1590 93),(R Z5526 u27 27),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6602 u40 40),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3540⟩,⟨⟨(R Z747 u16 16),Z5177,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1863,(R (R (R Z5655 u27 27) u32 32) u103 103),Z1863,Z1863⟩,⟨(R Z2678 u124 124),(R Z7099 u40 40),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3827⟩,⟨⟨Z1107,(R Z5286 u103 103),Z1107,Z1107⟩,⟨Z2157,Z5838,Z2157,Z2157⟩,⟨(R u128 Z2871 128),Z7653,(R u128 Z2871 128),(R u128 Z2871 128)⟩,(R Z4627 u103 103)⟩,⟨⟨Z1242,(R Z5411 u20 20),Z1242,Z1242⟩,⟨(R (R Z2292 u76 76) u124 124),Z6170,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u128 (R u126 Z3292 126) 128),(R (R (R Z4826 u26 26) u27 27) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R (R Z4851 u32 32) u72 72) u103 103),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1402,(R Z5442 u26 26),Z1402,Z1402⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3337⟩,⟨⟨Z459,(R Z5107 u103 103),Z459,Z459⟩,⟨(R u66 Z1751 66),(R Z5561 u103 103),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u49 Z2531 49),(R Z6756 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3651⟩,⟨⟨(R (R (R Z904 u2 2) u20 20) u26 26),(R Z5210 u27 27),(R (R (R Z904 u2 2) u20 20) u26 26),(R (R (R Z904 u2 2) u20 20) u26 26)⟩,⟨(R Z1946 u40 40),(R Z5698 u27 27),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u126 Z2768 126),(R Z7266 u40 40),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(R Z4009 u72 72)⟩,⟨⟨Z1143,(R Z5326 u20 20),Z1143,Z1143⟩,⟨Z2204,Z5982,Z2204,Z2204⟩,⟨(R u126 Z2978 126),(R Z7745 u40 40),(R u126 Z2978 126),(R u126 Z2978 126)⟩,(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4878 u72 72) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1483 29),Z5466,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2364 109),Z6430,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3451⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R (R Z5130 u27 27) u103 103),(R (R (R Z560 u67 67) u73 73) u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨Z1821,(R (R Z5592 u26 26) u27 27),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R Z6857 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3722⟩,⟨⟨Z969,(R (R Z5235 u26 26) u27 27),Z969,Z969⟩,⟨Z1975,(R (R Z5726 u32 32) u103 103),Z1975,Z1975⟩,⟨Z2797,(R Z7375 u40 40),Z2797,Z2797⟩,Z4219⟩,⟨⟨Z1181,(R (R Z5347 u20 20) u26 26),Z1181,Z1181⟩,⟨Z2236,Z6038,Z2236,Z2236⟩,⟨(R Z3047 u124 124),(R Z7804 u40 40),(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R (R (R Z4788 u20 20) u32 32) u72 72)⟩⟩,⟨⟨⟨Z263,Z5063,Z263,Z263⟩,⟨(R u93 Z1531 93),Z5505,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),Z6546,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5156,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1851,(R (R Z5627 u26 26) u103 103),Z1851,Z1851⟩,⟨Z2628,Z6977,Z2628,Z2628⟩,Z3773⟩,⟨⟨Z1038,(R Z5259 u32 32),Z1038,Z1038⟩,⟨(R (R Z2081 u72 72) u103 103),Z5803,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2840,(R Z7570 u40 40),Z2840,Z2840⟩,(R (R Z4471 u27 27) u32 32)⟩,⟨⟨Z1217,(R (R Z5374 u20 20) u103 103),Z1217,Z1217⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6114,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,(R u128 (R u126 Z3195 126) 128),(R Z4812 u72 72)⟩⟩,⟨⟨⟨Z323,(R Z5087 u20 20),Z323,Z323⟩,⟨(R u93 Z1594 93),(R Z5533 u32 32),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),(R Z6622 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3546⟩,⟨⟨(R u80 Z759 80),Z5183,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1867,(R (R Z5659 u27 27) u32 32),Z1867,Z1867⟩,⟨(R u49 Z2687 49),Z7130,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3832⟩,⟨⟨Z1116,Z5293,Z1116,Z1116⟩,⟨Z2166,Z5853,Z2166,Z2166⟩,⟨Z2878,(R Z7663 u40 40),Z2878,Z2878⟩,Z4671⟩,⟨⟨(R Z1253 u72 72),(R Z5420 u32 32),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u45 Z2298 45),Z6198,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 Z3300 128),(R (R (R Z4830 u26 26) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R Z4855 u32 32) u72 72),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R Z1409 u92 92),(R Z5448 u27 27),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2331 45),Z6374,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3353⟩,⟨⟨(R u66 Z502 66),Z5111,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1765,Z5567,Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6770,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩,⟨⟨Z920,Z5216,Z920,Z920⟩,⟨Z1953,(R (R Z5709 u32 32) u103 103),Z1953,Z1953⟩,⟨Z2776,Z7311,Z2776,Z2776⟩,(R Z4031 u72 72)⟩,⟨⟨Z1147,(R Z5330 u20 20),Z1147,Z1147⟩,⟨Z2212,Z5994,Z2212,Z2212⟩,⟨(R u126 Z2991 126),(R Z7770 u40 40),(R u126 Z2991 126),(R u126 Z2991 126)⟩,(R (R Z4771 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4884 u72 72),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u93 Z1489 93),Z5476,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z6458,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3456⟩,⟨⟨(R u12 Z569 12),(R Z5137 u27 27),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1828,(R (R Z5599 u26 26) u32 32),Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R Z6861 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3737⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z5241 u26 26),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1994,(R Z5733 u32 32),Z1994,Z1994⟩,⟨Z2809,(R Z7523 u40 40),Z2809,Z2809⟩,Z4235⟩,⟨⟨Z1190,(R (R Z5356 u20 20) u27 27),Z1190,Z1190⟩,⟨Z2240,Z6054,Z2240,Z2240⟩,⟨(R u60 Z3054 60),(R Z7809 u40 40),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R (R Z4794 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5069,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5513 u26 26) u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6570 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3501⟩,⟨⟨(R Z693 u16 16),Z5160,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1855,(R Z5638 u26 26),Z1855,Z1855⟩,⟨(R Z2651 u20 20),(R Z7001 u40 40),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3800⟩,⟨⟨Z1042,(R Z5264 u32 32),Z1042,Z1042⟩,⟨(R u45 Z2090 45),Z5813,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2853,(R Z7605 u40 40),Z2853,Z2853⟩,(R Z4519 u32 32)⟩,⟨⟨(R (R Z1227 u20 20) u32 32),(R (R Z5390 u20 20) u103 103),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6134,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R u126 (R Z3209 u125 125) 126),(R Z4816 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R Z5091 u32 32),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5538 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6654,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩,⟨⟨(R u80 Z813 80),(R Z5194 u20 20),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1871,(R Z5674 u27 27),Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z7153,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩,⟨⟨Z1121,Z5302,Z1121,Z1121⟩,⟨Z2178,Z5875,Z2178,Z2178⟩,⟨Z2885,Z7668,Z2885,Z2885⟩,(R (R Z4752 u20 20) u72 72)⟩,⟨⟨(R u93 Z1293 93),Z5425,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2303 45),Z6214,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 Z3310 128),(R (R Z4834 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z4861 u72 72),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u29 Z1468 29),(R Z5454 u32 32),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z6390,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3363⟩,⟨⟨(R (R Z508 u73 73) u76 76),(R (R Z5119 u26 26) u103 103),(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨Z1791,Z5573,Z1791,Z1791⟩,⟨(R u113 Z2555 113),Z6809,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩,⟨⟨(R u66 Z926 66),(R Z5224 u32 32),(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1964,(R Z5713 u32 32),Z1964,Z1964⟩,⟨Z2783,Z7323,Z2783,Z2783⟩,(R Z4147 u32 32)⟩,⟨⟨Z1158,(R Z5335 u20 20),Z1158,Z1158⟩,⟨Z2219,Z6003,Z2219,Z2219⟩,⟨(R u60 Z3002 60),(R Z7774 u40 40),(R u60 Z3002 60),(R u60 Z3002 60)⟩,(R (R Z4776 u72 72) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u76 76),(R Z4890 u72 72),(R (R (R Z192 u67 67) u72 72) u76 76),(R (R (R Z192 u67 67) u72 72) u76 76)⟩,⟨(R u93 Z1494 93),(R Z5484 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),Z6474,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3463⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5141 u32 32),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1838,(R (R Z5603 u26 26) u32 32),Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z6894,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩,⟨⟨Z1021,(R (R Z5247 u27 27) u32 32),Z1021,Z1021⟩,⟨(R Z2001 u40 40),(R Z5739 u32 32),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2820,(R Z7539 u40 40),Z2820,Z2820⟩,Z4333⟩,⟨⟨Z1197,(R (R Z5363 u20 20) u32 32),Z1197,Z1197⟩,⟨(R u12 Z2246 12),Z6074,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u60 (R u28 Z3062 28) 60),(R (R Z4800 u26 26) u72 72)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5075 u20 20) u26 26),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u29 Z1569 29),(R Z5517 u26 26),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6582,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3528⟩,⟨⟨(R u80 Z712 80),(R Z5167 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1859,(R Z5646 u26 26),Z1859,Z1859⟩,⟨Z2673,Z7017,Z2673,Z2673⟩,Z3823⟩,⟨⟨(R u93 Z1077 93),Z5279,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2136,(R Z5827 u103 103),Z2136,Z2136⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7610 u40 40),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,(R Z4535 u32 32)⟩,⟨⟨Z1232,(R Z5403 u20 20),Z1232,Z1232⟩,⟨Z2279,Z6150,Z2279,Z2279⟩,(R Z3234 u64 64),(R Z4820 u72 72)⟩⟩,⟨⟨⟨Z359,Z5097,Z359,Z359⟩,⟨Z1712,Z5547,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6682,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3635⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z5199 u20 20),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1894,(R (R Z5680 u27 27) u103 103),Z1894,Z1894⟩,⟨Z2734,(R Z7180 u40 40),Z2734,Z2734⟩,Z3880⟩,⟨⟨Z1127,(R Z5313 u20 20),Z1127,Z1127⟩,⟨Z2186,Z5907,Z2186,Z2186⟩,⟨(R u113 Z2921 113),Z7674,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4756 u27 27) u72 72)⟩,⟨⟨Z1343,(R (R Z5431 u26 26) u27 27),Z1343,Z1343⟩,⟨(R u109 Z2314 109),Z6242,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3319,(R (R Z4840 u27 27) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4848 u27 27) u72 72),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1358,(R Z5437 u26 26),Z1358,Z1358⟩,⟨(R u109 Z2321 109),Z6266,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3331⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z5104 u32 32),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1736 u2 2),Z5558,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u49 Z2528 49),(R Z6740 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5207 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1931,(R Z5688 u27 27),Z1931,Z1931⟩,⟨(R Z2756 u62 62),Z7236,(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3885⟩,⟨⟨Z1139,(R Z5318 u20 20),Z1139,Z1139⟩,⟨Z2198,Z5966,Z2198,Z2198⟩,⟨(R Z2942 u125 125),(R Z7742 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩,(R Z4761 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4872 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1475 29),(R Z5460 u32 32),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6418 u40 40),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3393⟩,⟨⟨(R u12 Z519 12),(R Z5126 u26 26),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z5587 u26 26) u27 27) u32 32),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u49 Z2578 49),(R Z6840 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3715⟩,⟨⟨(R Z959 u20 20),Z5230,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1972,(R Z5721 u32 32),Z1972,Z1972⟩,⟨Z2794,Z7355,Z2794,Z2794⟩,Z4187⟩,⟨⟨Z1172,(R (R (R Z5344 u20 20) u26 26) u103 103),Z1172,Z1172⟩,⟨Z2225,Z6022,Z2225,Z2225⟩,⟨Z3044,(R Z7800 u40 40),Z3044,Z3044⟩,(R (R Z4784 u20 20) u72 72)⟩⟩,⟨⟨⟨Z256,Z5058,Z256,Z256⟩,⟨(R u93 Z1528 93),Z5498,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),Z6541,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3489⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5150,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1848,(R Z5619 u26 26),Z1848,Z1848⟩,⟨(R u113 Z2616 113),(R Z6974 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3763⟩,⟨⟨Z1034,(R Z5254 u27 27),Z1034,Z1034⟩,⟨(R Z2077 u103 103),(R Z5795 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2836 u103 103),(R Z7544 u40 40),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4437 u26 26) u103 103)⟩,⟨⟨Z1204,(R (R Z5368 u20 20) u32 32),Z1204,Z1204⟩,⟨(R u60 Z2254 60),Z6094,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4806 u72 72)⟩⟩,⟨⟨⟨Z310,(R Z5081 u20 20),Z310,Z310⟩,⟨(R u93 Z1591 93),(R Z5527 u27 27),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6606 u40 40),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3542⟩,⟨⟨(R Z748 u16 16),Z5178,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1864,(R (R Z5656 u27 27) u32 32),Z1864,Z1864⟩,⟨(R Z2679 u124 124),(R Z7110 u40 40),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3829⟩,⟨⟨Z1108,(R Z5287 u103 103),Z1108,Z1108⟩,⟨Z2158,Z5843,Z2158,Z2158⟩,⟨Z2872,(R Z7660 u40 40),Z2872,Z2872⟩,(R Z4631 u103 103)⟩,⟨⟨(R Z1250 u72 72),(R Z5414 u20 20),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6178,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u128 (R u126 Z3293 126) 128),(R (R (R Z4827 u26 26) u32 32) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z4852 u32 32) u72 72),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1406,(R (R Z5443 u27 27) u32 32),Z1406,Z1406⟩,⟨(R (R u109 Z2328 109) u125 125),Z6354,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3339⟩,⟨⟨(R u12 Z460 12),Z5108,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u66 Z1753 66),(R Z5562 u103 103),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u49 Z2532 49),Z6759,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3654⟩,⟨⟨(R (R Z906 u2 2) u20 20),(R Z5211 u32 32),(R (R Z906 u2 2) u20 20),(R (R Z906 u2 2) u20 20)⟩,⟨(R Z1947 u40 40),(R Z5701 u27 27),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u126 Z2769 126),(R Z7267 u40 40),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R Z4011 u72 72)⟩,⟨⟨Z1144,(R (R Z5327 u20 20) u26 26),Z1144,Z1144⟩,⟨Z2209,Z5989,Z2209,Z2209⟩,⟨(R u126 Z2979 126),(R Z7746 u40 40),(R u126 Z2979 126),(R u126 Z2979 126)⟩,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4879 u72 72) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1485 93),(R Z5473 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6434,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3452⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R Z5132 u27 27),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨Z1822,(R (R Z5593 u26 26) u27 27),Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R Z6858 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3724⟩,⟨⟨Z971,(R (R Z5236 u26 26) u32 32),Z971,Z971⟩,⟨Z1976,(R (R Z5728 u32 32) u103 103),Z1976,Z1976⟩,⟨Z2804,(R Z7493 u40 40),Z2804,Z2804⟩,(R Z4223 u103 103)⟩,⟨⟨Z1184,(R (R Z5351 u20 20) u26 26),Z1184,Z1184⟩,⟨Z2237,Z6046,Z2237,Z2237⟩,⟨(R Z3048 u124 124),(R Z7805 u40 40),(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R (R Z4790 u20 20) u72 72)⟩⟩,⟨⟨⟨Z267,Z5064,Z267,Z267⟩,⟨(R u93 Z1532 93),(R (R Z5509 u26 26) u27 27),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6550,Z2435,Z2435⟩,Z3496⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5157 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1852,(R (R Z5628 u26 26) u103 103),Z1852,Z1852⟩,⟨(R u60 Z2633 60),Z6978,(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3793⟩,⟨⟨(R Z1039 u92 92),(R (R Z5260 u32 32) u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2082 u72 72),Z5806,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2841,(R Z7589 u40 40),Z2841,Z2841⟩,(R (R Z4483 u27 27) u103 103)⟩,⟨⟨(R (R Z1222 u20 20) u32 32),(R Z5378 u20 20),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨(R u60 Z2259 60),Z6118,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u128 (R u126 Z3197 126) 128),(R (R Z4813 u26 26) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z5088,(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨(R u93 Z1595 93),(R (R Z5534 u32 32) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z6630,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3547⟩,⟨⟨Z776,Z5186,Z776,Z776⟩,⟨Z1868,(R (R Z5662 u27 27) u32 32),Z1868,Z1868⟩,⟨(R u113 Z2708 113),(R Z7145 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3847⟩,⟨⟨Z1117,Z5297,Z1117,Z1117⟩,⟨Z2175,Z5856,Z2175,Z2175⟩,⟨Z2879,(R Z7664 u40 40),Z2879,Z2879⟩,Z4691⟩,⟨⟨Z1254,Z5422,Z1254,Z1254⟩,⟨(R u45 Z2299 45),(R Z6202 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 (R u126 Z3304 126) 128),(R (R Z4831 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z4858 u32 32) u72 72),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R Z1410 u92 92),(R Z5449 u27 27),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2333 45),Z6378,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3357⟩,⟨⟨(R u66 Z503 66),Z5114,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1770,Z5568,Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R Z6771 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩,⟨⟨(R u66 Z921 66),Z5217,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1956,(R Z5710 u32 32),Z1956,Z1956⟩,⟨(R u126 Z2777 126),(R Z7312 u40 40),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(R Z4035 u72 72)⟩,⟨⟨Z1148,(R Z5331 u20 20),Z1148,Z1148⟩,⟨Z2214,(R Z5998 u40 40),Z2214,Z2214⟩,⟨(R Z2996 u124 124),(R Z7771 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R (R Z4773 u32 32) u72 72)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4885 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1490 93),Z5477,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R Z6462 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3458⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5138 u32 32),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1832,(R (R (R Z5600 u26 26) u32 32) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6863,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3738⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z5242 u26 26),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1996,(R Z5734 u32 32),Z1996,Z1996⟩,⟨Z2810,(R Z7531 u40 40),Z2810,Z2810⟩,Z4239⟩,⟨⟨Z1193,(R (R Z5357 u20 20) u27 27),Z1193,Z1193⟩,⟨Z2242,Z6062,Z2242,Z2242⟩,⟨(R u60 (R u28 Z3056 28) 60),(R Z7812 u40 40),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩,(R (R Z4795 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5072,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5514 u26 26),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6573,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3505⟩,⟨⟨(R Z694 u16 16),Z5161,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1856,(R Z5639 u26 26),Z1856,Z1856⟩,⟨Z2664,(R Z7009 u40 40),Z2664,Z2664⟩,Z3813⟩,⟨⟨(R u29 Z1044 29),(R Z5267 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2110 109),(R Z5818 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7607 u40 40),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,(R (R Z4523 u32 32) u103 103)⟩,⟨⟨Z1228,(R (R Z5396 u20 20) u103 103),Z1228,Z1228⟩,⟨Z2269,(R Z6138 u40 40),Z2269,Z2269⟩,Z3211,(R Z4817 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z5092,(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5541 u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩,⟨⟨(R u80 Z819 80),(R (R Z5195 u20 20) u26 26),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u45 Z1873 45),(R Z5675 u27 27),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2720 113),Z7154,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3866⟩,⟨⟨Z1122,Z5303,Z1122,Z1122⟩,⟨Z2183,Z5879,Z2183,Z2183⟩,⟨(R u128 Z2886 128),Z7669,(R u128 Z2886 128),(R u128 Z2886 128)⟩,(R Z4753 u72 72)⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5426,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u45 Z2306 45),Z6218,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 (R Z3315 u124 124) 128),(R (R Z4837 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4863 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1470 29),(R Z5455 u32 32),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),Z6394,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3372⟩,⟨⟨Z512,(R Z5120 u26 26),Z512,Z512⟩,⟨Z1799,Z5576,Z1799,Z1799⟩,⟨(R u113 Z2557 113),(R Z6810 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3688⟩,⟨⟨Z927,Z5225,Z927,Z927⟩,⟨Z1966,(R Z5716 u32 32),Z1966,Z1966⟩,⟨Z2787,(R Z7324 u40 40),Z2787,Z2787⟩,(R Z4159 u103 103)⟩,⟨⟨Z1167,(R Z5336 u20 20),Z1167,Z1167⟩,⟨Z2220,Z6006,Z2220,Z2220⟩,⟨(R u60 Z3005 60),Z7777,(R u60 Z3005 60),(R u60 Z3005 60)⟩,(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4893 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1496 93),(R Z5487 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2396 45),Z6478,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3464⟩,⟨⟨(R u12 Z580 12),(R Z5142 u32 32),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1840 u40 40),(R (R Z5604 u26 26) u32 32),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2612 113),Z6905,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3759⟩,⟨⟨Z1022,(R Z5249 u27 27),Z1022,Z1022⟩,⟨(R Z2002 u40 40),(R Z5742 u32 32),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2828,(R Z7540 u40 40),Z2828,Z2828⟩,(R Z4391 u103 103)⟩,⟨⟨Z1198,(R (R Z5364 u20 20) u32 32),Z1198,Z1198⟩,⟨(R u60 Z2248 60),Z6078,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 (R u28 Z3067 28) 60),(R (R Z4801 u27 27) u72 72)⟩⟩,⟨⟨⟨Z300,(R (R Z5076 u20 20) u27 27),Z300,Z300⟩,⟨(R u93 Z1580 93),(R Z5520 u26 26),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2474 80),Z6586,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3531⟩,⟨⟨Z722,(R Z5168 u103 103),Z722,Z722⟩,⟨Z1860,(R Z5649 u26 26),Z1860,Z1860⟩,⟨(R Z2675 u124 124),(R Z7087 u40 40),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3824⟩,⟨⟨(R u93 Z1083 93),Z5280,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2150,(R Z5828 u103 103),Z2150,Z2150⟩,⟨Z2867,(R Z7644 u40 40),Z2867,Z2867⟩,(R Z4539 u32 32)⟩,⟨⟨Z1234,(R Z5404 u20 20),Z1234,Z1234⟩,⟨(R Z2289 u124 124),Z6154,(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R Z3235 u64 64),(R Z4821 u72 72)⟩⟩,⟨⟨⟨Z365,Z5098,Z365,Z365⟩,⟨Z1723,Z5550,Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z6690,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3637⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5200 u20 20) u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u109 Z1905 109),(R (R Z5681 u27 27) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2744,Z7183,Z2744,Z2744⟩,Z3881⟩,⟨⟨Z1128,(R (R Z5314 u20 20) u26 26),Z1128,Z1128⟩,⟨Z2187,Z5939,Z2187,Z2187⟩,⟨(R u113 Z2927 113),Z7676,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4757 u32 32) u72 72)⟩,⟨⟨(R Z1354 u92 92),(R (R Z5432 u26 26) u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),Z6246,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320,(R (R (R Z4841 u27 27) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z4849 u32 32) u72 72),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R Z1359 u92 92),(R Z5438 u26 26),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2322 109),Z6270,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3333⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5105,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1737 u2 2),(R Z5559 u103 103),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u49 Z2529 49),Z6741,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5208,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,(R Z5694 u27 27),Z1943,Z1943⟩,⟨Z2757,(R Z7249 u40 40),Z2757,Z2757⟩,(R Z3991 u72 72)⟩,⟨⟨Z1140,(R Z5320 u20 20),Z1140,Z1140⟩,⟨Z2199,Z5974,Z2199,Z2199⟩,⟨Z2946,(R Z7743 u40 40),Z2946,Z2946⟩,(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4875 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1476 29),(R Z5463 u32 32),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),Z6422,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3395⟩,⟨⟨Z557,(R (R Z5127 u27 27) u32 32),Z557,Z557⟩,⟨Z1818,(R (R Z5589 u26 26) u27 27),Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R Z6848 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z5231,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1973,(R Z5724 u32 32),Z1973,Z1973⟩,⟨Z2795,(R Z7362 u40 40),Z2795,Z2795⟩,(R Z4203 u26 26)⟩,⟨⟨Z1173,(R (R Z5345 u20 20) u26 26),Z1173,Z1173⟩,⟨Z2230,Z6030,Z2230,Z2230⟩,⟨Z3045,(R Z7801 u40 40),Z3045,Z3045⟩,(R (R Z4785 u20 20) u72 72)⟩⟩,⟨⟨⟨Z261,(R Z5060 u26 26),Z261,Z261⟩,⟨(R u93 Z1529 93),Z5499,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),Z6542,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3491⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5152,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1849,(R Z5621 u26 26),Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z6975,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3764⟩,⟨⟨(R Z1036 u92 92),(R Z5257 u27 27),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5801,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2837 u103 103),Z7547,(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R Z4451 u26 26)⟩,⟨⟨Z1205,(R (R Z5369 u20 20) u32 32),Z1205,Z1205⟩,⟨(R u12 Z2255 12),Z6102,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u45 (R u29 Z3124 29) 45),(R Z4808 u72 72)⟩⟩,⟨⟨⟨Z315,(R Z5082 u20 20),Z315,Z315⟩,⟨(R u93 Z1592 93),(R Z5531 u27 27),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),(R Z6610 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3543⟩,⟨⟨(R u80 Z755 80),Z5179,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1865,(R (R Z5657 u27 27) u32 32),Z1865,Z1865⟩,⟨(R Z2680 u124 124),Z7111,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3830⟩,⟨⟨Z1111,(R Z5288 u103 103),Z1111,Z1111⟩,⟨Z2159,Z5846,Z2159,Z2159⟩,⟨(R u128 Z2874 128),(R Z7661 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩,(R Z4635 u103 103)⟩,⟨⟨(R Z1251 u72 72),(R Z5418 u26 26),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6186,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u128 (R u126 Z3294 126) 128),(R (R Z4828 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z4853 u32 32) u72 72),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R Z1407 u92 92),(R Z5445 u27 27),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2329,Z6362,Z2329,Z2329⟩,Z3351⟩,⟨⟨Z466,Z5109,Z466,Z466⟩,⟨(R u66 Z1756 66),(R Z5565 u103 103),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u113 Z2549 113),Z6760,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3656⟩,⟨⟨(R (R (R Z907 u2 2) u20 20) u26 26),Z5213,(R (R (R Z907 u2 2) u20 20) u26 26),(R (R (R Z907 u2 2) u20 20) u26 26)⟩,⟨(R Z1948 u40 40),(R Z5704 u27 27),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2774 126),(R Z7268 u40 40),(R u126 Z2774 126),(R u126 Z2774 126)⟩,(R (R Z4019 u72 72) u103 103)⟩,⟨⟨Z1145,(R (R Z5328 u20 20) u27 27),Z1145,Z1145⟩,⟨Z2210,Z5990,Z2210,Z2210⟩,⟨(R u126 Z2989 126),Z7752,(R u126 Z2989 126),(R u126 Z2989 126)⟩,(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4882 u72 72) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1486 93),Z5474,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6442,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3454⟩,⟨⟨(R u12 Z567 12),(R Z5133 u27 27),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1826,(R (R Z5597 u26 26) u27 27),Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R Z6859 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩,⟨⟨Z980,(R Z5238 u26 26),Z980,Z980⟩,⟨Z1989,(R (R Z5731 u32 32) u103 103),Z1989,Z1989⟩,⟨Z2805,(R Z7504 u40 40),Z2805,Z2805⟩,Z4227⟩,⟨⟨Z1186,(R (R (R Z5352 u20 20) u27 27) u32 32),Z1186,Z1186⟩,⟨Z2238,Z6049,Z2238,Z2238⟩,⟨(R Z3049 u124 124),(R Z7806 u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R (R Z4792 u20 20) u72 72)⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5067,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5510 u26 26) u32 32),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6554,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3498⟩,⟨⟨Z671,Z5158,Z671,Z671⟩,⟨Z1853,(R (R Z5631 u26 26) u103 103),Z1853,Z1853⟩,⟨(R u60 Z2639 60),Z6979,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3794⟩,⟨⟨(R Z1040 u92 92),(R Z5261 u32 32),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2083,Z5807,Z2083,Z2083⟩,⟨Z2844,(R Z7597 u40 40),Z2844,Z2844⟩,(R Z4511 u27 27)⟩,⟨⟨(R (R Z1223 u20 20) u32 32),(R (R Z5382 u20 20) u103 103),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨(R u12 Z2260 12),Z6122,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u128 (R u126 Z3198 126) 128),(R (R Z4814 u27 27) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R Z5089 u26 26),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5535 u32 32),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2507 113),Z6634,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨(R u80 Z806 80),Z5189,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1869,(R Z5667 u27 27),Z1869,Z1869⟩,⟨(R u113 Z2713 113),(R Z7146 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3854⟩,⟨⟨Z1118,Z5298,Z1118,Z1118⟩,⟨Z2176,Z5859,Z2176,Z2176⟩,⟨(R u128 Z2880 128),(R Z7665 u40 40),(R u128 Z2880 128),(R u128 Z2880 128)⟩,Z4707⟩,⟨⟨(R u93 Z1281 93),(R Z5423 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2300 45),Z6206,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 (R u126 Z3305 126) 128),(R (R Z4832 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z4859 u72 72),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R Z1411 u92 92),(R Z5450 u27 27),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2334 45),Z6382,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3359⟩,⟨⟨Z504,(R (R Z5115 u26 26) u27 27),Z504,Z504⟩,⟨Z1788,Z5571,Z1788,Z1788⟩,⟨(R u113 Z2553 113),Z6774,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3677⟩,⟨⟨Z922,Z5221,Z922,Z922⟩,⟨Z1960,(R Z5711 u32 32),Z1960,Z1960⟩,⟨(R u126 Z2778 126),Z7313,(R u126 Z2778 126),(R u126 Z2778 126)⟩,(R Z4047 u72 72)⟩,⟨⟨Z1154,(R (R Z5332 u20 20) u103 103),Z1154,Z1154⟩,⟨Z2217,Z6001,Z2217,Z2217⟩,⟨Z2999,(R Z7772 u40 40),Z2999,Z2999⟩,(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),(R Z4888 u72 72),(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,⟨(R u93 Z1491 93),Z5480,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),Z6466,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3460⟩,⟨⟨(R u12 Z574 12),(R Z5139 u32 32),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1833,(R (R Z5601 u26 26) u32 32),Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6865,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3741⟩,⟨⟨Z1018,(R Z5243 u26 26),Z1018,Z1018⟩,⟨(R Z1998 u40 40),(R Z5737 u32 32),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2813,Z7532,Z2813,Z2813⟩,Z4251⟩,⟨⟨Z1195,(R (R Z5358 u20 20) u27 27),Z1195,Z1195⟩,⟨Z2243,Z6066,Z2243,Z2243⟩,(R u60 Z3060 60),(R (R Z4798 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z5073 u20 20),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u29 Z1567 29),(R Z5515 u26 26),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6574,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3506⟩,⟨⟨(R Z695 u16 16),Z5164,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1857,(R Z5642 u26 26),Z1857,Z1857⟩,⟨Z2667,(R Z7011 u40 40),Z2667,Z2667⟩,Z3817⟩,⟨⟨(R u29 Z1057 29),(R Z5277 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z2121 109),(R Z5822 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7608 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,(R Z4527 u32 32)⟩,⟨⟨Z1229,(R Z5399 u20 20),Z1229,Z1229⟩,⟨Z2270,Z6142,Z2270,Z2270⟩,(R Z3232 u64 64),(R (R Z4818 u72 72) u103 103)⟩⟩,⟨⟨⟨Z354,Z5093,Z354,Z354⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5543 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6662,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3632⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5197 u20 20) u32 32),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u45 Z1879 45),(R Z5676 u27 27),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2726 113),Z7174,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3868⟩,⟨⟨Z1124,Z5306,Z1124,Z1124⟩,⟨Z2184,Z5883,Z2184,Z2184⟩,⟨Z2893,Z7670,Z2893,Z2893⟩,(R Z4754 u72 72)⟩,⟨⟨Z1341,Z5427,Z1341,Z1341⟩,⟨(R u45 Z2312 45),Z6226,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317,(R (R (R Z4838 u27 27) u32 32) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4864 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1472 29),(R (R Z5456 u32 32) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),Z6402,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3373⟩,⟨⟨(R u12 Z513 12),(R Z5121 u26 26),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z5577,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨Z2575,(R Z6821 u40 40),Z2575,Z2575⟩,Z3707⟩,⟨⟨(R Z931 u81 81),Z5226,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1967,(R (R Z5717 u32 32) u103 103),Z1967,Z1967⟩,⟨Z2789,(R Z7335 u40 40),Z2789,Z2789⟩,Z4171⟩,⟨⟨Z1169,(R Z5339 u20 20),Z1169,Z1169⟩,⟨Z2222,Z6010,Z2222,Z2222⟩,⟨Z3038,(R Z7797 u40 40),Z3038,Z3038⟩,(R Z4779 u72 72)⟩⟩,⟨⟨⟨Z218,(R Z4894 u72 72),Z218,Z218⟩,⟨(R (R u93 Z1499 93) u125 125),Z5489,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2397 45),Z6533,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3465⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5144 u32 32),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1845,(R (R Z5607 u26 26) u32 32),Z1845,Z1845⟩,⟨(R u113 Z2613 113),(R Z6909 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3760⟩,⟨⟨Z1025,(R (R Z5250 u27 27) u103 103),Z1025,Z1025⟩,⟨Z2003,(R Z5749 u32 32),Z2003,Z2003⟩,⟨Z2831,(R Z7541 u40 40),Z2831,Z2831⟩,Z4401⟩,⟨⟨Z1199,(R (R (R Z5365 u20 20) u32 32) u103 103),Z1199,Z1199⟩,⟨(R u12 Z2249 12),Z6082,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u60 (R u28 Z3068 28) 60),(R (R Z4802 u32 32) u72 72)⟩⟩,⟨⟨⟨Z302,(R (R Z5077 u20 20) u32 32),Z302,Z302⟩,⟨(R u93 Z1581 93),(R (R Z5521 u27 27) u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 Z2478 128),Z6590,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3536⟩,⟨⟨Z724,(R Z5171 u103 103),Z724,Z724⟩,⟨Z1861,(R (R Z5653 u27 27) u32 32),Z1861,Z1861⟩,⟨(R Z2676 u124 124),Z7088,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3825⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5281,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2151,(R Z5831 u103 103),Z2151,Z2151⟩,⟨(R u128 Z2868 128),Z7645,(R u128 Z2868 128),(R u128 Z2868 128)⟩,(R Z4551 u32 32)⟩,⟨⟨Z1238,(R Z5407 u20 20),Z1238,Z1238⟩,⟨(R Z2290 u76 76),Z6158,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u128 Z3242 128),(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R Z374 u16 16),Z5101,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1733,(R Z5551 u103 103),Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z6694,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3639⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z5202 u20 20),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R Z5682 u27 27) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨Z2746,(R Z7207 u40 40),Z2746,Z2746⟩,Z3882⟩,⟨⟨Z1131,(R (R Z5315 u20 20) u27 27),Z1131,Z1131⟩,⟨Z2188,Z5954,Z2188,Z2188⟩,⟨(R u113 Z2928 113),(R Z7733 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4758 u72 72)⟩,⟨⟨(R Z1355 u92 92),(R Z5434 u26 26),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2317 109),Z6254,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3321,(R (R Z4843 u27 27) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z4850 u32 32) u72 72),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1400,(R Z5439 u26 26),Z1400,Z1400⟩,⟨(R u109 Z2324 109),Z6274,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3335⟩,⟨⟨(R u1 Z408 1),Z5106,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1749,(R Z5560 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z6752,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3649⟩,⟨⟨Z883,(R Z5209 u26 26),Z883,Z883⟩,⟨(R Z1945 u40 40),(R Z5697 u27 27),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2759 u62 62),(R Z7265 u40 40),(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R (R Z4007 u32 32) u72 72)⟩,⟨⟨Z1142,(R Z5321 u20 20),Z1142,Z1142⟩,⟨Z2203,Z5978,Z2203,Z2203⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7744 u40 40),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩,(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4877 u72 72) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1477 29),Z5464,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6426,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3399⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R Z5129 u27 27),(R (R (R Z559 u67 67) u73 73) u76 76),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨Z1820,(R (R (R Z5590 u26 26) u27 27) u103 103),Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R Z6856 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3719⟩,⟨⟨Z967,Z5234,Z967,Z967⟩,⟨Z1974,(R (R Z5725 u32 32) u103 103),Z1974,Z1974⟩,⟨Z2796,(R Z7370 u40 40),Z2796,Z2796⟩,(R Z4211 u32 32)⟩,⟨⟨Z1180,(R (R Z5346 u20 20) u26 26),Z1180,Z1180⟩,⟨Z2235,Z6034,Z2235,Z2235⟩,⟨(R Z3046 u124 124),(R Z7803 u40 40),(R Z3046 u124 124),(R Z3046 u124 124)⟩,(R (R (R Z4787 u20 20) u27 27) u72 72)⟩⟩,⟨⟨⟨Z262,(R Z5062 u32 32),Z262,Z262⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5502,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2421 109),Z6543,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3493⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5153,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1850,(R Z5624 u26 26),Z1850,Z1850⟩,⟨Z2626,Z6976,Z2626,Z2626⟩,Z3765⟩,⟨⟨(R Z1037 u92 92),(R Z5258 u32 32),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5802,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2838 u103 103),Z7550,(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R Z4467 u26 26)⟩,⟨⟨Z1211,(R (R Z5372 u20 20) u32 32),Z1211,Z1211⟩,⟨(R u12 Z2257 12),Z6106,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u45 (R u29 Z3125 29) 45),(R Z4809 u72 72)⟩⟩,⟨⟨⟨Z320,(R Z5084 u20 20),Z320,Z320⟩,⟨(R u93 Z1593 93),(R Z5532 u32 32),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2493 49),(R Z6614 u40 40),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3545⟩,⟨⟨(R u80 Z756 80),Z5182,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1866,(R (R Z5658 u27 27) u32 32),Z1866,Z1866⟩,⟨(R u49 Z2682 49),Z7114,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3831⟩,⟨⟨Z1114,(R Z5291 u103 103),Z1114,Z1114⟩,⟨Z2162,Z5849,Z2162,Z2162⟩,⟨(R u128 Z2877 128),(R Z7662 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩,(R Z4647 u103 103)⟩,⟨⟨(R Z1252 u72 72),(R Z5419 u27 27),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u45 Z2297 45),Z6194,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 Z3299 128),(R (R Z4829 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z4854 u32 32) u72 72),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R Z1408 u92 92),(R (R Z5446 u27 27) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2330 45),Z6366,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3352⟩,⟨⟨(R u12 Z472 12),Z5110,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1759 u97 97),Z5566,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2550 113),Z6766,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3661⟩,⟨⟨(R (R Z908 u2 2) u26 26),(R Z5214 u103 103),(R (R Z908 u2 2) u26 26),(R (R Z908 u2 2) u26 26)⟩,⟨(R Z1950 u40 40),(R Z5708 u32 32),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2775 126),Z7274,(R u126 Z2775 126),(R u126 Z2775 126)⟩,(R Z4027 u72 72)⟩,⟨⟨Z1146,(R (R Z5329 u20 20) u32 32),Z1146,Z1146⟩,⟨Z2211,Z5993,Z2211,Z2211⟩,⟨(R u126 Z2990 126),(R Z7769 u40 40),(R u126 Z2990 126),(R u126 Z2990 126)⟩,(R Z4770 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z4883 u72 72),Z141,Z141⟩,⟨(R u93 Z1487 93),Z5475,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2384 45),Z6454,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3455⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5134 u27 27),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1827,(R (R Z5598 u26 26) u32 32),Z1827,Z1827⟩,⟨(R u49 Z2590 49),(R Z6860 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3735⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z5239 u26 26) u103 103),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1990,(R Z5732 u32 32),Z1990,Z1990⟩,⟨Z2807,Z7505,Z2807,Z2807⟩,Z4231⟩,⟨⟨Z1187,(R (R (R Z5355 u20 20) u27 27) u103 103),Z1187,Z1187⟩,⟨Z2239,Z6050,Z2239,Z2239⟩,⟨(R Z3050 u124 124),(R Z7808 u40 40),(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R (R Z4793 u20 20) u72 72)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5068,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u93 Z1534 93),(R Z5512 u26 26),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6562,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3500⟩,⟨⟨(R Z692 u16 16),Z5159,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1854,(R Z5637 u26 26),Z1854,Z1854⟩,⟨(R u60 Z2645 60),Z6980,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3799⟩,⟨⟨(R Z1041 u92 92),(R Z5262 u32 32),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u45 Z2084 45),Z5810,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2847,Z7599,Z2847,Z2847⟩,(R Z4515 u32 32)⟩,⟨⟨(R Z1224 u20 20),(R Z5389 u20 20),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6130,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R u128 (R u126 Z3199 126) 128),(R (R Z4815 u32 32) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R Z5090 u27 27),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5536 u32 32),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2511 113),Z6638,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩,⟨⟨(R u80 Z807 80),(R Z5193 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1870,(R (R Z5672 u27 27) u103 103),Z1870,Z1870⟩,⟨(R u113 Z2714 113),(R Z7148 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3860⟩,⟨⟨Z1119,Z5299,Z1119,Z1119⟩,⟨Z2177,Z5865,Z2177,Z2177⟩,⟨(R u128 Z2884 128),Z7667,(R u128 Z2884 128),(R u128 Z2884 128)⟩,Z4717⟩,⟨⟨(R u93 Z1287 93),Z5424,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2302 45),Z6210,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 (R u126 Z3306 126) 128),(R (R Z4833 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R Z4860 u72 72) u103 103),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1412,(R Z5453 u27 27),Z1412,Z1412⟩,⟨(R u45 Z2336 45),Z6386,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3361⟩,⟨⟨(R u66 Z505 66),(R (R Z5116 u26 26) u32 32),(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R Z6798 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩,⟨⟨(R u66 Z923 66),(R Z5222 u26 26),(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1962,(R Z5712 u32 32),Z1962,Z1962⟩,⟨(R u126 Z2780 126),Z7318,(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z4123⟩,⟨⟨Z1155,(R Z5334 u20 20),Z1155,Z1155⟩,⟨Z2218,Z6002,Z2218,Z2218⟩,⟨(R u60 Z3000 60),(R Z7773 u40 40),(R u60 Z3000 60),(R u60 Z3000 60)⟩,(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z4889 u72 72),(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u93 Z1493 93),(R Z5483 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6470,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3462⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5140 u32 32) u103 103),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1834,(R (R Z5602 u26 26) u32 32),Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R Z6893 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩,⟨⟨Z1019,(R Z5246 u26 26),Z1019,Z1019⟩,⟨(R Z1999 u40 40),(R Z5738 u32 32),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2817,Z7537,Z2817,Z2817⟩,(R Z4319 u26 26)⟩,⟨⟨Z1196,(R (R Z5362 u20 20) u27 27),Z1196,Z1196⟩,⟨(R u60 Z2245 60),(R Z6070 u40 40),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 (R u28 Z3061 28) 60),(R Z4799 u72 72)⟩⟩,⟨⟨⟨Z293,(R Z5074 u20 20),Z293,Z293⟩,⟨(R u29 Z1568 29),(R Z5516 u26 26),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6578,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3527⟩,⟨⟨(R u80 Z708 80),(R Z5166 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1858,(R Z5643 u26 26),Z1858,Z1858⟩,⟨Z2670,(R Z7012 u40 40),Z2670,Z2670⟩,Z3821⟩,⟨⟨(R u93 Z1070 93),Z5278,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z5824 u103 103),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7609 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,(R Z4531 u32 32)⟩,⟨⟨Z1231,(R Z5402 u20 20),Z1231,Z1231⟩,⟨Z2273,Z6146,Z2273,Z2273⟩,(R Z3233 u64 64),(R Z4819 u72 72)⟩⟩,⟨⟨⟨Z356,(R Z5094 u103 103),Z356,Z356⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5546,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6674,Z2522,Z2522⟩,Z3633⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z5198 u20 20),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u45 Z1880 45),(R Z5679 u27 27),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2731 u125 125),Z7176,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3875⟩,⟨⟨Z1125,Z5309,Z1125,Z1125⟩,⟨Z2185,Z5899,Z2185,Z2185⟩,⟨(R u49 Z2895 49),Z7671,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4755 u26 26) u72 72)⟩,⟨⟨Z1342,Z5430,Z1342,Z1342⟩,⟨(R u109 Z2313 109),Z6238,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318,(R (R Z4839 u27 27) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4868 u72 72) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1473 29),(R Z5457 u32 32),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6410,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3375⟩,⟨⟨(R u12 Z516 12),(R Z5122 u26 26),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z5580,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u49 Z2576 49),Z6822,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3708⟩,⟨⟨Z936,(R Z5227 u103 103),Z936,Z936⟩,⟨Z1969,(R Z5718 u32 32),Z1969,Z1969⟩,⟨Z2791,Z7336,Z2791,Z2791⟩,Z4175⟩,⟨⟨Z1170,(R (R (R Z5340 u20 20) u26 26) u27 27),Z1170,Z1170⟩,⟨Z2223,Z6014,Z2223,Z2223⟩,⟨Z3041,(R Z7798 u40 40),Z3041,Z3041⟩,(R Z4780 u72 72)⟩⟩,⟨⟨⟨Z247,(R Z4897 u72 72),Z247,Z247⟩,⟨(R u29 Z1508 29),Z5493,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),Z6534,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3467⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5147 u32 32),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1846,(R Z5612 u26 26),Z1846,Z1846⟩,⟨(R u113 Z2614 113),(R Z6951 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3761⟩,⟨⟨Z1028,(R Z5252 u27 27),Z1028,Z1028⟩,⟨Z2067,Z5754,Z2067,Z2067⟩,⟨(R Z2834 u103 103),(R Z7542 u40 40),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4403⟩,⟨⟨Z1200,(R (R Z5366 u20 20) u32 32),Z1200,Z1200⟩,⟨(R u60 Z2250 60),Z6086,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u60 (R u28 Z3072 28) 60),(R Z4803 u72 72)⟩⟩,⟨⟨⟨Z308,(R Z5079 u20 20),Z308,Z308⟩,⟨(R u93 Z1582 93),(R (R Z5524 u27 27) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2479 80),Z6594,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3538⟩,⟨⟨(R Z746 u16 16),Z5172,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1862,(R (R Z5654 u27 27) u32 32),Z1862,Z1862⟩,⟨Z2677,Z7091,Z2677,Z2677⟩,Z3826⟩,⟨⟨Z1095,Z5284,Z1095,Z1095⟩,⟨Z2156,(R Z5834 u103 103),Z2156,Z2156⟩,⟨Z2869,(R Z7652 u40 40),Z2869,Z2869⟩,Z4619⟩,⟨⟨Z1240,(R Z5408 u20 20),Z1240,Z1240⟩,⟨(R (R Z2291 u76 76) u124 124),Z6162,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3263 u125 125),(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R (R Z375 u16 16) u40 40),(R Z5102 u26 26),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1734 u2 2),Z5553,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u49 Z2526 49),(R Z6723 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5203 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1924,(R (R Z5683 u27 27) u103 103),Z1924,Z1924⟩,⟨Z2747,(R Z7230 u40 40),Z2747,Z2747⟩,Z3883⟩,⟨⟨Z1135,(R (R Z5316 u20 20) u32 32),Z1135,Z1135⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z7734,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4759 u72 72)⟩,⟨⟨(R Z1356 u92 92),(R (R Z5435 u26 26) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2318 109),Z6258,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3325,(R (R Z4844 u27 27) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24591 ok24591)
