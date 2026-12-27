import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s39066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 675618012652552206) (lf 57349)) (node (lf 156136825651220) (lf 864786796906020910) (lf 156136825651220) (lf 156136825651220)) (node (lf 4094074925) (lf 9371810767442782191646) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1044920335231418382) (lf 6510338079) (lf 6510338079))) (node (node (lf 11208417415) (lf 3391803) (lf 882786899415564308) (lf 11208417415)) (node (lf 128105521160359) (lf 756688309945827344) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412634141899923931268) (lf 95669054717996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 107762541953072) (lf 7315693605) (lf 7315693605))) (node (node (lf 2080514063) (lf 3482023) (lf 118760409858116) (lf 2080514063)) (node (lf 8781505959233624260750) (lf 9371810759746200797200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 8265060175009817395246) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639370194458083372) (lf 82472499068936) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 98966248267908) (lf 10201096216) (lf 108860241657904) (lf 98966248267908)) (node (lf 100617327796375) (lf 105563317338136) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 9371954901322555981888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 7674512144379207122956) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335431) (lf 3375389) (lf 7969732108252646506510) (lf 1335431)) (node (lf 303139) (lf 900818886352986164) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 810742502201393196) (lf 8523341879) (lf 8523341879)) (node (lf 70925010280529) (lf 85222217875478) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 92919001325703) (lf 3260741) (lf 134150485868566) (lf 92919001325703)) (node (lf 15772000427) (lf 7526983229984559317008) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 9371765739143089799212) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 972885282054144068) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206245908614) (lf 3473791) (lf 135254426697816) (lf 783713206245908614)) (node (lf 16308953267) (lf 6715326495137909162008) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 105565196386356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584176538450182190) (lf 134149546344456) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 118208171548823) (lf 864780749256523806) (lf 8560181070686570725444) (lf 118208171548823)) (node (lf 35737953558553) (lf 774711505488019486) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076770979996205891734) (lf 139653010145376) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 15638143161) (lf 114358605185036) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 7674521155976508391444) (lf 2483200005)) (node (lf 125905692598437) (lf 900827140743299136) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862534705) (lf 918833291304992820) (lf 70922862534705) (lf 70922862534705)) (node (lf 942181) (lf 14496784472) (lf 942181) (lf 942181))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 114360215797796) (lf 7379454317793297612932)) (node (lf 90673421238059478307651596) (lf 6715389541134645952528) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745161) (lf 117659287601196) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 1071971070926241872) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605734408) (lf 783715955024183312) (lf 972867685371478052) (lf 10035389090457605734408)) (node (lf 101716973740197) (lf 1144006674530418712) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 9371909858729212428340) (lf 6510223437) (lf 6510223437)) (node (lf 15973810384) (lf 7305793433487435923464) (lf 15973810384) (lf 15973810384))) (node (node (lf 13745439023113) (lf 100066832859171) (lf 9002947965552190685254) (lf 13745439023113)) (node (lf 106115288703129) (lf 94568603549726) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272265) (lf 1044920334828765192) (lf 15101272265) (lf 15101272265)) (node (lf 70927023792239) (lf 8707610877302113878028) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1543577607) (lf 3178801) (lf 828743699055116308) (lf 1543577607)) (node (lf 100617059377319) (lf 1144024269602144328) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 1008916278968844360) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1062939680268189732) (lf 1925351) (lf 1925351))) (node (node (lf 5167751181) (lf 3539297) (lf 14496235568) (lf 5167751181)) (node (lf 25841409253391) (lf 6715425569931664982032) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 7527091332868290822190) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 7969624018563054534664) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161191059) (lf 1143993478645571600) (lf 7969876236634862157862) (lf 14161191059)) (node (lf 31339772796951) (lf 9371729699350954491928) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709085524113) (lf 123157516910646) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662517) (lf 1071931486695702536) (lf 16443662517) (lf 16443662517))) (node (node (lf 119307280507017) (lf 864785697394393132) (lf 8707908156658962727000) (lf 119307280507017)) (node (lf 11585104751533025017898) (lf 7527082316872943042590) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826971) (lf 1044920335097200652) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 8707745985290935238668) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548871) (lf 3375377) (lf 9529851918) (lf 548871)) (node (lf 1288063580368977934) (lf 900827139535339566) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953559213) (lf 9371846796239801221150) (lf 12953559213) (lf 12953559213)) (node (lf 1040479) (lf 10403086356) (lf 1040479) (lf 1040479))) (node (node (lf 1122313) (lf 3522875) (lf 8560226080294565445652) (lf 1122313)) (node (lf 128104447385737) (lf 7084234350616960499728) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839069255) (lf 6715425585324827770924) (lf 5839069255) (lf 5839069255)) (node (lf 15906709733) (lf 118757658394672) (lf 15906709733) (lf 15906709733))) (node (node (lf 81604190059559036492267526) (lf 3211639) (lf 114362497499206) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 9371846788543219826704) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928551661581) (lf 139649654702126) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 9076473698983914684424) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836387863) (lf 1144021517937393688) (lf 1062968266563715120) (lf 47830836387863)) (node (lf 135802505322663) (lf 109961363914776) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038389123694614) (lf 123158724870216) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323383) (lf 9076464693983683182604) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1597579) (lf 3490077) (lf 8781478919489890746382) (lf 1597579)) (node (lf 1351843) (lf 13087703092) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 963864889532268588) (lf 12953575607) (lf 12953575607)) (node (lf 12987084341976450695248) (lf 972862741730230294) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 92918464454789) (lf 3211591) (lf 7305793441184017317910) (lf 92918464454789)) (node (lf 1417261) (lf 774711504548495376) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 7896071249239915102252) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 1107993270875504708) (lf 7986864231) (lf 7986864231))) (node (node (lf 26939175854093) (lf 3244417) (lf 15570305128) (lf 26939175854093)) (node (lf 31339638579237) (lf 7895918115857467949080) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436432455) (lf 7527172400960118521908) (lf 5436432455) (lf 5436432455)) (node (lf 16040911023) (lf 7969741112153366380552) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 10940039198) (lf 7969930296323065118788) (lf 100615985488019)) (node (lf 1405158271937314840) (lf 864783498035593246) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 53332287348809) (lf 698136016694919176) (lf 53332287348809) (lf 53332287348809)) (node (lf 1108019664322756792) (lf 130851279847436) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 91269397528596) (lf 10000343173)) (node (lf 125906229502117) (lf 12885450816) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601584) (lf 864791195288076342) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 843843) (lf 16510050422) (lf 843843) (lf 843843))) (node (node (lf 1006739467) (lf 3293529) (lf 11006902308) (lf 1006739467)) (node (lf 846771849111306380) (lf 94567664025616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 110514274869385) (lf 9371909854331165917228) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1044953871208480856) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697043081) (lf 864780748316999696) (lf 7969876235535350530084) (lf 114908697043081)) (node (lf 101716973625493) (lf 7084324427007554584600) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223377) (lf 7896071254737473241142) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 882780302345797640) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346057) (lf 109964250382408) (lf 972886379753832518) (lf 48929945346057)) (node (lf 12416622745) (lf 6641611579735509680158) (lf 12416622745) (lf 12416622745)) (node (lf 778333) (lf 698139315498287116) (lf 778333) (lf 778333)) (node (lf 115457101795695841518534718) (lf 936825693676109836) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 1071938082557001748) (lf 2617368583)) (node (lf 127005875314855) (lf 1144026468625399884) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 1144026466813460556) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 90170356400164) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 3228009) (lf 16509747248) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 98965710602256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906121) (lf 9371765740242601426990) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638012073) (lf 639585922467348488) (lf 15638012073) (lf 15638012073))) (node (node (lf 1220629) (lf 107213659242520) (lf 8560262118987189125158) (lf 1220629)) (node (lf 65424767508519) (lf 7527082313574408159256) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 9371954895824997842998) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 639588116121894924) (lf 16443547829) (lf 16443547829))) (node (node (lf 119309428007049) (lf 900827139401121836) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548443) (lf 9371756724247253647390) (lf 1548443) (lf 1548443)) (node (lf 999920077649821850) (lf 85221547442188) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3482023) (lf 8707754992490189996044) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490067) (lf 114358739402766) (lf 77978150488493595035746308)) (node (lf 10551960982613777367054) (lf 11677491246) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548461) (lf 9371864810638310735902) (lf 1548461) (lf 1548461)) (node (lf 17114603743) (lf 882790749048438804) (lf 17114603743) (lf 17114603743))) (node (node (lf 79791760533807327459983364) (lf 3440961) (lf 1098959681529741332) (lf 79791760533807327459983364)) (node (lf 1044928033423917192) (lf 9371630615761105649680) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 963880284776317062) (lf 7896017206044386557996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 135250333057072) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387271) (lf 3449251) (lf 135253218738246) (lf 96216999387271)) (node (lf 1369129474381414416) (lf 117657408552976) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 112713566560397) (lf 7084369478396991160372) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941709) (lf 9127198728) (lf 1941709) (lf 1941709))) (node (node (lf 47832446984211) (lf 774706001822973982) (lf 8560172056890246201400) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 7896125281440327368728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 9371954905720602493000) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577896665) (lf 7231799293808627335180) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1089541) (lf 3440927) (lf 9076734911060837531662) (lf 1089541)) (node (lf 1351717) (lf 900827140072210486) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 864786797241565230) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 11006861348) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 110512261111941) (lf 3457357) (lf 7674737329858134196246) (lf 110512261111941)) (node (lf 33538393350181) (lf 900812294115098640) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874309) (lf 109962706092076) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 972886381565771846) (lf 7986798631) (lf 7986798631))) (node (node (lf 44533509398543) (lf 734173610343907344) (lf 15972958318) (lf 44533509398543)) (node (lf 31339638464533) (lf 783718704340123672) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 112162266251316) (lf 7449665551) (lf 7449665551)) (node (lf 16040960233) (lf 891787497708060680) (lf 16040960233) (lf 16040960233))) (node (node (lf 118209782210711) (lf 963877533244899358) (lf 8560262135479863541828) (lf 118209782210711)) (node (lf 12416639157) (lf 963862689837924382) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054346977352) (lf 738675560167014408) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16443613373) (lf 6125057699778824273932) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 108861583835156) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624304824) (lf 900825489865244736) (lf 106115624304824) (lf 106115624304824)) (node (lf 942147) (lf 747687708499165220) (lf 942147) (lf 942147))) (node (node (lf 11476787339) (lf 3490139) (lf 114360350015526) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 6715398548333900709904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906183) (lf 7379508373079091216430) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621353597059760200) (lf 1071984265065775208) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114358941237388) (lf 900799095143686160) (lf 7969885242734605287460) (lf 114358941237388)) (node (lf 6936804533563976614036) (lf 8264916047727113371672) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750363153) (lf 7896107283534492270646) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 891787501600555016) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846101) (lf 1597608) (lf 1071965571556163654) (lf 48932092846101)) (node (lf 12416524441) (lf 7527055295275178770462) (lf 12416524441) (lf 12416524441)) (node (lf 680011) (lf 738675560435449868) (lf 680011) (lf 680011)) (node (lf 140203706269886) (lf 1107962482066325516) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 8560117993903508357140) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 15033172035) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953832472922519257092) (lf 1008923975550238806) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8929278100447367282850) (lf 891803996086911014) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774698310208405636) (lf 3178861) (lf 118759604551736) (lf 774698310208405636)) (node (lf 131403384971407) (lf 7527091316375616405520) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769480) (lf 7896071250339426730030) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 666607514862911496) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182836929063844724740) (lf 783715955561054232) (lf 891820483057057840) (lf 10182836929063844724740)) (node (lf 65424633159703) (lf 7084369463003828371480) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089988771729391762) (lf 112163071557696) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17114783987) (lf 5534689831825006821388) (lf 17114783987) (lf 17114783987))) (node (node (lf 7969822186296669536392) (lf 11543273516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466539) (lf 100066161770526) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 738675560569667598) (lf 761933) (lf 761933)) (node (lf 3178761) (lf 8560262104693537964044) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 130851414065166) (lf 1335429)) (node (lf 999886538786652302) (lf 1144009971319988270) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 8265105202209998159902) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 1071941933398343700) (lf 17114587295) (lf 17114587295))) (node (node (lf 9740205143287027277828) (lf 3547567) (lf 108861718052886) (lf 9740205143287027277828)) (node (lf 1400875) (lf 6641539514444890226704) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7527091331768779194412) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 972878684984377400) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 3359103) (lf 130855843250256) (lf 6420178585566483398790)) (node (lf 12282405043) (lf 756691609017630744) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 8264961099116549947444) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 114358336749576) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615582834835) (lf 810737553727979550) (lf 936849886153408568) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 139648178307096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 9371909871923351961676) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577667257) (lf 9395634188) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 6124994653782087483412) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 13087719478) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325167) (lf 963865989043896366) (lf 17114325167) (lf 17114325167)) (node (lf 123709958062288) (lf 12349300792) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 110512261243017) (lf 3440975) (lf 91270471270436) (lf 110512261243017)) (node (lf 59926403915789) (lf 1008898685172187152) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 112161729380396) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1107994370387132486) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 774708755769425936) (lf 7305658340891777351716) (lf 44533509398537)) (node (lf 93089501971846011145191444) (lf 900812294651969560) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407022094) (lf 117659824472116) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 130857723298000) (lf 7231952413996934955016) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7896026202252887867526) (lf 107213927809068) (lf 9076843027138708570180) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 6641602572536254922782) (lf 101717107875993) (lf 101717107875993)) (node (lf 1549291054346862616) (lf 882790748243132424) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 16376365244) (lf 8707601870102859120652) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 13221798021) (lf 3408175) (lf 130851816718356) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 13423108168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953551032) (lf 1008911880922333248) (lf 12953551032) (lf 12953551032)) (node (lf 1925349) (lf 891802896575283236) (lf 1925349) (lf 1925349))) (node (node (lf 5167489035) (lf 3408225) (lf 12348489776) (lf 5167489035)) (node (lf 61026184060971) (lf 95667175669776) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035269) (lf 8264952088618760306734) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908967) (lf 134149009530996) (lf 1908967) (lf 1908967))) (node (node (lf 1543675923) (lf 10939924496) (lf 8781623046772594769956) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 7084333434206809341976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 7896125297933001785398) (lf 15101206733) (lf 15101206733)) (node (lf 1675403390463279156) (lf 9076770936559321677832) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 84122774184073) (lf 783720904101576748) (lf 972891877311971408) (lf 84122774184073)) (node (lf 499755) (lf 9371729702649489375262) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 882790748511567884) (lf 1810635) (lf 1810635)) (node (lf 211114890362944) (lf 7305793435686459179020) (lf 211114890362944) (lf 211114890362944)))) (node (node (node (lf 13355786375) (lf 3178809) (lf 7969876226739257507860) (lf 13355786375)) (node (lf 101716168335525) (lf 17047249022) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907840344261) (lf 6715398563727063498796) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1071947981182058534) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3309933) (lf 135252279214136) (lf 918828891447050372)) (node (lf 1071961176664260774) (lf 7379562399781945344016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15772262603) (lf 109962840309806) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 7969660047360073564168) (lf 1941613) (lf 1941613))) (node (node (lf 83572884127876) (lf 878307490654584856) (lf 107760730013744) (lf 83572884127876)) (node (lf 101717107957911) (lf 8264961083723387158552) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 117660629778496) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783959) (lf 666609713886167052) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269907) (lf 1144008874291871788) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 7527136360068471586846) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 882790748645785614) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 5534689832924518449166) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 7674521152677973508110) (lf 548869)) (node (lf 156136825651212) (lf 878307492130979886) (lf 156136825651212) (lf 156136825651212)) (node (lf 499765) (lf 7527172388865490616350) (lf 499765) (lf 499765)) (node (lf 778327) (lf 1071941932995690510) (lf 778327) (lf 778327))) (node (node (lf 13355901063) (lf 3440955) (lf 7674737328758622568468) (lf 13355901063)) (node (lf 128104447402121) (lf 6346364587667236257808) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026930679425286276) (lf 7895990184446622285868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 108862053597232) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154255887) (lf 3195253) (lf 127556503011396) (lf 3154255887)) (node (lf 35737416622125) (lf 7527172381168909221904) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388872717) (lf 9371864819434403758126) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941739) (lf 7231799291609604079624) (lf 1941739) (lf 1941739))) (node (node (lf 1237015) (lf 13087473688) (lf 972891874627551280) (lf 1237015)) (node (lf 135801968418983) (lf 7896071238244798824472) (lf 135801968418983) (lf 135801968418983)) (node (lf 103366625961301253300994070) (lf 112163608428616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421719) (lf 7969660049559096819724) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597575) (lf 3391773) (lf 747675606690611214) (lf 1597575)) (node (lf 319523) (lf 918833290969448500) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 864785697729937452) (lf 4228243487) (lf 4228243487)) (node (lf 106390194929471084095537232) (lf 882790749182656534) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 110511187370119) (lf 3293509) (lf 135249997512726) (lf 110511187370119)) (node (lf 11745452171) (lf 86871082516496) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 7379562415175108132908) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 1044942876092203076) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206178758790) (lf 3506559) (lf 14496563288) (lf 783713206178758790)) (node (lf 16308920467) (lf 7084261376612771282968) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132620) (lf 7896071253637961613364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718443) (lf 135249057988616) (lf 17114718443) (lf 17114718443))) (node (node (lf 100615582834823) (lf 900827138461597726) (lf 9002902928456405270596) (lf 100615582834823)) (node (lf 35737953542169) (lf 783718704742776862) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 9371954913417183887446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135256306680024) (lf 118756651761676) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 8559964871516177481748) (lf 4630683653)) (node (lf 99517145063557) (lf 918839888039215168) (lf 99517145063557) (lf 99517145063557)) (node (lf 11806208975238779568176) (lf 12080971828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827459) (lf 15570526312) (lf 827459) (lf 827459))) (node (node (lf 7379454317793767399558) (lf 3473751) (lf 127554355527716) (lf 7379454317793767399558)) (node (lf 90673421238059478307602444) (lf 7084324422609508073488) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614661) (lf 123156845821996) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 1098992668690514000) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 783705504496336912) (lf 90168543805476) (lf 79724190736521)) (node (lf 99517816152213) (lf 6420241640352802766872) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 9371954894725486215220) (lf 5436448785) (lf 5436448785)) (node (lf 15839592656) (lf 7674728314962298044424) (lf 15839592656) (lf 15839592656))) (node (node (lf 31337759301653) (lf 100066833752118) (lf 9076734941847163109446) (lf 31337759301653)) (node (lf 12953526453) (lf 7895981169550786134046) (lf 12953526453) (lf 12953526453)) (node (lf 15101272217) (lf 1071941932593037320) (lf 15101272217) (lf 15101272217)) (node (lf 115457138711704186634747998) (lf 747674512547692556) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 882786895388868628) (lf 2617319431)) (node (lf 96218610196615) (lf 13691543628) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 1144024267790205000) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1071946881670430756) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3195235) (lf 15570108464) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 7084360451406527102992) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668971721) (lf 100067235512366) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241449) (lf 9076428662987640897544) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013723795) (lf 1144021517400522768) (lf 882796795020214310) (lf 12013723795)) (node (lf 65424767508531) (lf 6715425574329711493144) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027399313) (lf 139650191573046) (lf 14027399313) (lf 14027399313)) (node (lf 2007269) (lf 1098953084459974664) (lf 2007269) (lf 2007269))) (node (node (lf 101715094446217) (lf 878307491996762156) (lf 1062968267906056280) (lf 101715094446217)) (node (lf 1564861) (lf 98966650126366) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1071941932861472780) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 882782501369053196) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3408145) (lf 101164599672846) (lf 155659)) (node (lf 1288081172555022350) (lf 918829992434565166) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1581245) (lf 112160789856286) (lf 1581245) (lf 1581245)) (node (lf 778271) (lf 9933119508) (lf 778271) (lf 778271))) (node (node (lf 40133315338247) (lf 3350935) (lf 8560262109091584475156) (lf 40133315338247)) (node (lf 128105521160329) (lf 7379382255796850196496) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 7084360466799689891884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 127553751547952) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365067) (lf 3252619) (lf 118760544075846) (lf 87420906365067)) (node (lf 1369129474381430828) (lf 112159850332176) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100344237589254090412032012) (lf 8265105211006091182126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941733) (lf 675614719486377992) (lf 1941733) (lf 1941733))) (node (node (lf 47832447000599) (lf 92369916772382) (lf 118755846455344) (lf 47832447000599)) (node (lf 135802505322647) (lf 7896107267041817853976) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 139651399532616) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 666609719254876172) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1335443) (lf 3522845) (lf 882783600880680974) (lf 1335443)) (node (lf 1368227) (lf 1144013272338382900) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 1008900885806055468) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450662480) (lf 1044920335768289302) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 110510650499205) (lf 3260743) (lf 7674728322658879438870) (lf 110510650499205)) (node (lf 26941055131685) (lf 783718703803252752) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 8265006130714777223212) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 107762542444612) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898509) (lf 3342721) (lf 135255768875116) (lf 44531361898509)) (node (lf 31339638579221) (lf 8264852997332330070040) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449747527) (lf 109963242962996) (lf 7449747527) (lf 7449747527)) (node (lf 17114718383) (lf 747672313524437000) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171532435) (lf 10603749406) (lf 8560226106682844512324) (lf 118208171532435)) (node (lf 106115288719541) (lf 900812295054622750) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348761) (lf 698139315229851656) (lf 53332287348761) (lf 53332287348761)) (node (lf 135255501242552) (lf 134149814779916) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 9932505108) (lf 11074084997)) (node (lf 125906229436549) (lf 13087801408) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806492703664705568816) (lf 918834390816620598) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 843811) (lf 16509788278) (lf 843811) (lf 843811))) (node (node (lf 9814001136676590682123) (lf 3359067) (lf 11140464678) (lf 9814001136676590682123)) (node (lf 1062952877763674276) (lf 8264916043329066860560) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311039013063) (lf 9371954890327439704108) (lf 119311039013063) (lf 119311039013063)) (node (lf 1908841) (lf 1071975468972752984) (lf 1908841) (lf 1908841))) (node (node (lf 79724123619464) (lf 864770297789153296) (lf 8560172045895129923620) (lf 79724123619464)) (node (lf 134702591025317) (lf 7527046284777389129752) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 8265006136212335362102) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 7674737322161552801800) (lf 16443662547) (lf 16443662547))) (node (node (lf 48932092846103) (lf 112161461657676) (lf 9003056051943247773766) (lf 48932092846103)) (node (lf 106115288604825) (lf 6715398556030482104350) (lf 106115288604825) (lf 106115288604825)) (node (lf 761939) (lf 698140415009931276) (lf 761939) (lf 761939)) (node (lf 140204243271902) (lf 972854491231944716) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 4764852231) (lf 3195187) (lf 1107966880112836628) (lf 4764852231)) (node (lf 127004935774343) (lf 14362632278) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728707) (lf 14362673238) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 91269867372582) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 3260777) (lf 1048624) (lf 112709673787525)) (node (lf 91277957943850287122137102) (lf 8264952072126085890064) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443769540) (lf 7379562416274619760686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638012073) (lf 5534689829625983565832) (lf 15638012073) (lf 15638012073))) (node (node (lf 3556941843) (lf 774708756306296856) (lf 972868787567788070) (lf 3556941843)) (node (lf 65424767508503) (lf 98966247473176) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 7527172407557188288576) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 7231763265011608305676) (lf 2023543) (lf 2023543))) (node (node (lf 828746454143238280) (lf 918828892922937388) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 7084369466302363254814) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 698139315632504846) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 891789700623810572) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 118756785979406) (lf 1106053)) (node (lf 105014031999119) (lf 1008901984982138926) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 117658348077086) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 891797948303196180) (lf 15101321375) (lf 15101321375))) (node (node (lf 9740205138888510980100) (lf 3473729) (lf 91269531746326) (lf 9740205138888510980100)) (node (lf 8560118005452542083208) (lf 756691608480759824) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035937878814244998) (lf 8264952087519248678956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 882806692436803640) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 3187075) (lf 13288603718) (lf 96217938927759)) (node (lf 1466419) (lf 123154966773776) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 7527091336166825705524) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941677) (lf 101164197019656) (lf 1941677) (lf 1941677))) (node (node (lf 47832447049751) (lf 783715955963707422) (lf 7674737348549831868472) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 9371864807339775852568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 117661435084876) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896633) (lf 675616918509633548) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 872488965) (lf 3473695) (lf 972855593428254734) (lf 872488965)) (node (lf 10773132750418740527108) (lf 918841538581725238) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292319) (lf 900815594260594734) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 11141341222) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92919001391241) (lf 3539277) (lf 8560181045397803286550) (lf 92919001391241)) (node (lf 26941055082509) (lf 918826692624613392) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 7896107278036934131756) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 1044943975603830854) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175837705) (lf 878288798419763216) (lf 135256305746036) (lf 26939175837705)) (node (lf 64325255864357) (lf 810740302104395800) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 7896125296833490157620) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040960209) (lf 972852292208689160) (lf 16040960209) (lf 16040960209))) (node (node (lf 6715326495144419672198) (lf 1144003926154002462) (lf 8707836088069808390212) (lf 6715326495144419672198)) (node (lf 106115288719529) (lf 1008898686111711262) (lf 106115288719529) (lf 106115288719529)) (node (lf 12691792317210438467608) (lf 747682759421771784) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443482301) (lf 7231862344203410636812) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 114359142055956) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 1144019869408149568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304824) (lf 918839888374759488) (lf 106115624304824) (lf 106115624304824)) (node (lf 942115) (lf 90170355744804) (lf 942115) (lf 942115))) (node (node (lf 13624270987) (lf 3539291) (lf 130853024677926) (lf 13624270987)) (node (lf 1062952877763625100) (lf 7084333429808762830864) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502125705) (lf 7527082325669036064814) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621353597059760200) (lf 1099005862830047336) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114358941237384) (lf 900827137522073616) (lf 8560181053094384680996) (lf 114358941237384)) (node (lf 9002857885867424759972) (lf 9371720692151699734552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 8265042165009354391606) (lf 123709085556937) (lf 123709085556937)) (node (lf 1108019665060905138) (lf 8560226073697495678984) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48932092846089) (lf 123156577935456) (lf 8560262142076933308496) (lf 48932092846089)) (node (lf 7084382990303170461848) (lf 95668115193886) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 12765696389844770111562) (lf 747682759690207244) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1148553160883421374) (lf 7231952416195958210572) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 828743703887020052) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 15033983072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 1144031964371599446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 936839992360697894) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 3195245) (lf 127555697705016) (lf 918813498284261508)) (node (lf 131404458746023) (lf 100065222246416) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443753096) (lf 8265006131814288850990) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 6789068426640514777096) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190675) (lf 810737553325326360) (lf 936856480001851440) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 7527091320773662916632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 7896125303430559924288) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 81373255860236) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878684850667656) (lf 13087637548) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466523) (lf 7896026205547059920926) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 747682759824424974) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 8707836057283482812428) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 135249460641806) (lf 1597573)) (node (lf 999903581552459926) (lf 819754099167117364) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523358271) (lf 9371909846634584522782) (lf 8523358271) (lf 8523358271)) (node (lf 1144037465621446814) (lf 10067337238) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 84122371432583) (lf 3178821) (lf 118757322850326) (lf 84122371432583)) (node (lf 3154485291) (lf 6715326490739862650896) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 100067101294636) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 1071957876786708536) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 3383707) (lf 135253889826896) (lf 711647915559436422)) (node (lf 12148170899) (lf 6346391613663047041048) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629901) (lf 9371765743541136310324) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906480301) (lf 118756383326216) (lf 15906480301) (lf 15906480301))) (node (node (lf 118207768879251) (lf 878300893987373086) (lf 972878683172438072) (lf 118207768879251)) (node (lf 1515577) (lf 8265105198911463276568) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 9371954907919625748556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443580633) (lf 101164465455116) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 675621311187435540) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 1008901985317683246) (lf 17114325151) (lf 17114325151)) (node (lf 123709823844560) (lf 13154607172) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 6198790635083801870468) (lf 3457359) (lf 11006246948) (lf 6198790635083801870468)) (node (lf 90671650296583557193433100) (lf 1144006673993547792) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333810761) (lf 7896125292435443646508) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 108860242092102) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035244958226898321416) (lf 774698305241579536) (lf 8781397866791225835556) (lf 10035244958226898321416)) (node (lf 93091568025198314593337380) (lf 918826693161484312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879004368910) (lf 123157382692916) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15973843176) (lf 7305739390291907379208) (lf 15973843176) (lf 15973843176))) (node (node (lf 7896026205551489900678) (lf 95668787241006) (lf 1044942874280263748) (lf 7896026205551489900678)) (node (lf 12416639145) (lf 6715389548831227346974) (lf 12416639145) (lf 12416639145)) (node (lf 15101272279) (lf 891797947497889800) (lf 15101272279) (lf 15101272279)) (node (lf 15839494332) (lf 747674507178983436) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 7231862348606289805445) (lf 3457327) (lf 135249863294996) (lf 7231862348606289805445)) (node (lf 10847144912193109418018) (lf 13422362691) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1597507) (lf 918844286421270600) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 972867689868099620) (lf 1990885) (lf 1990885))) (node (node (lf 3020038157) (lf 3473761) (lf 13153894448) (lf 3020038157)) (node (lf 26941189316623) (lf 7895990169053459496976) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 9371756733043346669614) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 5460866824533992112136) (lf 15638257833) (lf 15638257833))) (node (node (lf 3422740499) (lf 9664225296) (lf 972867688056160292) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 7527055291976643887128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556881) (lf 8265060179407863906358) (lf 123709085556881) (lf 123709085556881)) (node (lf 204517015322676) (lf 972852294893371400) (lf 204517015322676) (lf 204517015322676))) (node (node (lf 101715094462613) (lf 878297596391964716) (lf 9003056057440805912656) (lf 101715094462613)) (node (lf 516139) (lf 6715425577628246376478) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 891797947766325260) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 7674728317161321299980) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3211577) (lf 8560172037099036901396) (lf 10134610055)) (node (lf 92919941079177) (lf 1144031964036055126) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713432342661) (lf 7084333445201925619756) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 1098969578946330662) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891648401540) (lf 3342701) (lf 12349079608) (lf 918828891648401540)) (node (lf 1071952929991475342) (lf 7527136352371890192400) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13758980235) (lf 8265042160611307880494) (lf 13758980235) (lf 13758980235)) (node (lf 1639370194860933196) (lf 8559955857719852957704) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 98966248267922) (lf 900803493190197272) (lf 936857579513495600) (lf 98966248267922)) (node (lf 105015777091751) (lf 9371765728147973521432) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 123158187999296) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 6789068428839538032652) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 810743601377476654) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 105563719991326) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 891797947900542990) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 81373390077966) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 90169483231246) (lf 90119)) (node (lf 1279072875734794252) (lf 900815593925050414) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 499757) (lf 109961766567966) (lf 499757) (lf 499757)) (node (lf 8523604055) (lf 1098963530759962638) (lf 8523604055) (lf 8523604055))) (node (node (lf 13356032135) (lf 3473723) (lf 7969885233938512265236) (lf 13356032135)) (node (lf 101716168319113) (lf 6420151563962208682000) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026932878448541828) (lf 8264925065921484406828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 108859906113584) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603750407) (lf 3277173) (lf 135253084520516) (lf 25840603750407)) (node (lf 26941189365777) (lf 109960827043856) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928820162573) (lf 117659421818926) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 7969669054559328321544) (lf 15906726093) (lf 15906726093))) (node (node (lf 17044108140563) (lf 963877532842246168) (lf 1044949469739221040) (lf 17044108140563)) (node (lf 135801968418967) (lf 8265006119719660945432) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 9371864833728054919240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421687) (lf 8559955859918876213260) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1204363) (lf 3440925) (lf 828740400520232974) (lf 1204363)) (node (lf 352291) (lf 12080930868) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 900814494748966956) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 891797948437413910) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111943) (lf 3342661) (lf 10067378198) (lf 110512261111943)) (node (lf 15772016811) (lf 8264852992934283558928) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 7527136367765052981292) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 1071964473856475204) (lf 7047274567) (lf 7047274567))) (node (node (lf 1187857) (lf 3539327) (lf 130857453863016) (lf 1187857)) (node (lf 8929043885775664726162) (lf 7526983234382605828120) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 8265006135112823734324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 9127854088) (lf 16040943791) (lf 16040943791))) (node (node (lf 118207768879239) (lf 918823944785068062) (lf 9076689904751377694788) (lf 118207768879239)) (node (lf 1405154423445291032) (lf 810740302507048990) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 9076798001593970114710) (lf 107762542403652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135256306679992) (lf 127552744914956) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 675621316556144660) (lf 4630814725)) (node (lf 125906229469349) (lf 918841539252813888) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 1008905283852566580) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 827427) (lf 15838961772) (lf 827427) (lf 827427))) (node (node (lf 7379454317793767399556) (lf 3211609) (lf 129753378816036) (lf 7379454317793767399556)) (node (lf 95119232770189) (lf 7379472327789397770256) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 139649520484396) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 1107999867945271376) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059469) (lf 878297594512916496) (lf 8781478931584518651940) (lf 114908697059469)) (node (lf 134702322573477) (lf 6641602569237720039448) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223433) (lf 7527136373262611120182) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 7969876220142187741192) (lf 1990771) (lf 1990771))) (node (node (lf 48929945346069) (lf 105564391891008) (lf 936857582734803014) (lf 48929945346069)) (node (lf 101716973658265) (lf 8264916051025648255006) (lf 101716973658265) (lf 101716973658265)) (node (lf 14564270233) (lf 1107970729612066824) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634616894) (lf 828739301008605196) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764803079) (lf 3244337) (lf 972858889278455828) (lf 4764803079)) (node (lf 127005338443943) (lf 13690830915) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 13691584588) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1098968479434702884) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3178857) (lf 15838576688) (lf 95117487743115)) (node (lf 61026049777679) (lf 7379508356586416799760) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013001) (lf 7896026214343152943150) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908937) (lf 630578723212591112) (lf 1908937) (lf 1908937))) (node (node (lf 14161207443) (lf 734173610880778264) (lf 7674737338654227218470) (lf 14161207443)) (node (lf 34638441930791) (lf 7084360455804573614104) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101206673) (lf 8265105215404137693238) (lf 15101206673) (lf 15101206673)) (node (lf 2007221) (lf 78074720927756) (lf 2007221) (lf 2007221))) (node (node (lf 119307280490633) (lf 900814494413422636) (lf 1071975467160813656) (lf 119307280490633)) (node (lf 1548467) (lf 7896017198347805163550) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1098963530625744908) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 7674737324360576057356) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3457297) (lf 107761669537806) (lf 286739)) (node (lf 1288081174635470870) (lf 918841538044854318) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12685058221) (lf 7896125284738862252062) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 747682760227078164) (lf 8523603999) (lf 8523603999))) (node (node (lf 40133852274697) (lf 3375425) (lf 8707836061681529323540) (lf 40133852274697)) (node (lf 828755251310133384) (lf 7526956208386795044880) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118210990497927) (lf 7527082324569524437036) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 130852286480432) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 3309943) (lf 127556637229126) (lf 96216999387275)) (node (lf 1369121227842879504) (lf 8265060158517142978576) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 100344827939109294114947084) (lf 9371909855430677545006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 90169080578056) (lf 15906676941) (lf 15906676941))) (node (node (lf 30238650327059) (lf 107213659291678) (lf 7305793459875714990136) (lf 30238650327059)) (node (lf 135801968320663) (lf 9371846792941266337816) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 8265105225299742343240) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372058511608756486326) (lf 82472767504396) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1597587) (lf 3359007) (lf 7674737325460087685134) (lf 1597587)) (node (lf 1400995) (lf 1144021519816441908) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 1144008874627416108) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976316444752) (lf 1071941933532561430) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 92919001325701) (lf 3293511) (lf 8560172038198548529174) (lf 92919001325701)) (node (lf 26941055131661) (lf 810740301567524880) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 9371810775139363586092) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 107760730464324) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175854089) (lf 684626312694005776) (lf 15838740588) (lf 26939175854089)) (node (lf 29140480991253) (lf 9371657641756916432920) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436399631) (lf 7896107282434980642868) (lf 5436399631) (lf 5436399631)) (node (lf 140203773452463) (lf 828737101985349640) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488007) (lf 13087522846) (lf 9076734940747651481668) (lf 100615985488007)) (node (lf 101717107974313) (lf 918826693564137502) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106505241) (lf 698140414741495816) (lf 48934106505241) (lf 48934106505241)) (node (lf 134155989614776) (lf 135249326424076) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 101165002326036) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 963877535526600768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806492703664571351088) (lf 963870387090407478) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 942187) (lf 1269888) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3391835) (lf 101166210285606) (lf 9597722763)) (node (lf 1062944631225090188) (lf 9371720687753653223440) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035271) (lf 6715425586424339398702) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760200) (lf 118757658722392) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 936828446616682632) (lf 878307490117713936) (lf 8781532974780047196196) (lf 936828446616682632)) (node (lf 103915996881045) (lf 94568200896536) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535388905489) (lf 9371810780636921724982) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 7969885227341442498568) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759285257) (lf 112163273637964) (lf 9076843028238220197958) (lf 31337759285257)) (node (lf 12953526441) (lf 7084333437505344225310) (lf 12953526441) (lf 12953526441)) (node (lf 761931) (lf 10403020812) (lf 761931) (lf 761931)) (node (lf 140204243271870) (lf 1044912086343614476) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 2617434119) (lf 3375413) (lf 81372450783252) (lf 2617434119)) (node (lf 100617059360903) (lf 14362001475) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 15033761888) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 828753601303609382) (lf 1925283) (lf 1925283))) (node (node (lf 112711552868493) (lf 3309929) (lf 107764488110136) (lf 112711552868493)) (node (lf 96218744414351) (lf 9371756716550672252944) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560226109437932765320) (lf 7527136368864564609070) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 81372987424776) (lf 7449976939) (lf 7449976939))) (node (node (lf 3556974613) (lf 878296495538143256) (lf 936849882931986480) (lf 3556974613)) (node (lf 30239992635415) (lf 7896017195049270280216) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 109964048269376) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 7305550241306580729868) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972861642219094152) (lf 918841537910636588) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564843) (lf 7379517371482252951582) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 698140415144149006) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 7969930265536739541004) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 127552879132686) (lf 1138821)) (node (lf 122606218043535) (lf 1144009971319816227) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592311) (lf 123155906297886) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 936833944576983060) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205143286557491204) (lf 3506497) (lf 10066722838) (lf 9740205143286557491204)) (node (lf 1044936279962468488) (lf 6346391609265000529936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8486466154191170060422) (lf 9371756731943835041836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 891813891691561016) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 3219847) (lf 118761215164496) (lf 96217938911371)) (node (lf 3691421747) (lf 139647641436176) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 100067638165556) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 107761266884616) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546404981246148614) (lf 783713201077731358) (lf 8560181064089500958776) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 117657945423896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 123158993305676) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798361) (lf 90169349013516) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 82473304375316) (lf 1409359877)) (node (lf 10773348927599370608674) (lf 12215148598) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114325175) (lf 918829992770109486) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095064) (lf 1269808) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 110511187435657) (lf 3359055) (lf 8560226081394077073430) (lf 110511187435657)) (node (lf 59926672416805) (lf 11275468816) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745221) (lf 8265042159511796252716) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 1044943973456347206) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 92369916657680) (lf 16375611508) (lf 44531361882121)) (node (lf 64325255864341) (lf 819747501359153176) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322848423588385046542) (lf 8265060178308352278580) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040927441) (lf 1044909887320358920) (lf 16040927441) (lf 16040927441))) (node (node (lf 7895918115861830975622) (lf 1144021518340046878) (lf 8781623064364780814404) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 1144006674933071902) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549287205854838808) (lf 85221278351368) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16376496348) (lf 7305649320498383061004) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 118757188632596) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 918844280247222339) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953567420) (lf 12886278208) (lf 12953567420) (lf 12953567420)) (node (lf 106994141370981130044981282) (lf 828752501791981604) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3318163) (lf 135251071254566) (lf 1155085)) (node (lf 1433647) (lf 7379481334988652527632) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 98967723868206) (lf 128106595147913) (lf 128106595147913)) (node (lf 197919140266056) (lf 1108013062084804712) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 114358941221000) (lf 918813493921341456) (lf 891802894763343908) (lf 114358941221000)) (node (lf 9002857885867424759956) (lf 6641611576436974796824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 9371846809433940754486) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 936823497874341896) (lf 2007157) (lf 2007157))) (node (node (lf 10330573011789929414664) (lf 123158389915744) (lf 8707836094666878156880) (lf 10330573011789929414664)) (node (lf 516157) (lf 7895990176750040891422) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 85221546786828) (lf 1827037) (lf 1827037)) (node (lf 70927023611969) (lf 7305739392490930634764) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 7305793440084505690132) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 17046986878) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940559313576148996) (lf 1144037461929738336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 972868789379727398) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046280383705464964) (lf 3244397) (lf 129754720993336) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 8264961079325340647440) (lf 131403384938639) (lf 131403384938639)) (node (lf 630859) (lf 9371810776238875213870) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 7231790284410349322248) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 878300893584719896) (lf 972885277557686320) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 100065759117336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 8265060184905422045248) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 6051198665889813790732) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850651272) (lf 963864889196724268) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1400987) (lf 8264961087021922041886) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 85221681004558) (lf 1843421) (lf 1843421)) (node (lf 3227913) (lf 972854493916626956) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 9530507278) (lf 1138823)) (node (lf 999903581552459918) (lf 878301994975412276) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 9371954882630858309662) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 738675561106538518) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454791) (lf 3195205) (lf 127553416003606) (lf 92918464454791)) (node (lf 11745468587) (lf 7084261372214724771856) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 7896026213243641315372) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 891820488761327684) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783705509597364358) (lf 3408255) (lf 13959692368) (lf 783705509597364358)) (node (lf 16308936883) (lf 6420178589958019465240) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 7379562419573154644020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301511) (lf 819741998096760862) (lf 7674737355146901635140) (lf 87421443301511)) (node (lf 35737953558581) (lf 9371909843336049639448) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 123159664394326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580601) (lf 107761535320076) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 7231799298206673846292) (lf 2483134469)) (node (lf 99517413531813) (lf 1144014371850010678) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371810785588483047582) (lf 1144009974139043886) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843877) (lf 13288824902) (lf 843877) (lf 843877))) (node (node (lf 7379382255801213173892) (lf 3539279) (lf 101166076067876) (lf 7379382255801213173892)) (node (lf 90673421238059478307651620) (lf 6420241635954756255760) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933703852041) (lf 8265060173910305767468) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 972891879123910736) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389073414974177288) (lf 878296495001272336) (lf 882795691481890852) (lf 10035389073414974177288)) (node (lf 93091568025198314593337364) (lf 11275534360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 139650057355316) (lf 1712209) (lf 1712209)) (node (lf 130857723298000) (lf 7674674271766769500168) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7896026205551422750854) (lf 107214062026798) (lf 1071964472044535876) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 7084324430306089467934) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 936833943771676680) (lf 14564384969) (lf 14564384969)) (node (lf 134156258083004) (lf 7231871351402665394188) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1105927) (lf 3506479) (lf 9933160468) (lf 1105927)) (node (lf 10847144907794593103878) (lf 13423370312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 13423149128) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 972867687720615972) (lf 1876163) (lf 1876163))) (node (node (lf 5167521805) (lf 3490145) (lf 13288128560) (lf 5167521805)) (node (lf 61026184060967) (lf 8264925050528321617936) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906181) (lf 7084369475098456277038) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257833) (lf 5534653800828964536328) (lf 15638257833) (lf 15638257833))) (node (node (lf 10109185075051545919507) (lf 963877532305375248) (lf 8781695104366632828964) (lf 10109185075051545919507)) (node (lf 1499191) (lf 95667712540696) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 9371864823832450269238) (lf 14027432081) (lf 14027432081)) (node (lf 2007283) (lf 1044909888931430408) (lf 2007283) (lf 2007283))) (node (node (lf 119307280507029) (lf 810742501865848876) (lf 9076843033735778336848) (lf 119307280507029)) (node (lf 1007679) (lf 7084360459103108497438) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 936833944040112140) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 7969876222341210996748) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 8781532965983954173972) (lf 11208351879)) (node (lf 128104447402149) (lf 1144031966183538774) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026932878649893058) (lf 7379481350381815316524) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852630117) (lf 1107976778201088038) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3162479) (lf 108864805060676) (lf 1171471)) (node (lf 1071961176664260750) (lf 105562780467216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1053954476615417994) (lf 112161863598126) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429720636300764741676) (lf 9076464691784659927048) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 810731505810817156) (lf 918841536568459288) (lf 972886377069330480) (lf 810731505810817156)) (node (lf 101717107859607) (lf 7379562404179991855128) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 139650862661696) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 7231790286609372577804) (lf 16577781975) (lf 16577781975))) (node (node (lf 156134677839884) (lf 819750800632234030) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362575917) (lf 7896071241543333707806) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 936833944174329870) (lf 794719) (lf 794719)) (node (lf 3457291) (lf 666610813397794830) (lf 3457291) (lf 3457291)))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 91268994875406) (lf 155655)) (node (lf 1302559) (lf 900815587818102830) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 7896107270340352737310) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1107970730014720014) (lf 6376054815) (lf 6376054815))) (node (node (lf 7305658333200028598407) (lf 3506491) (lf 8560181044298291658772) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 6641512492847125954576) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 9371729710346070769708) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 114359611818032) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154370575) (lf 3162487) (lf 13154385988) (lf 3154370575)) (node (lf 35737416622097) (lf 7896107262643771342864) (lf 35737416622097) (lf 35737416622097)) (node (lf 59929625468997) (lf 123156980039726) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726061) (lf 8559964864919107715080) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650343447) (lf 1144003925751349272) (lf 1044953867785797680) (lf 30238650343447)) (node (lf 105015642742935) (lf 9371810764144247308312) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 117661166649416) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310323415) (lf 8781316788803793485836) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1335435) (lf 3473693) (lf 891790796242944014) (lf 1335435)) (node (lf 417827) (lf 12080144436) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 11544100908) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450695256) (lf 936833944711200790) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 84122371432581) (lf 3162439) (lf 738672805482364950) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 9371657637358869921808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 105564659515436) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 1098986071620747332) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 3178881) (lf 135255500439656) (lf 9346855575561)) (node (lf 1482805) (lf 86871619387416) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 9371810779537410097204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 738665114269679624) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782161559) (lf 918841536971112478) (lf 891820486949388356) (lf 118209782161559)) (node (lf 1405158271937331224) (lf 819747501761806366) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1777753) (lf 698134917183275016) (lf 1777753) (lf 1777753)) (node (lf 135256306548920) (lf 129751768203276) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 90169885884436) (lf 9463472261)) (node (lf 99517413499013) (lf 12886237248) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705601592) (lf 1144013272673927220) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 15973179502) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3277145) (lf 135250937036836) (lf 1138699)) (node (lf 130303739076749) (lf 7527046280379342618640) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 8265105209906579554348) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 114359612211280) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059465) (lf 878300893047848976) (lf 7305793448880598712356) (lf 114908697059465)) (node (lf 103916265447589) (lf 6715389545532692463640) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436416017) (lf 105565330604086) (lf 5436416017) (lf 5436416017)) (node (lf 7986913395) (lf 8560172030501967134728) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301641) (lf 109962438402120) (lf 8560262136579375169606) (lf 31337759301641)) (node (lf 12416622761) (lf 9371720695450234617886) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 698136016963354636) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 115457138711704186097745982) (lf 891789696731316236) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1543626759) (lf 3309873) (lf 1044916484390125588) (lf 1543626759)) (node (lf 100616656707719) (lf 13691805772) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 963882481718313036) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1107975678689460260) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 3211625) (lf 15972810800) (lf 112709673787531)) (node (lf 91276186993368266130636814) (lf 7527082309176361648144) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035209) (lf 8264961095818015064110) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908905) (lf 78074452492296) (lf 1908905) (lf 1908905))) (node (node (lf 7748434236364146507923) (lf 878288798956634136) (lf 891803994274971686) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 7379508360984463310872) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229187940496) (lf 9371909859828724056118) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547829) (lf 6051171644292049518604) (lf 16443547829) (lf 16443547829))) (node (node (lf 119309428007061) (lf 900814488306475052) (lf 1098997064925085784) (lf 119309428007061)) (node (lf 1548459) (lf 8264952079822667284510) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1107970729880502284) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 7969885229540465754124) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 3522833) (lf 108861181181966) (lf 548883)) (node (lf 1288081174635470862) (lf 11678277678) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1548469) (lf 8265060166213724373022) (lf 1548469) (lf 1548469)) (node (lf 15101321431) (lf 85222083657748) (lf 15101321431) (lf 15101321431))) (node (node (lf 9739988966106397196292) (lf 3408193) (lf 972858891963138068) (lf 9739988966106397196292)) (node (lf 1044936279962468516) (lf 83572547584016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035945575462789314) (lf 98967589650476) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 134150821412912) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 3342711) (lf 130855172161606) (lf 87420906365063)) (node (lf 1369129474381430800) (lf 9371864802941729341456) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 130306155323595) (lf 9371954891426951331886) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676909) (lf 91268592222216) (lf 15906676909) (lf 15906676909))) (node (node (lf 47830836371475) (lf 774708756708950046) (lf 7674728341350577111096) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 112160387203096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 9371909869724328706120) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896681) (lf 675616913140924428) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 7969930266636251168782) (lf 7158066364012550996100)) (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 819750800967778350) (lf 17114341567) (lf 17114341567)) (node (lf 123710025179345) (lf 11007123492) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 110511187370117) (lf 3391821) (lf 882787998927192086) (lf 110511187370117)) (node (lf 24741897609229) (lf 864783497096069136) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852101) (lf 7527172396562072010796) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 936857584546742342) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898505) (lf 878285499884830736) (lf 135255903092846) (lf 44531361898505)) (node (lf 64324987412517) (lf 774711505085366296) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449747471) (lf 8265042163909842763828) (lf 7449747471) (lf 7449747471)) (node (lf 1144045712696983726) (lf 882780298319101960) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171532423) (lf 963857187447791646) (lf 936856483223175236) (lf 118208171532423)) (node (lf 101717107974297) (lf 11275583518) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287234073) (lf 10402988040) (lf 53332287234073) (lf 53332287234073)) (node (lf 1040507) (lf 9396289548) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 107762072190996) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 1008911880586788928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624304824) (lf 1008906383364194358) (lf 106115624304824) (lf 106115624304824)) (node (lf 876611) (lf 1048699) (lf 876611) (lf 876611))) (node (node (lf 13624254603) (lf 3473755) (lf 108862791794726) (lf 13624254603)) (node (lf 1062952877763674252) (lf 6641611572038928285712) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912455614601) (lf 7084360467899201519662) (lf 114912455614601) (lf 114912455614601)) (node (lf 197919140266084) (lf 118755846742104) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 936828446616682632) (lf 900809545336029200) (lf 882795695508586532) (lf 936828446616682632)) (node (lf 134702322458773) (lf 7895981166252251250712) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 109963377180726) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 8560181037701221892104) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945329673) (lf 1376419) (lf 1044943973791891526) (lf 48929945329673)) (node (lf 12953526425) (lf 7379481342685233922078) (lf 12953526425) (lf 12953526425)) (node (lf 1007709) (lf 9396248588) (lf 1007709) (lf 1007709)) (node (lf 140204243140798) (lf 1062926485121531916) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 7231952420594004721684) (lf 4764917767)) (node (lf 127005875364007) (lf 14362894422) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512800755778) (lf 17047027838) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990819) (lf 882796796832153638) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3342697) (lf 108863999754296) (lf 112711552835717)) (node (lf 131403384971431) (lf 7084369458605781860368) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262138234951729288) (lf 105564793733166) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 6124985639985762959368) (lf 16040960235) (lf 16040960235))) (node (node (lf 3556941829) (lf 783709901133471768) (lf 972878680487821360) (lf 3556941829)) (node (lf 34638307581975) (lf 9371756720948718764056) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309182611) (lf 9371846814931498893376) (lf 16309182611) (lf 16309182611)) (node (lf 13798700558169410289718) (lf 8707502790911056789516) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 972878684850667668) (lf 11544059948) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564827) (lf 7527091324072197799966) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 10403037198) (lf 794717) (lf 794717)) (node (lf 3383707) (lf 9002947933666353479692) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 129751902421006) (lf 1204357)) (node (lf 855771350710796430) (lf 1144009973803499566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 139648580960286) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1044920335634071572) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205143287027277830) (lf 3522881) (lf 101165136543766) (lf 9740205143287027277830)) (node (lf 1044936279962452104) (lf 6420178585559972954128) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1035945575395639430) (lf 7084369473998944649260) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 936849887965347896) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3416479) (lf 127557308317776) (lf 96217938911367)) (node (lf 92487031301390908245950482) (lf 9371954874934276915216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323533) (lf 7896026217641687826484) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 108860778528776) (lf 15906676941) (lf 15906676941))) (node (node (lf 87421443301523) (lf 878297595452440606) (lf 8560226100085774745656) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 123155503644696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 139651667968076) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577798329) (lf 91268860657676) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 6051207677487115059220) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 12214362166) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819226783) (lf 11678318638) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095056) (lf 1007664) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110512261177481) (lf 3408207) (lf 972859991474765846) (lf 110512261177481)) (node (lf 59926672416781) (lf 963862688898400272) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166948361) (lf 9371846803936382615596) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 1071965573368102982) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 107213659176976) (lf 16509829238) (lf 44533509398541)) (node (lf 64324987297813) (lf 864783497632940056) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054862) (lf 9371864822732938641460) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15906709713) (lf 74775381016584) (lf 15906709713) (lf 15906709713))) (node (node (lf 7896026205551489900690) (lf 94569275613228) (lf 972885280242204740) (lf 7896026205551489900690)) (node (lf 12953526455) (lf 6420241643651337650206) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438467608) (lf 828747552714588168) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16376496316) (lf 7674584201973245181964) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 127553281785876) (lf 13221666949)) (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 12953567416) (lf 963875884648546368) (lf 12953567416) (lf 12953567416)) (node (lf 1892581) (lf 882795697320525860) (lf 1892581) (lf 1892581))) (node (node (lf 3020005387) (lf 3375457) (lf 11141120038) (lf 3020005387)) (node (lf 26941189349415) (lf 7527055287578597376016) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013061) (lf 7896017207143898185774) (lf 119311039013061) (lf 119311039013061)) (node (lf 197919140249672) (lf 1108016360619688046) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1204243) (lf 918841536031588368) (lf 8560262117887677497380) (lf 1204243)) (node (lf 9002839869819446395028) (lf 6715398552731947221016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912724066449) (lf 112162400469046) (lf 114912724066449) (lf 114912724066449)) (node (lf 204517015437364) (lf 8560262102494514708488) (lf 204517015437364) (lf 204517015437364))) (node (node (lf 10330573028832560988180) (lf 139649252352126) (lf 8781623070961850581072) (lf 10330573028832560988180)) (node (lf 499763) (lf 8264925058224903012382) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 828747552983023628) (lf 1810643) (lf 1810643)) (node (lf 211114890608704) (lf 8707691942095406694412) (lf 211114890608704) (lf 211114890608704)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 7674728321559367811092) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 17046683715) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512599404548) (lf 6641611587432091074604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852597349) (lf 1044926383417786406) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401546) (lf 3260781) (lf 134152767569976) (lf 918828891648401546)) (node (lf 855780147877691534) (lf 9371765723749927010320) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 614411) (lf 7527172397661583638574) (lf 614411) (lf 614411)) (node (lf 1071986469458493610) (lf 7305577260705321746440) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 810731505810817156) (lf 878301993096364056) (lf 1044942872669356080) (lf 810731505810817156)) (node (lf 101717107957927) (lf 7896026202248525037592) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 9371864829330008408128) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 6124985642184786214924) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302683) (lf 1008900885470511148) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 9371765731446508404766) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810637) (lf 828747553117241358) (lf 1810637) (lf 1810637)) (node (lf 3260681) (lf 1062926486464200716) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 738668407435853838) (lf 1204359)) (node (lf 8191210140077751713934) (lf 864790095440904244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 783720904437121068) (lf 4228309023) (lf 4228309023)) (node (lf 70925010313297) (lf 747682760361295894) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 110510650499207) (lf 3227973) (lf 130851950936086) (lf 110510650499207)) (node (lf 11611234443) (lf 7379409277394614468624) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 8264961094718503436332) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 936856485035114564) (lf 1892455) (lf 1892455))) (node (node (lf 783713206245908618) (lf 3441023) (lf 127557845188696) (lf 783713206245908618)) (node (lf 12282388627) (lf 6641539518842936737816) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 7527136372163099492404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 129751499767816) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615985504407) (lf 878301993499017246) (lf 7969885260326791331908) (lf 100615985504407)) (node (lf 31339772813337) (lf 9371954879332323426328) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 139652339056726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443449529) (lf 108861046964236) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 7305586274501646270484) (lf 4630618117)) (node (lf 95119098552453) (lf 900825483422752832) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 900818892795478068) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 13959913552) (lf 876645) (lf 876645))) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 108862657576996) (lf 7379454313395251101828)) (node (lf 90673421184014633310388236) (lf 6641602564839673528336) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729796874249) (lf 9371864818334892130348) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1044949473161969744) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750796) (lf 783705503086960656) (lf 891802890870849572) (lf 10035389090457605750796)) (node (lf 93091568025198314593222676) (lf 963862689435271192) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448841) (lf 8265105214304626065460) (lf 5436448841) (lf 5436448841)) (node (lf 15973843152) (lf 8560117987306438590472) (lf 15973843152) (lf 15973843152))) (node (node (lf 1253401) (lf 98967322124340) (lf 8560226107782356140102) (lf 1253401)) (node (lf 106115288703145) (lf 7527046288075924013086) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564384921) (lf 972862740790706184) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 7305658327697637818380) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006706695) (lf 3522863) (lf 738671705970737172) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 963880284506996808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 581699) (lf 963880282695057480) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1044925283906158628) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 3514795) (lf 13959299120) (lf 42334217707533)) (node (lf 61026184060943) (lf 9371729694952907980816) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502109321) (lf 7379517380278345973806) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908965) (lf 76974940848136) (lf 1908965) (lf 1908965))) (node (node (lf 10134659219) (lf 1144003925214478352) (lf 9076870031144286797860) (lf 10134659219)) (node (lf 31339772796967) (lf 7895990173451506008088) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 117659958689846) (lf 15101206729) (lf 15101206729)) (node (lf 16443662517) (lf 1062924287440945160) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462601) (lf 819749701120606252) (lf 1098992666878574672) (lf 101715094462601)) (node (lf 417835) (lf 7379508364282998194206) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 972862741059141644) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 8560172032700990390284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 9076680871163843870740) (lf 13355835527)) (node (lf 101716168335497) (lf 5829855753602429288464) (lf 101716168335497) (lf 101716168335497)) (node (lf 918844288368394372) (lf 7527055302971760164908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693637) (lf 91269868027942) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603766799) (lf 3285391) (lf 114362363281476) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 8265006115321614434320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679437) (lf 7896125293534955274286) (lf 1679437) (lf 1679437)) (node (lf 1639370194860736556) (lf 666607520231620616) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 98966046916740) (lf 10939990040) (lf 1044943972181000240) (lf 98966046916740)) (node (lf 135802102669479) (lf 7527136356769936703512) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 9371909865326282195008) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 7305577262904345001996) (lf 16577781943) (lf 16577781943))) (node (node (lf 156136825323532) (lf 819750794189783086) (lf 156136825323532) (lf 156136825323532)) (node (lf 532541) (lf 8265006123018195828766) (lf 532541) (lf 532541)) (node (lf 8523620447) (lf 972862741193359374) (lf 8523620447) (lf 8523620447)) (node (lf 3195149) (lf 82472901722126) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p39066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d406043978d8601e424a4395872a0fac1cb535b808e050c99052c784424b1a9a6c22326994d66111836904be4ba436a53578f9e1cba485c22305b609740848849100f242c40353558b2a12529a9c017002606ca9a8c01303694d3e111825d25f202529a6c6a700da097a247c467091d4d2e47f881aa6930a2c27480c286b701fc249435786b60f941ab5247810a491a9a3c1a10c2e167a9a2c593091d4d0e2ea9341886a1f3a0ddc1bb209a073c87841bb839a074c82a41b78376007c0db52978ef64a5a790ceed1e420cdc786533f84520144126533d88321804956533ba676415487881c321354cee99d904d039640d299dc1d1038a425a99cc15f02ed4cde2af85c10c714cd61f187d090a7240442953338d4a1b4a998c29b05d14cbe34d8254a65b0334078421d87d20f8c309821c84ef10cc21b8276a6572c8c58f839d16414ca6218838ea64f222c4774237844200f415c8236a64b198c334872f0e794c8e0668118a643033407a531f885a4c52912c1f7244a17a298ec22b26371b1413b463b879a031231cc63b0baa18e298cc92511130f8444c8888a62f0dd448f8877922221da98ac3cd089d4c4e0fd80f2a623239c481c91512054c3e066811aa61b08b414f802ea6170da412f53098856113a983c0210ce14c1622f807109154c0e41f890591fe2412980c31907ed4bfe1f483f505914bf611586c10ce14bee12f92f9a41e1fc297bc1650b1a15c297ac27f0d8201dc13952f380e60542771c13702723b8a978c093107720ec977c9150fe54bb6474886592162192975c6d104ba4ba690788e490c3244c43052e781264b9645389130fe14b8e14e82f6a5c3119426f92df809a120a96ec6710e9e17a2222c41708894b6e1ff844688e7117423952d9807a01147be52d790724b5648988a6a5a7176c2f3851ea5a3001407152cf844208da966c07501794b2e22e8679096211ca964c80110791d2e3a585e8a58f0cc433d804104714b1633c84b50da54b0e1d28845122621e2960c29d01a2046295fd2bf026e04a480852bf9eca04c47d052bd82be05e295dc1a10c2e087a07dc61908761f4207bc0f7002a03ea95cc54f027d48562199214a55b4ab4313478b8c2a1e2c3e752b7883e061c10652b58846041c10752b38dca15543a152b1885e1dc43e752af8c524ab622492ab91ba237c44a421b83ee086a954c42f0fa111663f3883088af17dc3dd41818f721eec3a486910ce105ee0bd801703010d2e114804b0d320d2c1428252818b11641f184568187031400980c2a54f015c23f52a58fe61f7e00887df0fb94a8e37984fc892f020c24b52a18ee21f3c2ee8752a53f18a43e3929d9232235a40fc911103d125e23385990d86125a94dc68d08f949d6115837d050209d2045c0650266022c86e52738cf608da045c13300c2022c84a412188ce49d2045c08b02660494031805f00ba402486590e705ea0482045c133026a022c86f4121a4a61b1c23381210362125a045c1330116018c02e90cb0d8e49e493690e309861a8493990daa5330ef43d55297886a1f3294ac59309294a4e35086d4a4e700240009272a5230c841fb528f86320e42946d27d10f5231e48988e48fc71f8c46385b4a517057c0dc487d91fe21f2248c46709214a26232822900b200ba943c4c724ed4a1694086d29027245440948fd922623f2941ce030bd14a0693e88e6a4ff1a6c02c848091472354451527d922a20ea93dc39d166512462ca84cb092149e626692778d7249b293ac59509961252421c055069e05f23f2c7e5108549ce33c86d3247a11d2938c8ff118d49be2338490a4db119c249526b8d8e0be2930c46724c149a691d8df48fdb20dc31487ed11c1496e1f382fc905b496c41652678e3a0bf2932c535241b1fa441948bba41a22ea931c2770d821b143e952618d8e124a92fc22b04ed49760af81b2916b22d492dc91b11ad496614e82fca4af119c24b525588ce1b1c24b525384561b1c13b489f913e20064858800a4a3102c22a524f8b8a18aa926c3cd079e2d02925c91b1169205647f881491eb242c47a4929921624a2924c9151139491e3638274917f246c45f48c1904623623f4c7e91175214648b88508fdf1fbc45a85388fcf1f9c46052459146235442052438dd613ca920c8711222209291fc6d3247b227448a88e6a47707dc0fd811aa4730a7417c52378812113a91ac3cb089d48ce1e091f6a4630e641f88300a45f08b411783f6a45b0a74167522b88221c6c3de5219882a4862914c7e9101a04fa913c88f1047245c411522582ca086a437c91710dd488e234846b0bd1253e4a9894f005d488618c921f853a10341fb521d820e2a7a90dc2e907be0dd290cc31506e9485e1dc81f2a42b07dc0cf821aa4271a5c24152119072483e4898844823f047c00e8120912f1fb444b485f8fda217a906c9011241482e17492099242216e480885a90af246c42b520782be00ba902c1f70439480e4469201923620b28ffc923106b237c41a4919923624628fec3e5072147ee2e68536a3f30efc8fbc407089d47d622491f39232246c44651f1882e0ffc181844901b6225410187eb8fd620a28f7c0db040647b609f880b9046245c405444d8bfa18a2225c44d07aa112a8f5c5ef07fe0802316c60108320832315c0b903e9172631685c90c5547a61d084150895) (ReplayFast.packedGroup 6 0x452e252849b22954e4e3498480a6f3184c902536d8d8209ca8a8d36d22a2126c8a4536d895e128c8a353658cf24cca9b1c6750d9d4d3e3638494a5eb1ae424a52eb838a4e7a0b2d22302c949ce039926c921701a4485526380c64d3a90cc4ad26c547be20291ee92371a9c97549178cea1b4248ac6a727b5244e0389378922308ac931490188ca4fb246fc4a92779237602f93c491ab018c9bf464580da1912469c46526d923460389392919f117c9b248cd80e24e9a465c22124e508d611082348477088411d4233844208ca11cc221047111be22e846e88e31174238447788ba11da458c39d2431096611182588917117c245425d8446097212dc22304b51f263d787c88f8b1ebc3e247c38f5e1f0a3e3c7af0f8d226625a92f4906f226441b482b913220aa407c899101d220646f888082bb237c0ae488b91be2372434c88b10d11fee44587fa915b2354456480391aa200a065c901019522be48088b0901b24044064871922221c2435c91710d51f8648b87e0910f245c45748839236220a43ac91b10e90c5e48a83168fff24543ff47db92261f6a2e9c8d30ba5221646785d29107232c2e9488191a2174a435c8cd0ba50f8644383e09023220c1f047fd910a0f823f0c88107c10c5e435831682bb20440ae40cb8ffa032a008c7e100211f6e3ed8010a7df1afc247534983d24d229c1c07127050d6e233835a84ef08ac13b532f84524cba11bc681046d4bde23592f6a66b184499a52d980824b6295dc1f725754a8e23492a2a56b182c95a52a788ca4a9a91bc42b246d12460418490a537119494d4121810604820b3c1f902cd0a9e11682a684e708ac1394271845609c227ec46909f90956114825484a708a4129424f8452093a128c22904a111fe232847e890b1194242449588ce1252192c22f064915c62358570849b08a4126421983ee086210fc1f7043d085e0fb821689031194240447d88ca11f22ccc6c30b3149d604092748f1710d43c55253810a494a93fc46524fd48ae2fb922aa7db145424053eb87e20fb41c853e9832e00ba9f3c6c527cd4f7e25a93dea7cf1d243c6425f8d4e088c9ec825e85a719e491f92f4859b0b341f382d2a71f13249364907a7364b7a3eec07924ad1dbe25a84748ca7239c472891512261f7448380110ca61dba97ac04308e9488603c88c78d7e49b21cbc4d308ce164c1cb48458d4a2114463933290531a4c9c742f388624882177c82907c2237c443427584fe01dc11592f50d820bbc1798274914f236431248458446117c42288a704be122c1ae8573037113ee27d852284eb09d41bbc37707ed4bae11182dd25d54f9602684df26b94f8e0dc93e1804a0472366c6770d994f7e02192c527bb48f423a529f8bfe4a7a9edc09927b34ba436953d7802a04729eac22b06fe1b14138538d84564e329a2c6c326894f4e193817088eb117433c8474a78f489c221535988be4f1a3a5c6a726b105963a585e902ca15c29e8c08524a905860b085e8a79f117423a53cd8446097a9cec2230d4e4e729e5c12701254c6e040822b071a4c6a923c22b248d4f2601a81cf01294f1e2bd848aa6e3088c9b8524786fa491a9e2c6a726fd4f0e33c93c18d421b429dfc13301254ef633b9332a71b1b149c653278ff64c9c36853bba64e1fea9dcd2ef01294eb60ac81c503294d560f193ac921f4be404747f98ff20c3446a886692131ae424c926c91c7020c9aa459988ce020c2cc8494903b1ae4249c46700f2124a32ac441074d003635486ed0ede242448789151116238c40e8655001a0652479c91511e54ede34692e0900b244c4025399856e19fc2849398a76b218418653b382460b5418653b1804a048a9d0c22327414ebe0f293ad809203029c0c68d270123fe308863690ff246c43f83e09037206c47f87f6a75710bc22a537f84464dfa9bcc57b08be4de29d4c40f06a14de63599379274f0d9c9c1489d88ba074444e53a588ce1ae426a8492921b08ac92348c98f020e52462c1d90181227602185b5118a232448a88d5113a243423a86410edd4e8e3c085a0890711942415379a6f2122a9d0c25d061e21864308844a73f010c0ac8475032a226c40bc913102d1916322863d273b0d9c12f538f88ca014c9c74099844602629cdc89d122a23142dc53998dda1bf29aac6b908ce13449aa53978cca199c017539585aa04729c9c45f06e24d949c19379a6f222b29c8c4670d12014c263938f8a32120294ac4670d6e134494a43898ee219c21c1c38307120fda985c22b04e91c863e0872081331ac49854097812e000404c538d86fe09d2945c1db25154e062329380a717208c4175389854a0fda977d2ef11394e1e01c92dea70b1ae423384d109254e0602b9380a707088c359825ea4eb1aec93a538189ba120a97dc223038e0d9c97d8096a6ff0b6c12e537d85aa048a9bdc8e50da123be21d861904352136477884ca69b0d9c19a92c32699484e009802324254de646a884aa6ef177c28e53758d7a1e342c8c6690e5d16362c8858d0bd14dce96a88e4a6e30b7412e52df88ba1a0c23a45a388ce132496f45a18b4217742d1536f80ae07aa930c08524c14db63a486970ce14dae34b92e0a6d31194909536786e24d32477c88b11de1b3a7dbc03700663eda9b2c6af0afe122a9b1d33300ca23b49b0c09526bf23543fc535d83c2)) (q (ReplayFast.packedGroup 6 0x5414285551182264de2a87c3cb01895436a828204aa17044c17e550990be22f2a83c50d2a0b22bc413550380960302a80c699049d53fe1be821aa3ef10a41d591f6a9fb0edc06254fb83061dac1c954f984c20bdaa7bc7e90a6953d6347824ea9e7020c93750bf885242fa95cc0df01fe0c1410792b929e3203441952e580c612ac359809525ca122aa77c68728ad4fee542810714fd4a36347804b04a11ff627b84d5034e030227bc4d527f50dbea39833325190db602f812d011d0ac60e694551076025a0c8c22108be1fcc3f8927d241e4b54967938309160ac4155836f06da06443fe87df09ee032a903c07b240d53b609c8096a9d71acc12e54e9a8ae04cc97854e7a6be025aa72c07d22a54ec603d93b10379538e01b813325e252aaa70c0950116025aa6fc2e910b61ff2a6ec6a7214d536e049935f11da4ccaa6cc441018a3142a6bc6110f9d535603f88c6a9a700e40e993b9a7724b7aa68c03527924bbc3b754cfa492533601c8474a9971a6c26b8900a29701f48a554c98d4e1b4a962c6a72589531e08482e3831a1f7a170c67b006e1a9c02f87f30fe249f490788cb047223749f993cd062a100417082e3109f21fc42782c0a98b00d425b93cea987014412854c1897e1b52a5fc3310465525e34d9496a97b1a1419b808f297720ec11c548180aa5202a5cc687113952de13e8252a96b1d3419243a988820ea2a59c69b00b2509aa58c0550d320d3c12954af80a611faa56c4c50905165e2cb9256a95719eca2b54a98d36016424254a7a81e025aa52d40f0125528e35284ad006e528633d858ea93f1bd4153540fa6be503aa4ec67b0d424a14a2b53c18cf64f029e5c03300be4f2aa4dc15f069205f2923c279248d52662ca84c5269d525e02c84828b1f4c9c049458b8b1e162c2f44815902a08e2a4ad35f11da4a4aa49c1d3012d52462618900a91f1a1c9e7548d8d0e11cc96784ff05524c82a45c68d09b22402a44c0592851521e02b93689203014c480542984fa50a2a42c68d28c54dc63569370a9070acc0715481850e1a3ca3fc34904a551f60429286a8f71ab446a5473866651caa3cc08324ed51de27f94758d0e11caa33c6b928cd51ae3568033024e51aaa39c685047148f6343923ca8e313e437b546f86320e4a946d28d0749205640a8170a8db1ab4031812f28d70b94a34c09325f20972a33c4cd06b551960409428a8c7131c24054618d8e09caa2fd3d70179517625286d0a59b0784966545b8a06316a91fd23f08e551660398143019a457aa2bc03d05664b3aa2ac043066208e2a29c06d06ce4f32a28c59527f9513e34c8252a89b4a0436a544ba77a239aa24c31908620e4a976c30d25da1b52a23c5d50b3d5116206922ca88703b4290419b8336059aa20c2db186550fe03a81df018150f6144804b00ee50a2a1dc68f04a150e6363938ea86f011434393cf066250d645287e5047150ce25a942ca8631a9c9b6542f8af6128c245542d8d0e4b3c92293cea8574a1446554298d761a3ca13d30b04e6094c1798250a84b1a6c1294185830a1f6aa11cb071516062454f542186062a0a455c69b04a11f8e861857b0fc622aaa0fc07503be02ea126c04b0499507633d9284a77b49f411c539f80f2135405f483fa4fa239c3674815902a20fa9cec04d09c202fa9cdc39b072a0d9c626536d808a19ec36888e7249249f423992cf09fe0aa49ad50a78cf61b4a44ec045279d149e35390a68a4314842ec85268d5f15ec357836b11394d66907915f270600949de515f8d6601c4907939504b9457638a873ca2a70bd48a6c6c124bd452e17a936ca27f452c6a8513b88660e4a89cc8e72492150c96550c380de4d6285fc3b5089d16c62d89004a0bf214c3fe4c078c4e21ac46c489f854a19c22d8cc07217e16c403b92548b63401460385b08b7319fc064803f056e038c44f84728b6343042d8913900f244ea2d8d39f229a4e7c2d8849922a6134c89f45b18b724e7c24c90c1227e01e426485a7218616c482f45b9a73e1264860913f00f213242dc5153a2821b5c8ab514d89aa42fa89fd13f0dae454a8a3c501259545162fa87b4a287208c8f5437986f206e289ec06d273924569cd889891d71afc92b45b980d214bc8ae92570d861afc8af914d122a45122d8c0670d4e1b5c8a0913d0cf24b1412f88eb24e2450c31085b9031616c2853d1472789417e36b914120be44f236bc6d72789417e35380690cf24b149ef825f11ca0d7490793c5214e4a2c82f541ba492506647386d4a82f10eca0ac619240944ee29792570d7e44eaa09c8e52665504637788d2a81f23b436a46d7a41e1b5a8aec52f24ae1afc8ae53bd86ba06e26a8c03f2779301e29690c097db2fb460381871aa12fb60c5818917d950360c5848aa8172ce4a04cc5f03122eaaa03c679123550161f18398a80701343468480a6e74dcc36a5401850601dc05f49158cf224529cfd39f20094ffe1de83948daf239436ac6d70c7a1b529cfd3fd273e43029fec07924dd4fee03c92f4a7f3186410f52e99cb217a2918c431246148f62818472a29748f49f85147a5d24fc2288d14b22a612c48a340cf819e144495153f791ce4fd692493cea78b01a49e253f38d4e09729f8c6790da14fb635f8494a3fb47f422853db855a0cac3f053bd8a064b2a9d3c7ad0e921eaa9cfc52d217d) (q (ReplayFast.packedGroup 6 0x4f0c03295faac9b07ec0fc92892c9e3a9475b86a52c99593e0fd81f925121a8471d964d80664fc4476935f2c97024c0328e3c98fb36bc1bf86cb1c8257ac3998e350df2132c63e923b099638d41fa83e907de0fcc17e964b15622b54af986c724be4d3c0908593072609e41d982c915f20c0c562564b825a04cc6e34c7d83ee0fd41f781fb0aca157493693970d8e0be409195f3186633ec67b8291048608fc6688c7d08065412affc155247553366dd8dc30a5636f2a26c07112354ce62c9925686ff38d40fc81fb06fe4ce46d38db9251251346d853399c6a4ce46ec86d5026600cc47388ed24fa4d7ca5594e10126395c0e981c900ca018c7498e231d3a491c73753399c6a07e40fd9289299a374433d80370daa239c476927d26be08e4aec8327037e07240e78dcb1b92015c99c54cda89a04cc0fd81f92512503c01981f903ee538404981bf03a607240318e551c3a57fc728544da89a52aaa0cc09729c204e46ee437f86fe38d26dbc06509150dfe1bf941b29990dfea0c8da71b6e592c34f86a10d461a9c6e18dc51b660dfc9c6925f29ca09e416a8da91b6204a415992ecac9700fcb24c67927ee1b4aa0cc67928321b4c47388ed24924d7cb248da7007e4f3aa0cd4190d4e1a940fc81fb249249f444c86d511da4d7cb248da71b7636cc6d594ef045636c402a8467005d592601c81d329c25762b23c6ef25f95916232846709dd590e3499638ac8307e40fb8595036958fe33c867b1d020164729563d848e0b22b1dc69309ae58e62898480ac6f12c489f563580ca58ce0e98094a72f07e40fd9396ac6337d42988e8cac5f14c46fa5629ac523a0ab16c7372bd558ae741852b1d0d58a6743852d1be9206e40d8194ac4f20ec047560fac1e08dab12c1370a062b1ab11cac501ba32bab10c4cb118d587e03081c1011d5876064812901c5586e9088236ac3338f424f8e42ac2f02a456381371c7d585624c86d4ac2701940fd81f702460bd46e986b32bd1536e0328675095a536ab08cea31cde018c35395e8ac1f21049af94e0ac1b583475784bd1d61583625384ab1d79582e2399609a5de024ab03c1fb03ee581617a81228b7314242dc5603a4fa218ab00c37d26a557fe1be81b2abfb18041ec55fba776024aaeec1fb03ee5772afcc2df02520c32afbc123250557d635d8272abe757cc16f82db1cf157ce2f385e10bb617946f982dd250557c60fd81f7024557be73782db1bf157960fc81fb2bc957b605b86e909d957ae1f485db0f7557a60fd81f7024648ec16a812528d1579e97c8092abcb0944114865d005d578e20c8446abc307e40fd95df2bc2579401789ed2bc627a2af2c9eb13ca578e29f8e3eabc307e40fd95e3005e27b44dc80b72bc224f2af1c9eb136e02dc49c95e18a8603746ee55df828e48eaaeec1470231576e03286a50b1f19e42c749db83f207ec4ed89d9005d57660fd81f7012e0db4092811b1b8d575e0c4820aabab1b1c04294b2aba7038410155d184c20ee414a55cf8e5249b2ae6c3d10dce07c402a8296ab871c143868670aa0b15042f680e104065414ae1489190ee2242ae5c22d04560bda0d7c5ef2a4d06ae0d581af005d57262ff87af0bde21aaae3c34f2b41571615182fcab8717b4ab655c18e161c0c33855bf8ec21da433855bd8866185c0d8821aab7717ec2ff8d7eab7310cc0cf8216ab6f185c0d08218ab6b185c0d0821aab6710cc0d682168a4b1c4429255b18bde569aad7c5ef2b4e56b64608626ab5715242fe85ef2b4e56a64608628901f203c47043d9841e0b0e4168626857f0b0c1ec82beab4f101406d8202a37f17fc3008c009ea746ac7a984a1237d569613082fa8de31bc427e559d87fa0c0cace55a381660552ad0c69904a9567e21c82ff8ef218543e742fb85fe0fb417d559d85360b02acdc7110a3956661308394ab2b1cacaca559784c24fac17c559588721f42ac9c71f05d156462fa87baa4171c7c90587c882cf15b40b3554b881617d4aa587b8ab1f012405f558d881642faac5c3cf08a5562620587ba84231834213876d0421561e213860d0f8d56162178452aa130ba4a848536ab0710ac919474f8e9e15c2ac0c2ab067149761be808124b908460c987c923fe0842933c0fd24cd217642e82e8aaff0f0c229557d8d2a093aabdc77b0f9d217641a885caaf3098417c55778e22115aabac40b275555ce3959296aae302cc1e8956f8dce0a5aab6c4f50a1955ae2b28636aad309b499447078e1e1c1c338556788361f12ab2c4870b3555860749560aaa71044aa955638b865512ab0c0e5005d557e3f48536aabb177c291555b8d26120aaacc0ed02a9555e3088634aaab21dc41855538bea54eaaa8c72b08720be4aa7c07d05f9553648c87c6aa9710bc30884530f261f3aaa4c4092755551e11e8352aa8b159431c55438bea546aaa0c4f50a6d54fe03e802eaa7b0f3c062553b8e261eeaa81c2852a0554e638a80ed059d48369068536aa6f184c90a53198f5e1db418a9318aa6b10a41db8452aa67102ca8c5511886e5442a98d1ff041d54be361848eaa5b182427a9524aa571c7c3e355298c16064c24492650421549e0b68200aa4b1f1c45d8536aa47041c29b552187da0b2aa8fc3c3018954763b287b8aa37183c2dd8634a6334c643e4551988561152a8bc76d0f89545618a887eaa27) (ReplayFast.packedGroup 6 0x4ece0328dc503f607e49448471006638d4a4a81852cb6091caf580930a561fcc3fa87ff10ca58749d995f784fa57da9d9c5e71b8a176c28f8e3503f607dc55993b3029d598e8a58e6eabef1cc42f383f50bc20fbc2ed85e503f607dc17c95f69d3714ac75244719d361fcc71a82b300663714af581852cb6091cb31852b08e259963988e6288e314ac01981f903f64a2439884711d49598e15981f903f6396494484711d393a6e71a82b305523714a4a81852cb6091c74d806500c601847388e591c4a09f4af2927500aa3a5470981cd012d3a6e71a80331b8a52540494dc19cc63a6ca408e18848f07e40fd8de11b823afc7598033292a129c0329665048e0acc72f92891d4611c43f98092848f37846e08ebf1d665254b328065094e00cc2f381f90bb607ecb338e5f04524a2428f84ed1d4632bc52b802f00aa091c70b8d2902da598ab33d66500ca129c01981fb03ee14ac04994e91da21fcc31e87ff2c3a3804af4812305ea39dab32c065094e00cc0fc81fb03ee140c75192891cbe0acc04987f510ca14b49d98e00acc702443f98471a49211c2b2dc1852cb6390a964c4b3259159863ae8752acbf08acb2b565dacba3a842598ebcacbb12dc25e8e9eacb71b9493b56599d26074c75056578d120fcc2f286ef0ce21e743cb8752acab1cc46f1565381264be49b856518e6257aab27c0571c29584670a81cd1d2d571e73984b31cdd243e031890f26e14d1676084b31d49454e01991531ce639bc72892c9a9de491491e51538066018c04987f30fe249f490793711cc653bc7524fb782962aaa6e2c1852c5a390a0f3c1f900aa0d240f381769b7f135c23e4db99cf239c42988df29b670be4af84db1806600e46ec4da98d0e53a26d3d2c901c5285601b80331ba124ee02a95c6892315cc6db4185abd61244399818486ff1264463837f098212e4256915286ff36ec24f8db8830b57ac248837f093238d40fc81fb1b561a4c94481851b4e36c46de82b3007a52ac252883d1b762004a6a8da92c3a13fc23e418587d20fd40fd81f906fe36ac94482c90922126471a81f7098212fc25694951d7a37747db90c11d5e088415994ab29aa4fb441c8841029e37f42ca935f12762a54064805f1c4e06141b6449186fe07e40fd8491142a4a246d5cdab097212fc74f4dab9b7a12c46dc4a1589220dfc71a81fb03ee28546d38dc31b6236f415994ab026e20f443295f9061a36a416a8155023128560fc81fb098212e425f84ad292a3a7c75e8ddd1f6e3b048608eaf08ca0acca55883d108221949af830d05ba39cc1159499005e389c02b961f1c2912461bf84991c6a57ac2488a15097212b46d58dad1bb136ae3298e4724d636b472b8dab1bf136b6349851308f936ae15994ab2c0657e2329c5e70bc2176c2f292e90ca63ada50ac4911c6a369c6e18db10ca71a8433d883f295512461bf849903f207ec9448a151b4e370c6dc86a1093e12d46dd8dbf24d636a40fd81f90452119c01780551b5603249448db9007e19e422e9345092249bc9368dc51b5a15cc363806702b236cc36783710ca528660708abc942b07ec0fc92890452126471a83f50bc20fbc26084b9095a3a846ec8ea51d3a00cc0998467005e0154708926b05fa37e4064805f05be1f447558467268a12447548e230f82587c0ac8a19142a4a92935c3f507de07ec0fb812324d60d6aaecc5311bf14ce602f80611bfe04846f652e7a41e23728a9cea12c423a726e4d2e71b6d31f6b208e2286ff38d46d7837f2bd607ec0fb8c7d292a372401993392bb2454c352806529464304295852d1cc637c4af4812305ea39428a9c6cb0bce17842ed85e525d2538ca4e806300be018475b8e711bf638948a591532c0b0df414b55db9d3a528c72b55d98066525436585e703f2176c0fd81f72512147c27695d91d3a3a7c295852d1d4a37e4b029610abb300ccaec95db1d5d5766114803303f207ec6a88503227e229452b8c5b0d4a1fec017824329c20154694816d1c254ce66d795eb1c6a0dfc63e8dc90d96179c0fc85db03f64ce475e95d91cb64a24750851f09e6140c6c155d9a9c65274031805f1d9639d4b038dfea67357ac71a837f1b5e31f46e494952bb238bc63e95eb1c6a36bc1bf8dc92c9e5254aec846703f207ec1149289005e015499c8ea51c224a4c01988e711da49249af94e12c3e06fcb209650a673119c019933911ce23b4924935f2ca63544a70961f037e59047135339a7864fc434f86a326723b5ab27d495281e593ab29c1f903f608a4944802f00aa38546a88e10aca307e40fd8e1d1c4e4a246a88e22ac9f00cca7093cb012606fc03180612c82387cb038decabb300cc15994ab29c620f4420805f00c221949af830d29c20b540df96412be237b26e4d4951bbe593c6e48dd1006e503caec8093037e0184b294dc9ac9e119c0fc81fb04521a54944802f1bb200c402a8dc92ca25764b0f81bf2ca759046e556518fe64d7c92488ed25be4f0c9f88de51bc61a8c35386ef1bce374c3a492fcac9f07e40fd8ddb2c9a1a9403292891bb257ee01c858ea92b04e40998ddc98fb36bc71a8c7d292a04cc6e65495abd61ccc71a85e70bc2176c2f295fb2c9a5254974949d1d6d525601980652946024ca4a8e62ac9b37446ed94a380ca528aafdd5eb0e6607e40fd92892c9a37646f18ddb0072)))) (q (q (ReplayFast.packedGroup 6 0x589289fd13f1d46397c7598503007e0acc34392cf0936573e9228472a27f179c2f085db0bca57dcae78d51227e229435287e529564ba2ae7ce9d1cae1a94a0ed41d29553b0e00280ab04565064af795cf1d8657de25284b11d393b0eae780ab08e21c74002822b2832095c7618e9d0a5a598a761c1fb03f202ac1158ec3005e38d4238914b1b9a04dc2f385db000a506428f850302a2255a761d5cf1c6a57bc05585e70bb6001411594190a3e11c48a58dcd026e0fd41f4804b05923b0c6a888a50fca52ac6f8852d1cb1573e71a95ef0156179c2ed80050456506428f84710d8209cc6e6813707ea07e41f481fb08ce00bc02582c92b9e3b0c6a888a50fca52ac7174ec3809636ec7618c24ab9f1264ae755efabd602ac2f385db000a08aca0c851f08e21cc48a58e351b9a0fd40fc83e903f63a8c28195ef08ce00bc02582c91cbe0acc65c55ef9c0214b4759447188e21d0274dce9b1d3957966f082b31cbd4ece6ee82b3218136ee6dd8dd8a71f0ef40d38781072511c61fa83ef01561aec002828304e60bf423892739c7e38f46e2c52b1c8d370e72684411c7111c626a9272815702ac2388da88ff3370c6e6447181561fe400284711c7a11ee26494d488e338d40028e3f08f60fa41fa82c90ff259442f385db0a3e11c46e68e3b1c8612c46e242478bce17842ed85e51bb60acc97440ab8ff20fa41fa847b059238fc0028e352bd64ecc05595f30e62525401e82b32bc252ac41e88411002228c1238d512bdd091e09b8693009a506449c8247016e120427f961d1bf601349cb938eabc3380416d8e76a92b394416d8df0815738d49d983ef07ea0bdc3fc83e908f60b2400280ab0cce276415980e11cb2282c9c792d2815738fc71a93b3026e0fbc1fa82f70ff200140fc81fb08e202ac017545b957a02a460f541983f207ec232804d005d4ece1f783f505ee1fe471f80051c6a376c6e98dc702620b6c23381f903f602ac9cb802f24da26ec05b89408157179c2ed804d0a3e02ac56b8aab0a7e02c456a40ab815602a4619853f18691fe63fc8e3f1b6714b46f74a518a5a37c23fcc7f907d20fd423d82c91c7e001471a95eb0bce176c5288da92ca236cc28f8dc5094a126c7514dc5826e3714761937d0152516c71d537d960603845624ec3816202ac55980e11551371609b81f903f637140174db3826e07e40fd804d005e36cc6e2cdc51c5e0acc12380b7127137164f28dc3856638ba6d9c4992ab536a61fa83ef1b6529462438dd31ba229446f087312c252946359807103f607dc25294dd11ca483c9be825c8ff30fa423d8e3f1c6a57ac2f083ef0bb611943fc8dd91ba6374424d80710d6601142958de30e6237849f888e711ca492493e920f2596232c12e83030a82115431b8a508ff31fe41f483f508f60b242f385db08ca147c00d8e3f000a38d40fd81f7023657846d48dbb8566395a6d4c5030936295c05b89cc8ff30fd4af585e70bb6119428f8e3f1c6a0fbc17b87f91b5257cc3988dbb1cee39bc35284a5227d36ee35982db1bf2126c89f8e009b53283428188638a5a37e23fcc52d1b8d11ee71f81fb03f24a242f385db0a3e00146e681fb03f208a4025802f251238ec2818a6688e3119c71e424783f207ec4db89b9005d0616186830f1d8e0aa4159844121823a5c02582852bc900161fa83ef03f607dc6e2965b000a3abc2388ec1030a0be409185311bf906166e280051b7a596c75780651b8638d4a4a8ddd030a091c1fa81f907d207ec115847b05924304159886305023a5c6dd87f9005e119474f84a11b511fe603287f900ae128474f4dbb9d2e3854b088867ac4e52fa431d0c105663abc11581f90bc217940fd89b9005e218c93a938d0b4a389c762857f1851218e86082b31d5e01941f483f31d2e1fe4b06879b1d860d4c1998c208ff30acc04994e90fe61a1c93e8e9f297e593a23dce351b8a0614b2d82470d7611c41fa83ef04fa09ccaff82fc800b36ec6e180051c6a06146e2965b048e57ac29f87f908f6140c6ed95f72c251fe60028dbb1b8614fc71a8dc5292a0614b2d82472bd6179c1fa81f90bc20fbc2ed85e503f607dc23292890e62584c3fc92e91d6e0acc9d9852f10c6219c6fd927d26be048c119941905f208ac017816d00ae384a3fcc5e70bc2176c2f281fb03ee0194295852d1cc64a0c159812301260b543fc5613ac26376a6e1c1f903f628549448db0800b00146ddd65b1b7611c42958dc288e338d4af581851b8a596c3988246800b57ac71a81851b8a596c12385e703f217842ed85e503f6525423884a7096658346ed8e9d27024a2470992e9056600149d987311d6d4ece0fd81f72bf20c349be8dfa800b00cc43188670ffe49f49af80e3046600140b6808e88e338d46e281852cb6091c23893b31bb5584e2958de2abef14b4b098dc6a76757ac964c52b2ca911c671a81851b8a596c12395eb00664ecc964847108f73a743988e9a88e311c49d983e907ea08c41648cb908ca0fa41fa8231059238d46e2949503f207ec23d802f02aa24e223dc3e907ea08c4164847b19614ece71a8dc5030a596c12395eb0bce17842ed85e527664ba42959664a76711c40198e351b8a5254af581852cb6091c2f381f90bb607ec944851f2766319413e8e7100c6024c3f987f10ffe483cb0e93712bed598e75296631bf1) (q (ReplayFast.packedGroup 6 0x2a5c56a848d15b64b9c6f98ded1c06371c0c48033121d4b9e747852f0fe24b9c73c4e919bfa389c6ee8e731d1e00cc06482db2ca938160108e450dde1a5401186bf0ce201fc041808500ba3a446f98ded1b8e1a9c01980930fe24d7c90788ed26ce1b4470386770e923812748c0851d1e1fc490793c51c653a3e9e58dcc91a7001403f8085010600847228e6b1bea3a2c6ea8e211d0e1a9c01984bf28da4f2c74687f30fe24d7c37786bf2492483c4768d5126ce3a0474888d30d9a3a3ab43c00500fe02ac044968b1d165a340a7968714155a366ea800500fe37d40428e6b00ba0224722968d28d65a1c746568d893212e4b448e80ad1700141f7807f07ea021417b80ab01125a1caf98fb6ad13144c93f5687800a01fcb42ce450e665a0e0a78a0cad0339cc16d8dfcacff14c42968ed10e663afab3bc7331d0d553e0289676a7ab0fd41f793d52a9e4e326ded4611b7959f60d381eeacf724dc974567983b202eab3bc695058e09429b2ce3926ca14c476056758a2e4c4ab39d23b2ce3050c002566f83f60014989871501e159b60098047000959ae3b28358acd301cc74393651be9599e002807300f258a2b31c1cf2431205634283371029596e01993cb019259560c687f0aca30b6c0e3836706da4be412c4dbf8d2e36fab27c0530a2a4c4ab26c3f507d207ec07980f700a20b2ab1cc149008e02fab16c1f903f608ac042802eac4f1a1c02292f1a5e24b3a0c6c223100a483c12e8259021219240c687daac4b12fc35394a0ac334e5c93656178a5a38f2b09c2db15ad5846306820eabe301fcaf8560d8026048a2c7cdab0b1e3a7ab01ce871d824dc473955ff9d6e38b473c80b11d9557be9018446abd7055408f55df8ac6047aaeece8b095a3a0aae7c4b909823a82a4ecc33020e2eaaa30d3651c71516e0429460a833223c22153b58a5e378a9b2c52f23f314b475b4e398bce17842ed85e51bfa4a0c2958dfa9bd337cc73c852f1ce5377e2d681891c51283605583e907de176c5068ab91c6a38fc72684550c422abc7208dc3157f1e7c3dc4a0d8bc2176c31b4a0b83ee2a4c2f383f50bc20fbc2ed85e505fa2aac0838df51bfa4a0caf9852b010a37ea4f1d64d1bc1272ea5596030619271e9dd8916929f041c5d0486185ba4ed49b847f986ce30ba1cbc7790b3506162558912816307242bd92e48157001471a8dcd025204cc6f780731b5d00160588005015638d46e6812910c102c6af58005015611c40c28397016e02c471a83f503f20fa40fd894f005e08a416487f91271253e0558005072e133caf58471030a02e405b84e7093238d41fa83e9125e373471d8e431c7a19e44a782c9138e038449e494f87d20fbc13d82851c66113c71c8071129a0e8412f4397abd60e5c38a83972bd600140558471030a38d40fc83ef03f6272c114869500960a2412a802f08ce253c8fc8ec313b7290418489e8929f119c23881f903f61574761894e939757ac00280ab08e238ec71a800501560e5c6e684ff007e38bc15994ef107a2004b0e8860938f38bc71d898d808a1a1cae794ee90c3577c6f74397815657ac1f483f5000a0e5c02582c90e6611c40c28e3507de3734723898d05fa0be493582831d8621824c6c04b1c5e0accaee8def02520b7ca2d48619c863734717949d1c8d1dbe430876f093e12d475848619d3a3a8c2548ea08edf2afc7594397abd602ac39b8dcd03f607e41cb802f08ce57ac00280ab08e2061471a83e907de1dbc399886104fe09ec228898d1b76091c1598e5f1caa39a424f8441148126366e189e2926f398c2988df090c30fd41f782f92bba57cc4ed80e114191dbe6e681fb03f20e5c01784672bd600140558471030a38d41fa83e907de0aa4164827b10c21dbc74e873305f23a94aee95d890c31ccc2338eb307ea0fbc17c8ed12bba14c4700476f88ce0fd41f7873305f25774af98a09093e39c46fd8eb7278a2184afc4397abd6001405584711c6a0fd41f485e107de08a411582c90e661cdc3e882f92bba57cc4ed8a05142e282c6dd80e11bc2378c6f4849f096a1f046ed8ddf072e379a238c693009a136cb1c418588e202ac0028e3507ea0fa40c28229059226dc6dd876f0566577c1158dd307de572c6e382db13751dbe33382291ba2038406d89cb126a155c936898d138d06161f483f5000a24dc02582c9006211c40c280ab1c6a4d946e68e3b056652ac41e884110ca228c3b78e4109ca3094b0c88c724d6391cafc8deea6cb012c717493783f207ec49b802e931b127c72c493788ce0614055898d126e158c4e48ec3ac3238ea4c6c0ab000a049405f81f7131a15544e695df01ba04046e34abf893a3b22238ce43030b58b4055d5eb08e23b0c05587311d7d02ae00280ab045607e40fd8abf030a012c4e8802e830b3b0c6ee8e35015611c455f914b1bfa04a4360827305aa001486094ab107a21940c24abf800a02ac11594191d863a7c33c8ddd0bce176c28f8e3507ea07e41f481fb04fe09ec16493b32182515c93e88e7157e00bc2338eaf227f127c9b24abfa1823a5c1f483f3009202a470a83512c2e0cc406e8abe9d87179c2ed8005015608aca0c851f1c6a0fd40fc83e907e607ec6e681371d860a0c13f827b059244fc233802f009202a405880ad06a24df4af784b11b763844541816d157d57be7518e5f0566) (ReplayFast.packedGroup 6 0x13fc28b85191d0e4b2c7404dd59c8a0aa416388cb1ca5233e0fd88ce8fb739140fd81250fb600c401c80f30a323a023edc1251c8a07ec3ed80f32cea03c427f85191d0e0aa41638e812596394c45289e38fca232a3edc12500a601447408e5313c6014c74086a51c8a145c743913927e106360848e45031a04943ed8e831d1a37940188dd49bcb3a34b3a962a9bab391402980511d02394c2958e870a2e278e07b82a91196210445184748fb7049472285e70bc2176c2f2812d02721f6c4f192831d8259d4009923a93c71a9472289e314a24c4c07b803100a601441548e570cf650aa4f1c0391ba9270692484748fb7391475b8eaf0a2e59d4b2780f70062014474e82a91cb24f0c94088ca831b04240c6822b13c6270475b86a10fb637569ee93c28fb739140fc81fb1d3a1194029802f0fb60174a5049c19c8a07ec03280930fe64d7c924927d11da37546f284751d4a270428c88cb1bcf0aa407c4de580a611d47524dd59c8a14c429593c32946375402980512bb5375652881fb129e03cc07c81451ba30b1c8604a518a2e146474f49e3845639140fc81fb006200e401b89c10fb614c44a7807d005e1194aed82c701f2145c2958e9e8fb7179c2f085db0bca07ec97487db1d3927060fd8ea50fb6398a4a7c1fb1bf21f6c6f848cf8062233a0c7c1452475063608483f507de0be40c68e831d1a14c40c78df4919f00e401b8e811ca61f6e28c8653858e03e20c7c1f72c56051408f418d831a042472380631c8a07ec9b8891b10c2212c33c82a926be024c01880f90a2e146474d8e9e831b042472281fb1ce239e4a518e51058e014407c85170a5639ca084ce45000a02ac009805d031a042403e807b031e194c3ed88cf1ba639c470f8e7900661a9429580931ce61fc49af92d511da430c70b963b1ce9233e002810900fa063c722818d0ca61f6c03d805d01561a9c46780331baa376c6e5894f1bc6513497d86771bae1e4c6f248cf8d4e001403d805d002602ac72280930fe24d7c90788ed27e6233c16e8e831c4202c4b158e892c764fc474048cf800a017405580930fe60fd41f7807d05f201ec00980891c8a07dcaff811f02aa58eca678ea48fb7001402e80ab1d16378473b8ed10066594a329c0050026194c3ed8e051d651f6e25687da831f39143778005021201ec03e818d00ba004c05587331382278c0c788cf05aa3afc055800500ba0634084807d00f6063c5288de11ba6253c35293f30e92483c6f288e50d992946002805d015600cc04987f1241e0014084807d00ba390c9f98e3293c70014084807d031a008401180ab01123914ae186710d261a5438784ed0ca60a444f18c2501c2316a4e0ce450e661af44e08eb31bb639c47128eaf1d7200cc25f95e726cd2706722894f006627047028e771c56234476a49c1895a52924a7cde11b96374c6f384ad11a1233e0848e450e6602240fb95ea831f3acc6ed8eaf006612fca524109831a04240c78eb31bf6376c72287db281e4f2a402d21d1562098c56a47db897e3abc24c84b92d123a720c7c18f1c8a1f6c0198dc70a6214b46f187331bb91f6e00284ad00ba02aca52426b8cf211ca110c6b311a9063e700967f1c8904260c6800500ba02ac72283f507de07dc97f8a150ca6024c3f987f124fa4b54467845f04d60b5417b826d0102098c0848e8b1cbe37847008e2b044253a415980c90fbe18f45d0818f0915042622f80ab000a017450a80930fe2201496a86a50916253c6f88dd11c3a0324084818f032627043ed494f8156528a467ceb31d06091c4658e5884d7253c055826b119e528c49b48cf9c8a1ccca518a51218109ae0028089052209ac04080ab00ba2854722818d0ca6024c3f892d50fe649f40108e8b1cbe37847008e2b29de53a429888cf1d461a147688ed528223b4a329c005002657743298ebf895a381676484a71d7d194e7598ddb097e3abc3998652929f4bfc0c680050026022472281f72d063814a038fb71d92091c6fd894f183d3b2625684ab09423b24b1d8ea29f6f02ac0c68e050bce178404485db0bca3edcb3d940725fe001402e80ab03ee278ca7182b3129e3802a03d6311d05381604496849b771ccc722418d800a0224042807f031a0a44b418089000a02140c6829107de01fc1fa82f700ba004c72287331d1e36ec73b8e511cd6374c7028e6e9d1f130cb214dbb800a01746dd8e8d1da2398c6f18ea51c0b12e4a714dbb942a4bfc002805d01563a3c425935f012638141728c1f25ce36ec25c95e4a5cf3a2c25c8e809d1f1ab49b8825d11a70b946fa418d800a01fc042808300ba02ac0448e452d0e0a54469873303ce06347468e811cd637d47458dd5097251aa0c6c18d1d1e380c7008df3280e37e2747ce8f0fe24d7c90788ed1c2e2374a3d8ed09c2f39dc73c93c31cdd079e2619688831b391424c96891b6238140c684b92b9e39bc71181e711ba3844425935f2c3d06367028db11bc238ac73b95e11d46032425b818c9c0b380425c8df891a7022400280852d0e0a541f7807f07ea0bdc041805d002602ac0a788d31c0a385c70084bf1bf9385e24c80891c8a385caad8daa9c2f37847158e772bc23afc01980c9097a06360c68ec90fe2079cb0f8e169c0b01fc041808500ba38146f08e2b1c0239dcaf0965a9c0b0174042808300fe3a440fb8e052be6))) (q (ReplayFast.packedGroup 6 0x25c3f987f7249249f443e88cf1d26523c72a48cf80260014029804f00a209ac46783e90bc20fbc2ed84510c6639a422086211af5233e198858f07523aaa36bcea11cb63a64158c6870561163e34394548997179400986b9003639142f0828124ea597c9ea859f24a90dfe0098005009e3822170c8a50ff6025a135ce9f1c2a4304a1b8e96831f004c9c2418d8f420a32090c1cf031e3a82084c013121203a60448e4507ea0fbc08480e9093220a49738e43095a12fc25c8dab2b9e294474e818d002600c4027805106fe384472b8ea524d60bf433d8df900be04b40c7808f121e1fcc3f88e6f24fa205c363934f24a608e4090857306ba05ac0ca8e22831f06fc0e08c7c831b119c72281fb2c5a59d407c8e6f028a0aa416386a71bf2395c46a80372422232a074ce430212022472281fb01d2119c135818f006200e401b80352c5a29440c680f911a637420c7c26b01d20424722818f05c2163c2658e4508ce58b402987331d3d163e08480e904d6063c17084670b1e58b4029804f00a23a044f18125025a48ec6fc458f821203a4135818f05c239140fc81fb0b1e4a2446990c11d823a1c739867b119d163e737858f00c63a046fc812d0dae024a469c69329211b5e74095f3129d0b867228a5101aa07ec009805d010a01fc07c931311a60b1c0928e8f1cae024c6d28e6f05c237e20c7c26b01d2042472281fb08da1b5c0c7801300ba01fc46985170e6659d407c812505520b1c04996271ca652544a748d39d0e234c739418f8dae09ac722818f09971ccc739806309961a9c6dd95e911a737f409695e711b9132eb3b8e44831f1b5c33c846d04d603a4233810901120fd41f782f9031e39ac7438e8d00c6379402780511c1e0a44a688e89099649ac4698c329bcb391428b81f903f659d401780f9024a08a415496271ca5063e2c795f3031e017c4a78dd5825a024a4a7c7f126be483c47693f31c2d063e6f9818f119f018c48d458f811203f491d818f024a05143508e7300c6163a36bc26b01d2119c08480852c5a013c36b81251c6a04b4467923b1bd5233e4678085025a063c35082d2919f119cb168051009e0214b0388cf129e3a1c4e0c12d1bf9253e0928e450a2e588407b82a9129e017c09694d11d11253ea168df0919f383c0968dea8daf042407484672c5a013c33c826b1c8a4fdc36b8e1527861ccc70c46d781d2042433c826b0dae4fd43f946d78cf24fdc36380850126025c02f81cf0dae581c9e1818e8daf017c99c8dfc831f179c2f085db0bca4a0c0c78ec084d703a408486d704d6004c029804f00a2233c4a789c12c0e278c33c93f70da9278e0fb8e571c2219ec75286a10da2239c476927d26be4b1c04b961f1d2606fcb008e229383004c029894f00a2013c2338e4513c6395c7088df90cf6017c04987f326be49f447682390da20cdc35186a11d4e3aa44e08ea493c7004c4a780510a7a119c0448e451baa4b2c27f815301ee0aa46f287f326be49f447688cb27864fc435192df13c53796049805f1bdd37560fb88a524921fec4738093012e4fc402f8061037e1a8c6f68e07071a4d4a4f1ce631cce39944e0c6ef0e921a4497e494f83ee049409c812f261e37d2467c26b0026233c0928139025e49a2467c10904d6013c00986d701d2233c049809700c601840df8e0d1c3e59040e78e74919f0424135805100a6006436b80e926be23b4467894f00c658924a7d35f11da1fcc92484671c8a39bc70b86ef0d7e4b7c9f88e7b0d461a4473e87490ce1233e72b8e510cf25322135c6d701d2119c0848e4503f207ecb16826b09fe14644f188cf1382024c3f987f12492483c6f292cb1cae39bc11488dd005e01fc4a749c183f207ec02e8063005e08a472848cf82121b5c13589e301d2119cb1689c1119d278e72281fb024a04e40788dd5248a37924e0ce450a3213fc3f9935f249223b496594dd1cdd09ae07484672c5a1b5c08481fb01f24c4c154812504d6232c420935f119f024c3edc0631c6509ae98981251c8a07ec07c82c708ce58b47298e5100c61a9c04987f126be483c47688dd27e64fc413546d781d2119c08480891c8a07ec0188039006e00d4467962d0272063428c80f905520b1c72886d725da09ae4a782d52be1063672b8e110d2a553c163825506920a52074c1091c8a06343ed80e9006200e401b826b08eb146471d426b83f603e41638e570d261212074ce4503f603a423a89c1024a03ccb3a80f104d60aa416388a513c643024e0c47501d239144e0806501261fcc9248e0104d713fc1358a509c03019404987f324fa39140fd80f905520b1c46587332181270672281fb1d5e145cb3a814501f237ec15482c700be3964049883b119511d6074813908ea1fccb254475a492270423a8e3a938339143498519090903a6722801300a6013c02880e9138213fc0758e01249209ac74e8a511cae381609c94a281d301440278013055203a4700927d119638ba700ce0103f207dc3f988a90126025409681bf1c7a1a942458573247606d46f581c11bd938060fd81f700ca018c02f8e711bf60bd408c49c180a2013c02981f701ee04944e087f30126025c032806300c206fc74e8e131cb239c471286790562580474a49c19382576a3edce4503f63a0c03287db119e024c3f9935f249249f44768dd51bca03e4b1f93329bcb) (q (ReplayFast.packedGroup 6 0x14c4757418f824a59d4055418d84d6126471a810901d2022472283f50bc20fbc2f284670d7258b40c6800501560174041807f05ee1cc4af98271029e282c2478de9031e167c1718ec1097a3b2a171c089029e0fbc1fa82f701560fcc3cb838f15a20b8c2978e2706ce3a5a171cded06ce37da0c7d5f31bd224fc4a181f7152e0fbc1f9859307322b440c788471092212c403935f06fe0b8c4308287142a4ecc047852f030e37b21bfc5e70bc2176c2f28de3250638b4019864a85c71ab46e193a084e3119c084962d031a001403f8e351c8a03a41f783f505ee1cc4af9808304d617841f988cf04e239bc70f8e79096e39d43ca87a10fa60e6473e8e7f1cda0dac3e08ce884e303a471a826b08ce0424b16818d01560014041807f1c8a0fbc1fa82f70e62233c13886b909320b8caf9805d0bc217941bf84750f2e167c247447588ea12dc7529659121d11d671496511d310dfe055808907d20fbc3d084510296370c56942e39bf237cc7018ded096e243c0e38dff0f4237da0c6c26b093239144148467021258b40748e3501120fd40fc83ef03f60b8ca33807f29aa571cb2e9345005e0be416e8229031a26ea171ce4501d21cc413584991c8a20a44a793451c7e12cc2978df884d73914074873704d638f41718e35021203a472284672c5a4e44329837f247604943ed8e3b08ce58b40fd81f9005e08a423a803901261fcc3fa924910ca57a4af8863d05aa11cc27f80f905520c3223ac4751cdd0dfe23381092c5a0dfc031805f1be50dfe23381092c5a38d40fd81f90ca600bc11482e301d239149c8873106fd11d60fd8e5108ea1b5cb13465385c603a4722939108ce0424b168e3503f60174041807f100a1cc4af9837f2a9e0b1c14380f909fe194c01c80930fe61fc4924920f08e6580c31e825d1be614bc73c46539c4639bc7528e930d5a4bea1bfc8050ca60dfc74f96030072579a329c1fb1cc63a9401b962701260aa43f980f9249251da1bfc1fb06fe0aa407c84ff08ea4dc4425935f012614bc01c8df888eb394473780372c1251d21bfc8611ca2589c73742e384d638d40848e4501d21a2400280ab0046194c23a837f2c5a01fca3182e30e62454c9da8dc686ff042471a826b000a02ac329805d06fd0b8e0848e3504d60014055865308ea01740118e4501d21a2404483f507de1ae4b16808300fe518c17b814f1b62024c3f9893705c6374c6e58dc72ca2375a171c3f307de0e3c0fb86b11cde387c6f9845d0a0603244aa8aa105c62bc2358c9090d62388c46e8dec926f00140108023015639141439657141524267498df711bb140cb0946b187de0fcc1cd83672ca20e3c6fc850315e1194e02e80231d5e58b4041807f1d2111d60028023015638d40848e4501d202241fa83ef08ea194cb16807f05ee053c56a87312be5194e002805d015609ac71a837f81d20dfc7224475a5a6001402e80ab04d638d40748e45098e0dfe6ed803301261fc4907873100ba3adc9b88e7100fa5182135c10901d23914135803304e20dfc9648ddc86ff09ac01b8e2f1c8a0424135803903f60b1c23a80f884e300dc01c81fb119e36c472b85170ca509ae032810901d239140fd827106fe09ac46785172cea051407c812505520b1c49b96270d6109ae1bf8271090e38d408480e904d64d9472288d5045607e40fd81f700fa4c3c017812508ca371403280930fe6492474f948f2181235613e954e84d701941fa83ef03ee0be4135811f024a024c3f8920f11a909ae2438e3928c209ac739486390c63a7a402c13913811f7e011930684e33914074873104e1192e06494c684e3201403280ab01261fdc43e87f1241e1fcc002845f1c6a042472280e90d12179c1fa85e107de176c2f288dd05fa242435d808113c618f432586ab1bc64a0c71694e9019224dc3ef827d296e056413883271b820d740e383a493c7019404987f125aa179c2f085db0bca122c4f192831c5a14b42bd8ec109c63b2a4f1c52b0a6237f46f684e30af637fa46ec0650156024c3f892d5241e001403e807b11ba122c4f1852b26e239cc70f84e30af639d24f1c00500fa07dc1fa83ef05f2047c03d8487011257fc271815491bb1aac3598e78900b019405580930fe2483c0028e3501d202247228731129e237424380ab000a07dc0a78909100a38e24a7ce450e6e03a2484c4871b7257cca7548dd80fa235672393711c65234e2399245259d233e26c96428daf13fc6f34109821238d2358d5d91d49132e2c781cd26c22102084ce4501d204241bf873724e50dfe07487311c8909ae0318257025a024c3f8920f26e247e4b014121824212842598eae82433a742538e9e8213004c00280e91c8a042439b938500c61ae4028804f00a600c400c801300363914344965d024209ac70a813901261fc490793710e623862135c0532cba018c0188e4504d61fcc3f89249241e4dc41bf94c50e623b2a1bfc0511c8a1a1cb32426b81264f2409c8ebc831f4dc412e86b11dad0486b2e80631c8a384472b8e9f1d42048409c93c9121e52f43f88ea51d4e483c37786710e923aa435888d52bd237e2084c0e9002649e4719810901d21ae4009800500a2013c029801b1c8a17841f7818f027209ac140965f27aa1f447608ec51d8e1f04637418f81d2004c0028051021238cc0c7805300620dfc26586d7039e) (ReplayFast.packedGroup 6 0x380e01e960e9c030114a194dff8d4a5172357c49d0d5d37f613e94648a4f12c42934915896a24526fdc06325f50636342818c9bf3102cac54df78c0e575a6fac0352c3d16e609485b88a4b17dc2924df38806549a6f8c03329c137b620695469bd70104a5f4de980de50ba6f3c03d24793796022942c9bc7010c9e7437982c60de26efc06926fd0c5e11383169bbb070c9a64ddb880a36aa63ec60d18f92c1e2108b06927f103c49f43f380f20fca6ebc04528e9374e03894ea9ba3102cac24dcb896e4e1a6e3c04325bd165e35f85969b8b076c92e4dc380ae52b26e0c08329311dbe34a876e86ff1a5c1bf4dbd88ce58b2455c059115536ee20595909b730a249464db589c2500a6d9c085269d36c602c932e9b5f10b4ada472d88721cb413292389b5717c4ae94da98be24f1cae94da58be2111c91395d298fb109c3e24c3384c24ca2583c6052a2d2b6e308934095ab17cc2ac863295a70ff41848442957b18349008919041a0dac3e248d38be2234a55bc7d50bfe189a528c2650e5248e250ac1870c5928362fd85ef0c4d282e39580fa940b181c0c4820c940716ac2e449e38c4e270694e87c492ab10c4a7c494f8c3210ec3e74943833e10cc1c7493f8eca1eda49bc40b085a562a484c2f905fa0334a9f48dd87da0f8c38a82ce88af1c6c22b48d381ba080a431c4390e561f32402c60b0f9e1f2c209871d241a083a1c4c77707111f6e21d861901f61f3c39383888fa710ec9fc476f80a20b1c12a46d78d22591a358c6792666194e01c93f68c97182c932820a8bcb09dc10d45b1806e19ec90c459380c64fca1f9c4cf2c710fbe92494b886ff015c242426b89c22072123c55d2801063e03a815f03b206e20c6c337047104269ec825c81d30d9c12f40a580f6048a04dc0e9013636ba051c3cb0519026e051809b00e659c204dc1091c8a026c0c78079014a3914084809b031e01e40c68eb11bfe3a84238852d1d79063672281090146026c0c78077013a01d403c824708e20632123c5e10bca04242ce83ef07ea0bdc1238eaf0c96389c2bd8c38848f391425184bb1bf63acc398852f1d6d063e24c966d000a4e5c1bf882924da063c7588eaf095e3a720c7c18f1d42128c74f418f893a126c75e418d9c760296720849d1c79026e051966d021239140fc81fb013600141bf80a51bde38fc0c6802f08ce585a0c6ce351bde0fbc11595cb140a0b6c71940a5acda07e40fd80b7014a00bc2338592814b0fbc11595cb137638cc6f782db1c69026e1fa85e107de17940fb8079013e01dc03a809d01360bdc2ce8c332816091a051ce452cda59bc0c684992cda042472285e10bca01e403b80a5014601cc03a859d04d602ac0c793130dae146432985b084d70fbc1fa82f703ee2aac5408a93156e0624123c6b11c4106360848e4507ea17841f785e5031a0014055807900ee01cc03a82f70b3a091c135876f1d163a0c7108e8907e615ec583476f8212063400280ab07de01dc1fa807305ee09ac12380790bc2179403a859d1c8a07dcaf083f30d622ac405094228d63387c16d8dec87e71dbc238864b094a12ec758426b80f217842f280750b3a07dc56a8aab15b62a5c0508ddf1509091e0c6800500f217842f2810900ea16741f7807707ea01cc17b80ab1c8a1cc413595f3048e0a24555426b80f209aa123c00500f201cc1f7807707ea0bdc05595f307e62b5456d8489048d194e0fd80f105524c4c27f86b10bcf1a1c329418d9c8a59b40c644758d0e01142f3410988ea042403c84d32cda5862138c0bd017e07a4147410981d236bc08482711c7a38fc29696731bdd09c608487d304e239141fa83ef03ee01dc03982f70fb6218c7578dfb0262201440395f690c701cc6f782710fa604243ed83ef00ee0fd403982f72cda39140fd81f710c65274402809d015604c441480f101e61b5c74f82a909fe430433c865290c7391424f84a51d3e201e34992e0900b527404e921d15a91f6e0399628821359b413881091c8a0fd41f7847106fe063c002807700e60bdc40287db1c6920160398dee8fb701dc7618e3328820b6c04e8ad48fa7042472146d783f60b1c07846b190c63a72329c04511a5179e96f8337286909c60748daf0bce12640848e4509be1394329804704e206347598e831ce23a740a185271bf5194e002809f014a2832138ce4507ea0fbc023818d016e050c04f82f704e236cc325d6811d0d179e722847500ee13940028047031a59c42c9ce3f1b6638f223ac0e91b5d0426372810887e702ac1fa83e9157a2aac14482c886ff0524b3a42e3808a1a1c967426b9d063a34039962e82131b6472287310e6e03a4084800505c609ac0c6804729990b8e6d494071b520fd41f782f9000a07e41f481fb299a57cc023845504e20a2c6e18a01140600ba138c1f903f626ec4de802e84d7533400283f507de050c14182fd04e5042672287310e6e03a40098109031a09ac03b807d1b7909ae13596691b6909ae1fa83ef05f2533403995f307d20fbc04e84550f42370c618418d83f603c4090c71501e50426722873107de179c39b80e907ea176c0558daf00e601dc17b81092cce147caf992f315aa2b5c138853f1d810426010801300460fcc2f2936b27260b8cae140e99c8a03a4084826b0932063439b955b02410b8e3ca875284e307dc08f94611c72))))) (q (q (q (ReplayFast.packedGroup 6 0x48620d4c1ad035200baa2ed44101020bdaa2ac41f1c85510617e82f70d824c2aa1ac40f2a3950ce21d8ea6889f004c08e43bf881e4a7c22783bf0eca146c7cc87bd285d146e94f81250eca103c49f87b90a3603daa17c0db01ba32f2615c0d1293d0efe61583bf0f113aae0c18eaaa5e70c6421992f29d173a2c655542d87fa1122a11d20110ae0824173818304ae0e3aa0ac8312823207c0eb540ba816530c1a8521f8c1a109c9008919243d503e21a957aa8170d4434c83549cf31094081871f0c12150c27a95089c5f0c6471747899cf21e24679520b8c12482a964c9230f914a06147829700ee497a757d4f10275340606f8f988f7b17dc3de4789860e0c14655444f8f12113c2078765253e04943db87b90df217dc07b8d01195632f473c80dd1f311ef638887bc889f103c3b287b72aee1be43c48d012b0a113a680c40501b60c1414d8e65190b3abc160444f8f121d9420787b90bd61edc37c9577253e332c2128c85105e113c9644c85a53e32f406e92808f131d9420787b90bd61edc37c9577253e321468080db0f123992934c17524d1501e03d81b28ba3180c92588bf0a6e17442c254038b8a4fe637287aca7ef109408195929baf14046eb53f58c2e06c410f53f38a8647ba732c4051cc94fc63f58922a54b4a9404a53e98dce1d0a9f1ceaf05754d1621692328d234d141c9468b8d221a2c39c53d58e4e1f3261dc7230e0930ae61d830518554f2e2a19396a76b1b143d253b3a44e111a9cbc103027d4e4e37c8e3aa7231824a9241a3834655a29c2c3f1068a0b2a728ce5118b14dfe00d802d02f14d9620687690e321eda9b0c3eb08a54d4e389873a83ff03740ff534f8e3e4062991c56b0ee61d7c7485225884e1834912958686d3435c1b490faa1cf16fc2d04f4b893e3d2a090c1210591432e10d807b24090b96865900905ca439a36dc6db0ce14b069609323059d4d3602380bca68b1b1403e8272a413181c2138b07032648921a1c34307ed0bae212871f0c120bac90487c8a6830c643bd8390a6731bac149532f80ea06e2227c42d089d4c1e03b930aa6070a5c14792ff80ee4c728a6c07722994bee3bd894e9c3b1c3c70e42eb8e3e0baa979c1b107254bb60c38374a5d3183495b42eb82060baa973c4150742111a969c0dd0c7d4b2e98187589223186421d8910a437186407d894f0436481438e876b030603f490d52c9978a399c64252bfa53e4afc1848cc2a57f049494f86ff01ee49ac6614e8d881e1d9449f87018e163a3237fc40f2aed18fe380863f0dfd1c163829470a5771af43c647898f12209a71ac5c51c694ae620787650f721754aca529f8e2624fa122c767048a0d5a946c71505991f6e07d87230fb54a26721928382023b02940c8871c7549e675088d2a4e74e2c469526b81b63e62934c24306ad499e05c8566a4bb0ffc46952558c1254aa71ac6eb0f59249671a8924a47b1b9c3a052298832390a912d1ff0419487e63e94fb0419487621b92baa43320bc10451f990460c2489d51538dce1cea89dc88f089144e61178e869f6f0a7421c872b10c639f436292389daf561c93396109dab1754aae4ed385420fda768c40d04921d9c1a94e678c1a399a765c19d27d13b2603980be9d8f12248844d0b99f612246854ec5887603f4a0a4ec38ece0d5a760d22910653afe41988310fd21f9c75f84890ba2162275fc547091214d275ec1f503de01d405f4eb98846083a75bc1f90636487a749c1171d253ace03e811c9d635674757c853104d3aae07e87d29d5315548ae4ea7a40a033472d4ea5881a1c3c12482d09d4702041394e898c3248523efc43506321b9474492970ef63a0c3d5878b0e461c9c4a78391072617143ef92fd005a06d2750d22708913a7e90184489c831ba47204e9da406083a74dc6ef05952446488807d28293a66375943a9d2f480495a4e55929e1dec72a4b9b88f21f7244fc3f107ce0fd444f4b2b9736064c5954e9587e20f9c1a94e93822a00ba6b2c21b244a06e25bccb791aca06245fa4e91863a1d4a747c035039a4862746c35306aa01541284e8b993e0e845a84e89863a1d7c9504e87863600ba741c7670f49217695a842310b91e264578e3a8f0b1e243c24e818fba004c026925709e139fe1848c2a9cfb0be473b82fc913f48bc44f83f69cf7106420a8bf49cf30c1c1848c849cdf105c7374e7780fa4c2a73ac6e50e75112e913844a9ce74afc7cc90df02564022738c6e50e8139be20a8ce69cdb04d47cc4e6b863a0fda734c46508ce13aa733c0ff041d39964698d949c4b38941ac4e6391ea20f272fc2a10ce1396e10d920500f6047272cd2030885395e02984849cab186421d894f043648143bc807b27c5394e01281b89ca30c1c61d4e45826a3c923eec4f30fba13aa721c1010c16083a1a0c34107ed1e163c286709c83098405c82949c77150cab64e39854251c271ac897088d38ce395873a9c5f10cc1fb4e2d830607ba715c1930c0e0832714c3a121b1389e338877f04de0e426f6c3191bd938961f882d08eff1dd43bf86709c470ba442b888c9c430c6489d4e1f8e4a1cea70ec40d0492386614e82ca8e4b1c9439486709c2f107ca944e1588464ae2709c041297938463d7929e8d63127c358424789ce091a707c0632ca1245e35389169c1b1014a824e0980c658ca703c4ab2c69) (ReplayFast.packedGroup 6 0x2ac2869d0d315f559c6901942cacdf35dc06e8b00acdb2e042d58d78acd32c1c6a34adf959a2b7c1818b009c4b01647125667884633a29c2c40d270959962f68a66ac7f26dc18489c493c717fc4f14e6dac7e39b228ec5f70a39597e38587110909597678c91172212528c860494192822a52146c229051925066ed8aa09273596c4a083031271596e184830713b10c6e6ed8bbc81d703ac017419b8636066ab2cc4190891595e1a3812d02623c62b2ac54f1ad5594e07c8150851b08ac14656519046376ab27c69308f9395e3498e56a93f04b40948ede824f527cb278fa1024e3c62b27c12b025e3b7ab25c079009602fab21c82d0419527e8088f65026a3b9a1a3d009293e437a161c601058608321a0c347068158ce2a8854b15653896206805300ae389260fd633183d59060c4909aac7f58fc7d081331e3158fe09b81391dbd39b686f8e6d1e2158d61848ba0a1a72b5c1818ac6955f0c146784aab95562aba743d22f1d0e0fda618c2df05b6434a611c88b0c51307e5de8bcd060a2a72557cc31155e308a555cc1f155558ceb198bb7060e2a52b19c30306122a5a8a0d1891f960ae48a056318c021064b16c629105a083aafec0cd008e03d28b7c4232bf94196099890e99ef15442a78cf698b7153c62d4aaf860a2aba1ecc60108320f62799d0611e6607348324aabac5a2aaa60fc309060e307a830d16f1e5a073c830562f860e0c245a145818bf61602729c01d1ca558b61818aa8ac574e2c7155629803e004c0bf56279bb6489ca1656258166054ab10c41b0832307299fd33f0a41587e18a95d896f309a414a4b2b96562de2aedc41f2bb54916922858e899700e42655619812a20ec9675617877609849f58954abaf1a5412a54079b62095434a851c9833575c1fb4025804a501a595cc19165531666278c45073a3162122c3c70489584e21d92fb05fe06e2aebc3852bad224620a8890ac233e6478881272011113e00a844eac1f0054009811aac13094c00f865b06490096012801f02314b7691192dcac0f08bc0158021036a0e62b01c7192c031d8c3db55d782c61d441924b51862a107c5a846098c12040caeb55ff87a207caa5ec193262d0aeea5e82bb040957de3aa87b4abe71c7490cc4212431399e2128e66abe31024a9a4ed788623b5aa80d5012afa1edaaf5c3fb067957a602a82c8ab9f0c7cae755e787f61122af2cf331e6a12a479855e18ee61df4383437385ae0dcaaeec54d0281576e418887725d939e614d83051cf1576614d84010fc14bb618a839f25d9575e38f9528aba7195c34a92808b23198c2c855cf877630ca197c39f06790af642887e1065e0af2638ce2b18e1115e2088456a4e749cc7214e59873a3962a31c0270042518a95cc41107ed22461ce88908dc7035495c46db8dc61b6aae3c3d10dce0a52acec02700420462ac9d38b1be556461cf8374ab17208c6f95515883a5452439c827101a4f2a436c40310da21cc43f87eb0b9e37ca408c16d0806399419c85cf102149069208df29ccb100c0b68e651be555ee38987570f6d55b6190839086770c5419d4925883624922b7c56f0ea555a6012801701e51f0e38e87c2aab70e7c19c52198c0a4862aaac0d1059d49e61ff9278aa8f0e8c9d98df2aa7f08fc0568296aa6308a4115828eaa5716fc3c087aaaa5313d42a18536aa4f047410f5525808e03ca91ac42d2469545e216950588121152a7dc7110f6953e620a841b1ad104fe413880d027d53c61dd8390a4c712ac35992628a4b1194234948f0a4953ae417882303f91c5e2fb871687bf0a3c1ef8294a9c304046fb54d18be238eaa67d24103f91c5e38b94cd8ec61ed29fac3e50725417e21993f485770cc4195905f057552f620094bc827f3b1409f53f382064fca6d5c31505de36aa408c8711021531e3758294a987530c4aa51fd88521dec8fe54c387e230caa5fd41110490b9e14d841705ce1f8412b8313128530ae20a8ad285e30bc461554bd9042209c43f885306510f7e02595a086530f7c19482baa62f10843b69317160d52de15583e08d2356e40cf8691128552b62138e42a9430c7c1fb549d8d1e094a76bd2011232487c1f88ed691631e040d388c928b6439a448c891116150be02581f0912322442215425882a111a76bc4271dad38ae20f8e2aa5730a641674e8b9046080273fc05928493996412887106712d460c9860706ea5554106475b90e220c23abc2cf05960144a27451b804e006407943bf8eb60efc28d929f0632103c3b283b11d1a0d541a98c3304864af228dc757077e146c21b92be8b974e2c6ed451b877e4ae43b2851b081e4a7c3de942f1f32146c94f8765081e1ef4a178faf293a1d6c73f8b51078e3e6c74584410b962ffc6a592e927163992a4fc12f1e2152761df949988564afe207957e8eb752643abd2bf1af519063ad86410ead52661df842b1bf10afe37c82bea92b0d5402a8352a9230bf417c807d261d523e014801b01e12af62108abd104151ee3068427041951de2138abca8eb109cb0845cb8b9635a2714c5c509e5172e6c08b9f061238a22c2c5cb0b092e1620a844296a32e141848b509cff39fc62c4c198316061c60c546d8e3a03f417d53b58db24ed2492c9250f8d51ae116822b05f15196ac384270c1a54c2a31c11b2b95518613282faa4331db43e441ad8fc2)) (q (ReplayFast.packedGroup 6 0x159439a888781ee3e922c5c4ad1f490ece2b2855901ee1cd42af83b31f3e1afc463848f003a004c95188871bc2162c7f884b708fe3f7a2c5c6310b15221e25c84c1110e18c423f8dd90b15221e23f8fdc876715942ac80f70abe2c140968f9f29aa3d92169c5650ab203dc2af92611f3e15642b280f71f32157c2ac85650e661cd407b8fa5095a1a9429e871d1dca04b41698fa70cea1b4447292d51b6e07fc18483051eca157c17a80c519d50b4e7d3812d095a1a9438e86750da2239496a8db703fe0ecc13c914b1ec907fe3018caf09ea17c4a9488b71046221c0ff82d30a150ece18482b5060a3d9ca7282f522960ecc6754ee5895a528c5588ee504f23ee4a6d8039006a3ecc7ba85f5290e1ed2772c4ad01120a5c93f80c515f23b94a6d80391fc611047e94ee59fee11047eb4ecd8faa559a72fc6b50d820a42084c6a7021130be3068425256a1c7c599c83525912aa620c8601255d241608085492c6123ee20785f52a39233e21d9232918b10bc3e7487b830e4adc1cf941490f300e433f93ce84770104342823a90770ad4b0c464780ea01244624645907651ca1d2c367074a21e4323920f0c89191e43d88791206483c32340318dce00c23f2cddf2c3a20044244745a5864e0a249d2d1011d00c624c86df0d6e1e54249801b002600643a2804d00625b04139930b11f61dfc39b8735054a51c494d40318f2a5b1c249874500ae013447b878f0f2e01641ab80530062004c35b8499120a1cdc39a82cd0fca233c5548f631ebe3cdc19982b518412aa655484ab00ca479c8c5908f1fea04cc7094aa9a302459c7f5906523a1241647b8357093223ec2438599092a07c43c08b33166a4664ac784bd1ec60ccc79348fb91f624148e484a723b1241625584bd238923ee7ad8f5509463d4247bc8f71eb6074477f48f783a6073484748cf9e4e456c25591548e8b124c00986b709321e543a2926d0ff35b0c8e291a7095e47223a2c4930e8a1264025878f0f2e01241ab879500265b1c3f2914f18860cc419990908fcb1adc93647458d6e126424980130f2a5b543fc926d11ed124e36f86b709321e5424996d10fca1cd43c796c70e8a1fe447b9467119e5b042cc82fb11f646f48b19179215e0b7c1b38c2f0f0254ba47dc4b7007245ac8c58e0f216d23de8d384b72391233e81984b720551fe639a96c71ea2519c7b08f371dd20b7c2cc8f0b2a5e49843c08f2b05f61fe23f2c7e51e923d6c2578f548fcb1f9425e84b7235d1f968db84b323b11d1624c96d508ca120427f8aa9094612ac7b18f552916233c39a8ee51ebe3cdc7b082b70cfa1bb437e88f711f624143f294571e4e08a4a4e8251064e10343ac82cf0e8a397a554d6d51eb63b34253806523b2522c46787350aba3fd48f1918b23ca0adc0998aa910c214c4166916b206601f4a4456d5adaa3d6c25091b6adab12742558f4889271e54b68849322465b4e24e9106ad875b0c8db849b23b15b0e24384a32d85453e8a7915a89271adc24c849322255b4636f96cf8932120a4e1c9c3138a0e744df56cd80e602f29dfc033277d5b2e01b8092ad93018c04953058d664c12b63c79721f55b168c9849d231d5b0e8d7849d2389191e3ac864728a53a8675091eaab1f47242cc890d216e0d9c8b54c239846559a8efd6292b1d27062ff89c0a33343048ef833323315b066d987811219114e203968508a55afe4608624a29f455424e914e8e43102c3db46a98d521c82b5ec187083e0b0ab5dc3cf28055ae66f9938b14095ade2059576ad6b10e43e656b3820e4832b58c40304015abe03e95f4ac0710944f15191a32212e42569170a6830ec49a041ff8be207fa71ac3d11c691f7e1d887de9c830ee47204e07806e381a934c4112c050f161e29268a4ab109492a418d808206320d7c403035d15be191856e8b2f020c2cb43f587ea026c37c83e9059d06460388190908b01c4422535980f64d62a46c04529192426a358908a633108498c539b83064e6a975c45d25d536a62028da8ab9b02b4ae656ad9ada16bc5c056ab884233729d9c3ff276555362ff954d0c4d5a362ca968cad53106c20b841519d15a9e2028202ad4b208c8e356a3a7e247aab50d69d14b928c652f8a3114c248244d1569f8b8a16fc24a569d8b5229bab4dcddb192d4ece9d98202833705cc0cd56998bfe18042fd8c1aad2f1a5c24256958832281296dc41925b55a4e66e8cf5241233c275cc0ff1d715a463d787e0ad1f2364314568d81061252b2bd6430c51584630088211046480446c820f026218a2a4fd611293e3b9c0998f64a32b109c7084e578a32395a1a3c3472cae3b9c09c90109e773ce424f8f3aa32345dc250917e9eaf464425091949e9b31742d48c6a8d3b1d9c34e4e259c4a11fa34ec2490d393cc68cf8f309e8b17fc9574f3587fe4aba798cf451e9a3d5a797cf351e5e127c7984c239846248a4e0c9c10c515536aa688d6ad170c146565687860e0c24643568587d60f8c1a956838bfe106c9575673845259cab40c5c509e159fe20d8e1081a303441fb567b87e20c6473e5677a4a60a52717c1f71c5d36962028da4aceb014c24151c787fe080a8cfd19f236212848e35673845a0b2a7a6c49f1e99467e25684b9233d58d62f68cfc97532ea4b1a8a92ac67525c2904b09961e152c584419b8ada066a62dd63318b6) (q (ReplayFast.packedGroup 6 0x11947f4849d21b53fa623390dc8ff322743fc8467093a12bc88447f988ce11943fc889d1faa40ac8178fe900363f5424c889d08ce50fc3cb85a10c723f5a817d02b08ce11941458fe99fd211048b884a322e540ae23384652056468425d919ca05712a425191aa9fd3119c23296c50946463244ec89d0dce3fa2810c2b505c53fde30985e89feb10dcada489d8036197444e8253253e09427f4c46522023fa424f911e9fd3119c88549d59fd245f244ec4672216119444e89d51fd3461c24f917493ab22742328fe913aa126400d80231faa02fc23296390e6e15741668fcb22ea3fd48c44fe9893222740118fd51fd258e439b91409fd311944ead183093645d244ec01b00463f5424c80bf08ca22747fb87370e623fa438989b920420acc81581432a8a27542a28531205d40ae7f6849b1fb94086233846522a243027fbc4651fd7447c24f9100913b008c7ea849908ca3fdc7f59639059a26e423384652042127c44e82b7236540868ab82b523c13fde7fb87352042126c88a50218036008c24c8fd5017e11948a491b323520ad44dc9443139a152caa289d49fef3f5424c80230e7e58e416684990036008c7ea80bf028e3fdc8ac853120413fde4f982b505663fca7fac50913d93fae7f591a9093e474a7f5c4a5093646c27f4d1d7093646d27f1c187031626c27f0d19f0956130425b91a09fbf12742548f469faf5a7453943978c2a0e5a7eac4651faa3f5c255849d1e293f6625a8f4e9faf3f547eb846708ca12dc87e4fd788ce3c5a7eac46708ca440488584a11e353f4e23384650dca171405a84ee9f8716fc9a34fc18c02107cb2b483b886e481222dc52b225d0da641d846722263ef424e88f32245003623391131076126422d80230036128424e911d22463c94018879b0f4244dc89a90fb0d061d1c1b487350e6e02fc060935d226244b40a381bf214a4074033836b0afe00321b4d0fb05120a0c86490d706d201149c1921128e53efe23384651f7e43f425291029f7f126c258910c9f7b119c23291070936444a7a5c4b91e9523ce479911c9f73119c2328eff8ac63bfa1cbc46708d60e5a7dac0dd2a253ece23384650dd602e42774fb188ce1194af64f9388764afa7c8c5fd0c4d3dbe20d84469edb14f473449038c22488a479ce4d0c5e18c4911483b88ca441a329c4b90cf2194a3acc68110751bf60218687248a11da351c6a327bd0dde1bd83768c9b19dc15b86cf11ce23cc48186fd0c9a1d627b5c07726a93d860308f609ecf483c96a940d27993d8e032803725e13d8601b81c701293d7e30986349e5f46447974aad81b62ab24c6c503131919f633f867c9eb73d6c84c857d22213d6e2bd857921453d56296901a9b6f1a046db4dfb8d66129c09c8dfa9e6f17d40ff4dbd80b236f4aea4641a62219026ecc6a702723762795c1e901813c9e03a96789e1704cc03194689dff1b94275467d807e19f2734c6e51cd11f8e0e587e2831f0d742b9818e8c13492c3044ee980ca00d40e680949dcb0154a3f486180d2218237dc8f30df5378602a949a9bb31b449dd96c8916700cc09a8092910f1a9c366467d8a1211ca339c59529e511fe2699450876719f4280846e85a71acc6ef921105c507fe20587b880d71cd403585650ab2221a035c1ff0aca156407b806b1dbd078e038810880d715942ac80f71f321ccc2af861d24420b4c03583b30ce611fc7fb8fe91f823f8433c88b303c511fe07b867300e60ecc33a847f1fd63f0c7f186a500e2042436882d511ce239408e924925aa005405e8dd911663fd26eccde321863e2c0ec8f9288ff19d407b86730766187423f8f9703c701cc07b86a70da2239c47288e9249224a46ec8de11fb2378c7bf804903c602f26f0d2d50d4e01cc8af8015017a077c7d190c31f19376607b8f9b08821f6223fc67501ee19cc29e847f1f3e22ce03986a50da223948af8015116511fe03980f708fe3ec402588b38b8602f2339c3b30ce622cc7df849f1f7922ce44e8f9f0d4e19d424f884d116536de15a92ce91671a9c0398dd305aa047400a80bd259a07a47c894531fa5227644e849f09523f7244ecfd9096a3f9a339cfe9093e0ecc7f0406b85a6157c91085650ab203dc7cc873300d622746db804d090222cc3398fe91f821a946124db79f3e127c7ce48b38cea48844598fbf0d4e309642693c4913b3db424f83b31ed501ae2b2855901ee157c29e806b0cf611fc353830b0da23dbc47382b524fa309223fc67b1f823efc15a86a5250a3092035c5590abe01ac7e08f6f1f720c2c93f86791fc101ae33a806b1f7e3db4185c069061501ae7b2867500d63e5c185c2db02110b4e2af92210aca156407b8f990e660b4c2c58db706163e5435280f70cf61b444739249113a11fa612ccaf046a4b3c17184f50be2100c020950d0a150c2e2c58feb1fd23db47da82b50daa2b1461288e9020609fc4328fd508820c2a6dbcf9f1167127c23f458b80ee012c13d80be88ff11fc0268f9c88ff11fc7ce43b3809a11fa169c07729ca0bd408f953728bd07fe2b2855901ee3e6416985650ab203dc39a87330abe14f438e83b300ca162c6db86a5116604b47d381ff1f2d22ce3528065011203dc5628b03156213d4202829124fe57ec2f8850b1fc222cca6d882b006a08120ffc675122e0424472830525aa07fc9824db78ab2) (ReplayFast.packedGroup 6 0x19ac3328a410faa292c13a842d0e5e044c7f4427592f23f5c2ff89cd04ea29043ea8a4b0bde102ca9a937f143a266c1e19361223d28762d387f91cd229724cdc62511ae23649008823130606bc4cd92b714393f8e2169250948327347f149778166571a13ac9cd1fae1c742f7915b0cca19ac1cb872f04ea0bd416a8125139a25e4233910921be434403886b3274109d6332866b072e1cbc4e68fd70e3a09d421585ef22b6292a13ad18d0cca19ac1cb872f12f20544b1289cd1fae1c7400d802904ea03e40a980b500460a742f7944112ee456c52085bf0ff109d68c6897902a2054c05a85ef04ea445a4bbc3b5246d09d6332866b072e1cbc4bc8153139a3f5c38e8467221209d44bb915b8faa59fa88bc01b005203e287fc54121fd27368c689cca1ff151452b509f9ee2140c81e5099a32e463c24f9192a0cb46148b9849f22f53f8e88e897992f21ccc49f4eff8a7a18a2516c4092a4254124bcca2d0a7a0e5c38e89791fc617bc52589371dfd3f8e516853d0e3a17bcb3f8fd7872e29e278cc8d9089925e6516853d072e1c744bc85ef2cfe29e24bcc9791451262683281ae92f31ccc2f78a2d0a7a0e5c33586650e5e26244bc81af1056238478c862892f354cc4bc49898b4e26242ff918912f21c84205842b0f3e1142516c3971ea23f5a4c4c989145a17f48c44fd794963d763ea8a789ea30e5c33586652a661cba7a4cf491eba3d422f3c2b50bcd3f4e07e94649077044c41d4fbf81aa05427aec49f1eb938fe06a814e84eb102471f82749f67105c2244f5781ba3e8213acfd704ea48da7a1c405056e080a78cc50714e617fc53c4eff94f246544d649b58bfe18044da4df98226505a554c5ef231129361dd959893a33efc233846521fe442424f9116933f17bc1ff8aa8932f10bc6fc49858662456a4bbc97714990036232800d220d25de2448a4092cf12b47a148c588ce119488490ff09423c621cbc8c5072e29bc4628eff12ce126430e84670a8a1224884918d0acd259e52e8fb313a1231677f88c5005a008c0148f57233e06d408d8fd3130a25dc4998967133e265c51dc103060e40224cfc72b10c64a5c3cc899f07423f8c84b4977a33e00a4011811b1eae00b40da8467136206240c9892f12ee04043bd900f0afe406a4d8c46721323ffc2988101020e427c3958944930b3f4c2d38eff233e00a4011811b0bfa23147ab802d036a26144ae89b10a92040420c8fff041e3f8c419920114761fa446b92970c4a1c748fd4fd39eae3bfc8cf802d004606d44d6898314de16acb204eff88ce11947e987f91dfe29727e9cfd31eae18742e38fb19f6227428d8c75522e93f4e7e9839714ba5a842f785fd0a8a189446b88d9104629bc92587f922ce122453384f51bb614cc4f9871d22ea1c4c3cd873a872f16fc1cb51af891214ca8a7c439229d46669558446a31b459c22b8524a30715043144fb98e3a14ca4dcc43b05fd23164dc8a4b085e102c98a95851f721e7c3cc88c50f713ee63fc8fb9139123162ea88c49fd3006c01495052ca53da68c192b4937346348cc8fe91372292a4dec5ef23dd26e601180290236008c4de842f2a0a523c4dc49bd885e1cac431914f05f64e341f39584937326e44de80db02060c147b4519f805a008c0148619141610ecb099526a33318ec52551918e5656927f4c0291fd14636aba894ca313189446081aea30720b43125181886a0edc3bd93f52a6945e621196b8880f101c217957e939b15042a2854914ae255c7d889cc83af05b40eb5101a56a13d4083854124193fa630c910088d7119c23585bf0c2e3fa28bac4110e261eda8b8c4112a75459e2ae84698bee11a28b1c6e52c893d5e17f843b22c53cee79d8f571e7d13b605b84eca2c7119c016802308d61e2c30a8779036616928acc2d710fd455e181885d8536041c42e4fb38b8a3eca8aac319223d45463899588a29f1cac17e51498e26386285bc407216d450621d95b489db158c276511f8eca445620783549e773cec25684b923193ec62b18fb09e3b128478e43c187820312880ca0b0876396a86ec0b503e9436e9138200a16f10b4abf50af8dca1d0a006c4672226003424f9128a0cb23042e4502f884a5532809d52924962082806c933256a25127eac6270c523db4b504a61886a4d024edc54f0c51268e2ff8ecc92074a74311446988d21194acd45078a0e1b944ed45078c7217d44ed87f908ce008c23280290e6e15942ac8fd50c6a254c52b89030bf2183c30984f514c2297c08d89a30f5e04042138e432026403c8069017105e15d4283886a9fef0a241294d018bea11a42358d009fab008c00d9313000934060fb8ff693d33e7c2988fa893b71fe47ea86392aa6157c2b289530ab2295c00d802901ea27a44ed8d009fab031431c84670046006c2328fd509de15841e783cd01753f563fc83cd13911fe63fc8fd5093254f4011801b0c7603023fcc7f914953fa60d0859c9faf10ac971489d87a202f23fcc89d0ff241948178fd71fd14246876844121b540be848902e9faf12647ea8023003650fc05f889d08ce1e5c2b285a11fad424625a849d08ce4432832c89d1faa119c7f4828b205e127425a910ca05f119c2329103095243f27f4cfe9113a119c88984652da53fa644e84671fd243bc232849d21d93fa62208fe8a05745fc25a91709fd3)))) (q (q (ReplayFast.packedGroup 6 0x227a3edc0050fb51e160028784921300144844389800a0e22537c0052c8d1b5e00286d68e0f00143834a69800a389a392c0050e49297e0028e1e8eff00143bf41ab800a06aa52bc0052b81292e00295c294830014adf4a39800a5582518c005261928a600292fc830300140c04671800a19c2017c005005d28262598dd693e71a9c031867b006e27cc9e68a09012a0e7ca2594c8941319ec99349f38d4e27b633d93d8939718543bc87ca9393051c764405580aa50a24dac139294d26c60258ff6935b00dc03080949337013ca464983912e25d61ce942492db323c0708d3092d3074c93146db800a0a3436d495d80ee0a0c9d748b39bce4bbc459495780c65b2a4a9d5d9111d253613f8f2a92671a94853492f894e3d8a479c67f008a0ad4a15488982924d32357c1290a211a562a4844c8cbb10641ff85ef0406208cb08913a8a230acc4e540eb8a224302073c00501ce03aa292d0971e260704826450782da310a282cb3d18da16ac6354469acda35ea233c0050d2a591a232c01726a10e5e39b87b6805b00b41cb8fed0a023f721cbc5050a1246a2016d1d51fe6140c8d94005805a29cc1cb8004804749548ff92b480370ebca24400d87363b5a002c00d005a29cc00296650aaa11a2002c023001a171423288d7005a29cc0028a790faa006c4da892e801b119446b888d104200340028a79083600b453987d5003626d42f783ff040618a4224813712a6459c87f4465801a001453c841b005a29cc3ea801b136a008c23392011232268c3e3876b0a0e083c316818321ce17bc1ff846514be28c42be83bd255a0b7c76b8a0888cb008c2e2802d14e600142f792010a0e18b453c891913461f5400d89b508ce1194734853d0c5223644708823112e448c889910723d61abc49e4507803626b2006c02d14e6001453c87d5001911ae184942c86d30ffc2f780298a924aba00dc029000a00b45398f5d005a29cc011846b129a17bc52088d71232001446c882311c2225c53c8ecd0ed6106c3d783ff127a47ac1018449073605a406a89570866067c1c981eb28de0e5418983e507e22224156801b059227ca00dc65d003609ec1294127822656e2014c029004500b64ae802280530e5c4cd4005800a292a011c005005a008c53980290faa292a014c0231fae29ca011c50706d2008c0148d01024e18bc29241278bea0da409384670046488c71e8e47247614c46f74525823624ca016c02d14e6141c4798969005a29cc28385c10a4925a60168a7306d227b2292c02d14e60da42a3854314ae554c292423d8bde2adc955893c805b0014525802d003605e41cb823d139229e44c1841b0bfe0ffc2f7954712d2238444b8a29127925a62d3892f9eda18a211ec39714f200b400d81790bde0da42ff8ab711b223844118897136224f41cd8a29125e25d4ad7876506ae25b411e896894530e6c1d08a2922aa28e2533d14311b12976089843724b128ce1fd83a3088d274621b950a918b1e0452647f987b24cf416f954c86d30014525836914e60e5c7ae800d14650da60028a4b14661fe424c83690bea55ac31789d10f42119c011801b08ca1b9c0609091118a12cc24d8f16948b18443e54a418c4e169c7ea4a339f622972006cfbd001924f61ff8f6e926724f40938932945b14ac88d42e581fa0b9250ec61925510eae21483aa85cb30c417240058c76001432e801b018a0f0c12987131459276e2b18e70939b061c7e0480f8bfe276a13ac80f0c4900160028a732d6e54f450e82750a7a008c00d863b017628cc2fe85ef139928ce2d39163139128760028a7304ea17f42ae85ef0a7a28744e6c62511b2208c4e689f2943b09d42b189c8939b376c53349c98b4e1fe452e43ab875651ba4d8c1af1305269e73a856692fb109c5024979879a55ba1bcc37907ed258e37287aa92af29e45378b07147125362ff85fb14f9251e2059314928b10bc3e64933926644642989010927b049c499852b0a5a4062335c5cb28e909d649e866b128a09d43fc49458dce272249ec6e50cd7049c3a04631884a1c7c0819390800b001428386310cd5199625284bf1e81001628386650c5e1594014801b0ab203cc0024933824e119c884900f0a5e443a332c1270cca141a335c1270ccb1d0413ac7a10189049e8c681270cd61994205951927561cba093ca670be2292c13a8126800b008c002922284eb24cc4e6827514e61594011801b0052554c07c815501821b9c4e88a5c926709d44bc412784ea29cc38e8023003600a4079893d024e25344a3872b023a505c4b18957128a403449984f51066041c305955e92c709d4539802900461cac08e94170c22141c01680dd134e503c2e181b3146625f40c389b0928f29a406e8962824f24f44a3853d0052006c079827514e6141c01189cd0a8629a439585c1233e046405e8126939b09d44cdca7312bb170c283494784ea29cc28389570a7e273249ec27514e6141c20d893d133634042e185bb11f624cc497895d2d72251a4f6c50706d227362e08952933709d4533854d14ba25e653985c10a0d24f6014801b01e609d4539894d12f2255c0709553127925e613a8a7301ba036caa989ec929b141c7d086310c5e373491142758e3a46344bc8fd7139a09d47a8894d0052006c07985ef22b63d5c522494d92ae25342f6915a84eb3f5c4bc918d072e) (q (ReplayFast.packedGroup 6 0x46c20895cb127116162fa951b2aae16120dec7450bea555ca8d8a25037a161653d84030c72109cab185590b0906f62fa951b1ebe555c333866f0f1a00ac01081bd24ae3d6c88591210afe426a3a2c5f51ebe26a21c7c39b071e558c2fa822d045e546c31a85e107ee10443a2808b12b11d1600c8021005606f40bf81ee871f0e6c2fa8019004200ac1f187bb02fe550c31c838f03dd1616531927312b1154e0d388c8871f06f41c587370f550a36159891e84bf1b9ca98425b8fc2506209dc4032a8d03d62a98638811704941158019004208bc114802706ba022c2c2896b01ea1d5412d828d0e8a0e3c09d835701e207647ca8f97017a126434286e91f4a1b5412f88e700024ef209dc58512d60a343a2822f0456022c12d808913ba04ec4a181250032008488c80bc827704ec09294628277266411789fb13ca0a6c21183050276508c4044745851a096c04480f50eaa25ac0458229085210d421984312d0a287c515899913ca27ec4ee83091d5e399a146c96b0b0a446412d896b024a08ac00c8021045e009c05e8943023625ac117822b01ea096c0928019004202f44a1828d045a08ac21882f6851b08a4092959d051a0d46081810113250a3680583332009096e4b5828d0b0903d64b58585045608a407a86e7052503d66e6808b12d627d4530812507c6199c11580190042009c05e8def04b60e540f788c90f1e521c24a83512aee03d21a8cf971f363e8c7cf8f8d1f4a3e7425a891284b737340928019004202f40df835d011625ac530843308620f8c333822f045207640d38351092a30cc12d8f9b1ee63e7c7ca83310e8930ce092959d045608a486690b9200e30cc8244def845600643c892cd072937364b591190b0930ce19889e494c327d4115896b045e0e442c2878f2a6127d604581250032009c0788faa93cb266407f89fa92d70eec2c2491f93ba05b44b54585936e022c116822f0b0a373448f89c50852102c1fb491f811616142ccc3091f311616092825b8032009c078408b81b6022a12cc72b05f1026680282b9202d022e4db83bb0132049404589d904b210cc4c7959d01fe402a12cc22b0132433411490bd136e08bc1ae8391071e096441c927d241e239c9c190ef0b32126437494dd21e5096601e92cf11961a14879878f21ed022e1148099217a08ac86689b7045e0d7416a843118660e44045884724fa08dc48f90f481174e0c12d825921de1a9c045859921e6135478940998736036c4db80990b0a10c448fc22b045a54c439882f88b0b036c4db839b024a08ac00c8021045e08a448f898f0866250c1c8838f12d6060c2c289e1228602f44bc458593b208ac1d189dd14c227e42c288fb13ed247e06d89d901fe0494103959d1bde247c4f08429081648ba48fc1251272402204cc0db07360494115822f045202644a1898f123e0e4421889d92b3a03fc80b9005046e20f447a92d2923f036c1cd822b013226dc114891f01724ce248fc0db04561e044fa86670042279424a891f0912433a48fc39b01b60264115822f1286263c080839b045e036c4db835d045602644a180210cce1e0424a891f1866060c4f2898f13ea181c3b58ebf0415247e4c7812504522764ace80ff202e403c802961b2705026606d89b7073604941158019004208a41ae896b123e02f44f28293011a3c7c7868f0f046e20e490793831e2e4bd4ade80990b324a5478081cb1e3502664c7822b1e1e0e6c11783911e4610c404c89d92b3a0414773491f81b6450c4db45858faa17fc3b58781134627d448f85ab0fce1614b0150c5856e431415990e4856f0ae415b90baa2870e6c88c51398032008488c80bd051944663749530a22f0c54ac84b51873a2d423e8c703222e1f442ea85df0f760f9c37b511787c60fb43dd85d90ded443e130928ea2130bf453782f6a1ff15045504f419fbe3d02873c67106c21ad427550df85fa51ac53940f3803a004c07950db8f02585a868d5ef0419430613d93069c4f184c7135091882e0c0cb134e9f88320c1c74f8eb8a03310dc9bc5013a026234a2a3c6030a8e122429c50119d2e2082382c2a50e09390e7218549250514d62a885c88a1706242d582c288db0c1c9cb4217886e044c10b413d89ea150c40688af0fd204f42858535011211b424384eea01b1c74912482da95a20b434a4e878b56189a3c3ce870f9d1e0e3c387830ce13fde2d58a0c9fe74cbc00b92cc9fdb036c64295b09fd30ffc06d91f92d4d3f5e3ea8a3293c71f544f14467853a496417b922d08ce0b227eac3ff21b624f27dec71f1c213ec6900862c9edf1be4ac44f6da82a08327b1d6b32569278e20d89e29ebb12cc4594dc9806e04e42538dc89eaf1adc3a886709ea31ee42ea85db0f9e48bc1c44f2b8f02069c8734ecd807212cc031960a9d970adc07142e18cfe12cc17084729d93033402780049d2712dca494a698cc20ec418c86630cae29a2225c3090896569a743c6bd0f761bbc0c04adb8ef62b6a73ac06926e1375602f8dd49cd307044d64e4780fe49ba40cd3c525f20db21b0c6ef0d7e19c218bd11b203604bc791415b82b60d8418b8819032938f63bd92989c4f17cc2ad86369c3f1804b2186249bcf05149904dd7894e53b2002c005240d340600291389863001474341a9800a06a253ec0051d9529e600295e094e70014749489f800a) (ReplayFast.packedGroup 6 0x29ae12b939a94c7593c712489187d659ea344c3fb11210f5e34495d286530f5c1944a61884a482a52cc03d29d1293e20f92ec94870ef4a954a35876e47f23c1c6150f061f3a515c8d724025382512c3210ea51e1e3c392a8944710bc17f4a1fa332189a4b9c22f045625ca50dce9711ad0e3e208838e93fb03b4946458593fa161438989fc942f09645294a13826e1442507c43907ed27f614689b68dfb1bf4af1422d845608b417c82f70e3a3f4a4fdd47505be561a4fac71f2261046e1e3811a93df00f46d392ce93d70c54a5e49e180da4dc48979367224925962f893b291e3106472c8e2a8ccf0e7418a95ea871f1c4cb3943699046236434a41218bfa4aba04cc3ff083218044cf844902563a72010c121131e049400c8229004e026416880f106d200844b28f990452049400c802701e225947ca8259071e0c2415a8e0d14850e3e4f589e113f217c42a7925d0faa17fcad44021931e048404c822905a20da40928019004e03c416a86670456008427f8711071e58fc12c89ef1f2e3e9c2a482b70c7e3e844788555241e49b46e98f9e93df08a486289e113f21f541464259845608b412c438f845202641688711131e04841b4822b045a0e3c86289e10bde0ffc2a489a504b227e21c7c1250032009c114809905a203c47cc4369824a006401380f1149e27dc1a8c30924d50b462089148813304941c780990242263c168808b06a203f4a0b89ef0bfa040c50089fd142e596c20a87d506d127be0818a128cdb0e746d4435185a202640928021004e0d444b2811d1ec90d4616881250cda199c0108229004e1c4408e9017282e40147b282b90e5e27e49a789d881330494114959d071e0b444f7896509fe1c441a89005202e026411b8e630c7d27be092838f2b3a0d447b242d1845a08a4208871305a1048609281210145261e06e898693cb0ffc75049cf860e261a4d9c305020626f24d2c41b1349234e20188d2935308bc11493a8934b1f547a249998836105c50b4993945e1074500498f91f6046a4c3c78f01fe3b02458c3bd116125fe1ff85f10401096621c825892e7581c1de839092e3208c46c8ff692d716a4506496581b603744f543ad875a443a48fc88d111e21fc41182af2d4d232630895948dfb2234900891911910a362b88019004e1bf489c80f1078e00ac00c817704524324875905d051a3eba37ec22b003200ac1148027024a25940bb90c921ae43ac82e891f00820acc15a8faf225a03e428b851909fe447488386871d9a1bf423b8f2521f6226c1458143241e44a49e2901c92cb0f1c12f42b7856e3e5415a8f9892b308ac117843529e1250e1598e009273180495b49318606110a172c1f705c92326a3a946d2b0d20262fb94fa8e8b0c0c6d4465f845608b421b865e86cf17fc3e342e5887648ba16cc7eb296d06ce44a888b0d2906b64bf816d1449028ea8f80a28233246443f82d90f8d028e337842d014618ec4c540a38cde10ac214842f085a08ac0108229004e0b9451589f9147a285c0d689d701460f2c404811912be03fc182901f204640941b39001066207647fe41ad8cde10bc2158a1713f20a6c5158401085228f418a842d0826008401581b3130e061c3a288c901fa386c0d648c9885e10ac50b8429147a261c0c3802b004210b40d9822b21260b6c7ff4745885e10a451e8987030e00ac010842d03664252172c7450cde10ac17289d92a7a10a421589fd13f625c40c388c9105e51ea464c429085627f41cf8315080221bc0b6833c901302cc05142e585ca19bc2148a350f5e19bc20989ef2c3e2892172c66f08261834417820f085610bc336866704561cbc17242118e3e041c108478f8c023ae23a2c7550cde0f8c3dc85f70bd610ac214842f085a104c4f78a750e8a266450d8a2301c25a9c41092012a7a4ba44b9474588021ebc5078a3514c60a6c6d5466f845a08bc20583f70bb63dbc04d465f82260bda2f0c55d02a9028e11582290145161620896728243102400c822d0452009c09096728ae30f4412f45619c5a51ea28dc415082e27f224ac55f1ce106f63b6911682fb106420d89b28237046c337802b0b7615c400c85c302fa17042fa8021045225fc5128a59037a26a40fb86131fc617a452383a3092a02f44ac808d1e421e7c78944958cda009c71384fc837b29645358a2512fe00843338495003200ac0be8207031206d40b68489207d046e51285f5003200ac08d81770a36100c4bf816d0b0a156c52381bd01aa07f441092012d2a546c535455b8c76273a0dec97f02da199c32f8019004206f42ad8561090a2964936904f20a2127482a41bd883217d4319860f14d65ae42f881bd14c516161c789591ee6036c06e89ef08ae298a28dc51b0bea18d430995451261146e0158019023605dc51285f50a363d7c4b2451b8a3617d42c280dd1ebe26922c2c16d024a0e3c7b9451b824a0e3c2fa84571ebe25944c7816d01b63dca1c7c019004e03c422b851a837b17d456a85590e22557208dc5f51ebe0e3c116822f2aae18d42f08745037a0ef4ac6811b0b0a10c4ab183f712921044045458594a619b43338021004e280439781230e3e041c814411b8e8a106451283fb0bea3d7c1c781bd077a1614010951b0cce18d492b85f90bc208b4117802721e243bc2bd8579212e083487c920107162234ab183f70886))) (q (ReplayFast.packedGroup 6 0x4482098c03d1e46002c88882e3220a09ac893847f2236132416d93c50d5e04c44248fad10ca20a418682b5225511fe01e8f2300164444171910504d6449c353867b08fe309480d447f807a3c8c005911105c64414135804d099201e411882571392051c44e828e85c700f479182e32036145c88d814708fd145e171901b007a3c8c00591110a2e44bca6a849909aa263489394311f59145e171901b007a3c8c00591110d5a145c4c68fad008e050c9b6912709aa207228bc00b222200f47918079093212c493b912688ff0b8c80d8045007a3c8c005911128ce30cc893912f0a2e232c41c927d241e239c4f093c3214612d423f91208a2f0aa415a82b322563eb428b95fc85c700f479180450016444403c82e32236149c9d2912685c700f479186b31f5a01a40059111186605248979371108e49f46db82e322560aa428b80f68d6701a4343803d1e46002c88882b329de04a4064883913de483c281937122360646619912e807b002c8888037007a441435991270d7212cc88d94670322406a35cc6b3224e00f48828687006e002c88881912036519c88d81391e4e3b3489785010fc9064609681908d6700f48828687006e018c35384b911e6246c6ec863da25644bc12ec733223500f601b80630016444401e91270cf61a9c12e9371278a44bc80d94d50932130c6ec911a84bb00dc423920f24fa23d4a558db709323eb4414912a807b00dc031800b2222131c01e86b320360b6c6ea87f30fe249f49078db704ba44ac31e882928ae3eb2359c00b2222519ca6a911b1e4e44ba01ec00b2222131c34686b900c600f480d946729aa446c8978139097a4dc4890884b1b865a349af905b1bea428a01ec6b3224212f401e911a8d67002c88884c70d7200dcb4690a31c1e18fe3d090f883230b6c0c88db7225618fc89387310e6e44bc88d84b31e3d18fe35384b913da164a169c7a12241064603188391082483c9af9371278a375489791270966063639a911a807b002c8889467203609aca45949f1f5a0acc430863e8017064401e800b1e4600dc25384a10956446c882912129164e047d6905b02661e8479190f9039a1cd4487912e801700f424c81910d6601c40059105008a126c24e911b22420b4c9a490f9031a211c145d27d28e6063e3cd9132831b09746ef945305aa406c851807327ae4b32005c03d093206443598071009a36d427f818f024a0b4c88d84a322424dac9c0913320b601040c68839107a483c40088651bbe4f3480d814300e63eb415980e3001620540df80c1051643e41d08310831f064401e8499009a063c88d84a322424b349a4936b2702428c87c913320b601040ac81c31029063e0c88071119900f60c8807112ae3c8c01e911b031e4414466c471291644ac7d682371ece20e20c7c19112ae3c8c01e911b09ce0b4c24388cd031e43e414581df0185255e4ab8f6b22353e5e8958731225d255e01b81910a5604e489789570fe649f47a54f6b806e06447b588391f2b36dc7b7c73722553dae0388f67a41e4dc431fc735225d064603891270cf63d9c31f8f23006e376452c8191223518fe8938f670d6600f488d941d0c7d3d9e89386b30462095c24c84ad094a127c2548f232236441489082d30c7e013413894ab00e620e480d920f1bbd18fe893823104ae3eb40c88499095a127c2548f23220a448416980470a2a03cc13841919f5a19ec35980711c9618fc791803711ea483c110859320360b540a280cd023a01ec8518f670322025247ac67b26f518fe33d9413046b483ca2c93c5203500f6359852d203600f4893867b1bfe507447294591f5900f6296901b00e600f47d6804728b2050c41c889b291a44142708829273a44ac14586811b6e0ad487c8041046a416c1999487226500f6295912f131a0acc8828db509fe00f441e88f50e6218fc895403d807a3d2e6db87e58e6244aa169c6b30292051c7d6901b056600f46ef87e505a6211c27f910524fa36d44659126831f3d2c359807107de211c45493cd031e4c1240ec81d119a01d405f80bd051607647a590f8919b4444466828b269244847abc5a11eb6317a466d0a321f223341f788469e9750dc82d4f4580f208c412b826b0992449c05f80bd0cf6246c14781df00da428a793c1391e3f255c97c8daa9ceb09ec16390e921aa4d6c73a901a9e1f1a9489f93df11ca416c96a8d652186428a786c3ef11cd22ce45984cb1f5a3b2482d4ebf8eea0c841c94eaf89ea174a018c7a700621eb2003c039000e0fbc3f980949d4300e425b93b89d3b12dca694e97802e004c0dc436b82b20dac0e181949cff07e451c83f484db10c4ae5826c9cc7311c63a8c73168225c64b881ae9c730a748a74e2d9cfe1482233c169040909b6218829d05ee09b42088467147207e4a504467882210c414e83f52522119a713c3ff255938961e4911e9c2b0ffc446888f2402208c31681c5040103a603680e8936715244d94477808611da700c4ab1fbd12be2588f4a876712bc1d94def80c64efa6f0c6a126c537363008e1492b31dec4ac4dab80c64dc26d3c22f1ead154e1de85529acb0124793495d89d225724d8c27f1ed5076e0ed8de084770cdc11d489f87da227a347c68f13611c263848e389867133c91042e786060b9a56ac41d24350af620082bc8577101415d4a7ba196359253ac6052631) (q (ReplayFast.packedGroup 6 0x435448986d52146055c47240d1a24e444489084a90d4a416c06890a31eb637a40e288ad11da1b34899834b03de2cfa068c25304a201cc72480f5283e103411487a90ebe0d1475487150e4a4b0408e821301a103d689080b501ea14120abc0b704f602e49ac90d4819f0104a4b90c6811f00d4020818d218d00d602090c700f6406c02e905b1e4600d404781572222033c24c9496819f435479191270466079c06786bf225d08ce79190d500c608cc89341579e46023c86a806300ba449c82d8035095a055c119d11b027252920abc05d224e12b404790d500c6416c01a8041218e055c135912b122e536c4768133046509ae82d803500b20174893963b2cc644820abc05d224e01ec80d8041218e416c01a808f21aa033c89786750e6644aa067c6a700c6016416e891b1e1619d47d6912b0a320b1c6f3408f80ba449c82d80350082431c067912b0cea055c89786a1011e444425694db00ca1b4409c813311da446c119cfad26be532c9e49120811f01748938157225e1a84067912b0cea0104863807b2036416c363823303ce1b4488d88ed26be023a0abc0cf225601748938041218e01ec80d905b22961b0413c90f9039a09ac888823303ce055a135c4ad0d4a271c77441e789860d6a067c041218e01ec80d805d224e416c067912f229609e487c81cd0e66446c25f89b4819f01748938041218e033c9af88ed03ce530488d41e7ac2a5a22067c05d224e0104863805920b6023c88d81e72d1258ec8888499224201949e4408f897e04e42958df5012e444485181cd248e43e2020c07b20360174893905b0082023c135912b0d26033c473927d2956395c7d640cf9e46449c13880cf222109c600590d5224e08c4363823304e21b1c03e822b2296539417a86ef052e0dec92b87830e5d09ae791800b21aa449c02082311b6e210493e935f11ce033c88886c70466429c73486a1214644bc8a5960529c908ce24c835a819f12b4499408f80164354893808f24fa239c067826b2221033e03e9438811f52ac4658db71f5a0aa4895851926b501ee067808f1e46132426d807a811f033c24c808f218e0174893805f025a538c1198fad1cae44aa138d3c1225d033e04790c70016435482d8041019e44ac6db927d11ce0174893821504d719ec35286ce84670174893808f218e416c0208db710824d7c00590d51baa37d4a5184c1214644446e09120819f023c863800b21aa0174893905b0082033c16f912f0d820b5433d869310523eb409480c929560acc4f7884109fe4d7c2408013009a09cc92f8f23052e37d41be90a2819f002c86a86af1f5a033c10ad2612221033e352867b105244ac41f8db6811f416c34d808f007600d47d68f23031a4444296911b09b62402047c69b00b239240678f23042a09ec03b8dbd011e509a10ac0cf1e461a6c02e912721aa4f1442387ff031a4444296911b09b611c493f8901225613fc7d6812901923b2a0c6c69b0b45033e34d805900ba449c82d812d019607340e090f92146033c86a93c510964d7cb6796c8819f0df413c924701024c2c047d1110d82023a065c0cb0932033c88884c302af26d488d40cf825a536c298852d0c79032e40c90d5025a49fc930911129b614b489585132235017682d805d203643a4065911104d63c8c01a812d28fa435400590c700b24a1c04190a3038205647078df521f21fcc143881327a65272065c05d2036032c058911a819701747aa40b18e6a023e298912e80f74444296911a80bb416c065807b00e601fc03e90a31e46444486a90e9006a0174058912109ba484c899863f006a0cd46fd808f2235032e11990c70196448426e9496811f09c4a458fad0266023c3fb887d075244da065d287222243a411990c705b63c8c724948921aa416c0e7803500c6169c72580b125ca12ac85185730aee15d404a87f1241e36ac897818d00c602543f8920f27060d746e982d527620854109873105ae117c111805901fa14f429482c5050e07d40dc935902ae055495280d5019e032c53d85eb11090b169078dd305aa50eca4e840d058a457c7539554858b10340aa810b058a30c216dc4e1292d08ce82d813121aa43a4119911b2916519c26c8fad22220b6c89082e31e460a0c02689c885c70acc0208133039e0194709808f22661fcc93e8deb0f3a43e216dc2b300824edc791813300ca0b8c14090f904e2219a119d05b0262435487480410d1a0b6c89084dd276e3c8c09c82e3050243e4138833108fa120c27f80531f5a0acc119883d108220049af849285c74edc79186bb26161e6c3d0835d226643e4138836e85b7416c09890d505b643a4171830d1e460a0c02680be861b169c0448139097a073c5588a8b050207d2171d05b21d2010418642dba1d2010416d912105c60c3624c84e1098e3c8c88881cf00ca14ac3ac8f9685c70b6c89090e905c63c8c141826b2296116c88842e3824a14f40208089097a073c0aa809710521fcc895927d1b6d0b6e092853d21d213749db8f2302aa20a4a3e912b22221a0415a892e85a70b4c87c427183a60734890938120b504c600590e8807b076482d400b8016444401e8f2305c6441413591270262406c23d912f05ba09c409281430a223eb2138c2e3220a00f4791800b222204c480d847b225e11fc88d826b224e013426480790462095c1388f450976) (ReplayFast.packedGroup 6 0xcc8888037224e4e042708db52242521c899807521aa1aeca1e8247136201dc1418273260e431c88d90f90182191c00d8f2b0666128c7ad8d2c80eb43a40198035006e449c9c09121000a3c8c27080750c8e3d6c2d090a30016431ca408a6b21f101d601b9127000a3c8c14480ce806f00dc86380051e46023c26d911b09be448424c803322221a9401a807511ca4b54861852d2146406c09890d504563b24874941d1f5901d601b90c70cf6023c24c80332666444201bc08f000a3c8c01a803722660d3ca5880b902f500de04784990066444435280051e46137c89080372146430c45688ed0d9900de0028f23011e136c88d80332222392403a803721aa09eca5986c108b500de0028f23011e00d40af81d9108644cc33b8075093200cc42291108067001479184c9011d001604b9127017e428c002911101064a1a002c035012e449c01b90c7290243e47248057017e428c6fe90d500c6088c9c0912103a608a40b48e4b08be12ac065901b1d9200147d680c7006637c4952896925ca1fcc3f885750ffe483c9c1836506be0574a4b94a909b213fc88d813501c6101414d83e0819700dc8638097224e392401a8057017e428c6fe90d527024484255948121f2074c8748221025a539c42540bf806a025c8939381224200dc863948121f2074c044818303e602fc88885a11eb6061486a827d167d02fe01a8097224e4e0401b90c7290202240c181f3224243e40e98057098e4a1ca3e9487003e435489983a5064e05da01bc097224e00dc888947d00f500de01a8097224e4e0489084ab00ca00dc05f90a3039202543f987f124fa4b5486186ab225e3d2c87440bf826243541158035012e449c9c09121019613fc01b808900ae057c93a808121f200bc70380bf018e1fcc89987ff290e136488d8f5504563b248748fad1dc6520a065c07b006a025c89393812242015ca42911106fe44cc05f90f90d1a120426c911b09320a0493a90a30b423d6c0e489ad18ce1fdc93885410b6502fe34280371c0e0ccca5d4097806a023c24c809721aa034488886a5017e0dfc89980cb09ae44840c690c70b62237c0e981c911ca43e485192d501020df4248928a831b00d404780cb09ae448404b90d501a2444435284990d36084c0c6808121f21f8c85140cb817e446c06594a9218d02fe04b90d501a2444405f911b0196431c109807d1ea9032e04b90d501a2444470290e8817f023c24c803509ae145428991211f5a44ac06590c71c0606fc0e480bf2145032e04784d708f2025c86a8089006a015c109818d003e02040f98178812f023c24c80350d4e025c06587f30fe249f496a81e70466135c26185150a2644848888fad2256430c11b90a303b6431a119c1e701961fc4907859305aa025c044803500ae08cc86383491b6243a4aac93c502fe58a49f0901a8467032c9af88ed0d4e023c24c90a683cf032c9af88ed011e126401a837f110e44ca065c0cf012e023c24c8035069243a46f78fad295214540bd911b037e53b204bd0e9011e126487c86cb011200d404b8fad0196435414a86a713e637bc863935f2962079a065c033011e1264068911100ca538c863821300fa020480d90a3038e032a04bc08f093200d4119809701a3021406842338d96022487c90d5052a27cc8638229296244cc33b80e9061605c68518ec92035025e88890f902e2084c03e80812036428c09681c7012e08cc8904171a22243e41158171225e023c3658089052e452c80d812d0a5a025c88d84d72241084e87480d122220194352822b011e126401a869b031a43e41098fad006604cca6d809322564d7c47686cd22660dfc38a893a84274444352808f0932084c85181c704661f8c89042338d4a023c24c84d71cae446c89589c71bad084e01a80571d92406c09680972242077495e4097a2221a94044808f09321b2c01a85a703a613c404b851526be0dfc0f3c8ed0d9a44ca0b8c6a5011e126401a81712242074c94988e511da4b549af90c30a6237c485180f52035063613c8ee482e3023c26b8a2c81a3034487440f59d923eb2068c08f0986446c06884c522421b1c24c89b5045600d402b81d3039243e4851815f1b8a0df4017827724be29ccae240d1811e130c88d84c522421b1c24c803501a243e487489b50392428c6e2837d0b2e09dca72920481a3023c261911b098a448424c81d3136a43a2067c131218d02fe02b92bc811f00d402b92a70e2e120a03dc13121a900d601a90e880bb131493040599eaa446a020d26121a900d602e912700f6406c02090c7006a023c88880590ae602fc89080cf09b6446c07a80d121aa055e8a5845a81a312a406840f5895209ec86a80d1a6e64c1205fc0350082431c34d92e080b3023c88880350082431c02c807b20360174893905b01a2137c9b5913301ea446c25280be81eb27240a3828504f64b3487c90d51bba428a05fc05d224e00d4068936b226619dc04791110d4a1b4402090c70d3600d406884df00f6406c039805920b6239c472881301ea094c06080bf27ca0c9c0df814321463eb40ac803b02e103d602e9127006a03449b591330082431c26f927f09fe023c88886a520b60a1413d90f921aa0cd411a8fad0c9a201c89540d1811e444401a8041218e1a6c02c807b2036017489391210952033c26d911b29520344142827b21f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb414587f2806700cc82d8005220a001c13e90c70d0e0a0c7918039050243e4874822b006a44440328a591f5a010c3f9927d1b6e00dc895911b0e62116a021c005220a00e46ea8f6102e100de0029105000e09f486390e905063c8c01c8f94806b0014882800705063c8c01c828121f243a413e90c7006a1fcc3fa924924fa21946db912b0e6244dc8978441012e001c874827d218e001488294ef1f5a00cc82d82831e46446c02b804f05be0c3a01ac03320b60014882800705063c8c01c828121f243a413e90c7045637547b0901b2146519c7648035223500ce0029105000e0a0c7918039050243e4874827d218e07342c7884126be0db480d80332222519c88d805709660ac2019c4a11dd1001e8748049218e010c01b80331e460014882800720b604b480d94672222128403284cb08ea01d487c4049808600cc7918e4921d204cc0968fad2036014403e9428808701240198f23000a4414003905b008643a402a901b00b222943fd836c80b343a401b8f6f00663c8c02a901b00be0124003905b000a4414724867f298a44843cd913308ee371c70985090942431c7d6911100a20214a144055806e01240198f23000a4414003905b00861aec73b946706ba4444250806501221fcc3fb924910fa01240198f23011e43e432a9136806f01240198f23000a4414003905b1c92446c259805700aa43e415890c700b201f48a59429225e00dc028852b02aa444454084d103e9016688d803300ae01547918007000a4414259804902a62ac454085c503e9015e88d8f23027243a202ac0331e4649d48518061000a44142598049000e416c02180910fe649246e38074809300cc791800720b607340e090f924ea428a019c00720b63924a1e90c700663eb4024901b00aa43a480d8fad223604ac00291050a06032434382b313dd0156002910500861cdc8958509057243a4b0e80551006444447c8c33273244ba02ac2b9000a441428480430b72587424e8803224221043cd823b226501260198fad000a4414724943d218e1a1c03b800720b6452c874912f0092446c39b912b0a124e6447c88a308ed01262958056806700148828e49287a431c34380772bea1aec983843106ba001c82d8047009200cc8a582ed028624249cf94010176444424c84e903324484851806f00a9012627396388067406c0238077223601240198057a74a4442019d0a300ce00148828e49287a431c34386bb260e0d7403b800720b6121c24d8055224213a44a68033018101567ad92ea80673924a1e90c7000e416c0f78033031d01260238005220a3924a1e90c70d764c1c03b800720b649d487c87fd2222126c0029437220900ce0029105093611d2003c0070ae600cc791895d009213dc8908f5b03b24af2019c057223600148828e49011200e425980592146018401990c729020154a5890f900fa44cc0e383170d0602443f9924908e61404281912b11aa3eb2019c0592146015c88d80b1006643e2058c005220a01842598f611eba1fcc7d6924924fa28248958731225e14bc027c005220a00e434392cf055212cc23984ff009e406c06680f880b3001c2b986bb0102016492b911080b339240408055218e49d487c8005220a015c88d84b300720224115806511660c5c04983ef0fe5015e00386bb000a441402b8f230072016424c84e3099a44848888f5b00ca49d404090f92616074c1ae80950fee21f41d39137088243a202cc0571e46001c2b98005220a39246d9911109420164890879b226602fc85180cb218e015403e80b12035032e0029105007218fc3228f60817f0164890879b2266015c7918005220a001c2b98db32222128439b8e4924ea020487c8055218e0ccc49f8c3e80b3015c7918005220a001c2b98db32222128439b912b045639247ad9275010243e402a805903a6431c80d8e0301e9015e003857312ba139c27b91210c8e3d6a003c00700ae02fc79184e7136102fe002910524ea428c04788a124e21e8489084b7039216d204bc005220a1cdc87490212255023e00291050f421e748908dcb2265015e88d800700ae3c8c4d884d52222055c7aa40758f3a44ca02bc0072902431c88d8033800a4414259804524ea428c3d091370f3a448431091330392241a003c005220a00cc791800700ae01d488d83170966054c558407580ae406c00380598162085202bc00700663c8c00291051c9201f48a5805521d244bc86380372236519c39b91112256128403286ab20424b5c2454037a29644bc2958214800f00cc79190f9045600148828e49093200dc88884d1099a02144869121223601541ae81d3218e015c874898d02723eb47498ec90fe2428c40b8061000e065202bc005220a3c8c0e9911b062e3a4c3fb9271226e18842db403780663c8c0328499000a4414724803700fa452c02a90e9225e431c35586870916372452c88a922363eb4924927d028a266a01bd01b00b200cc791849921f2138c8908065000a4414874812d1d263a743f99133249252c4a5c90c6806708ac03b80492bea00cc323815f1aca139c26a802f021a446c7aa9110806701dcafa86bb260e10c4724943d218e01241158005220a0e4c18f802f0066126427384d522364444296901b019a43a401ac98d1f5900ce4ae9121000a441410a8487093a168462f40059c9200d402b80051e46) (ReplayFast.packedGroup 6 0xa3200cca470042011402b8055003200ac1178229004e103c0bc966a804f00640158177035a0e3c1ff822b0452412c70590472092009c7b982b313ee27743ea91eb13f22084025825913be276418a9158804f0e3c00c802701f203c4388855d27d1015e2b8802080ab046c12f404580420e3c051804500aa015c20a841b04b228f202bc0a300aa28bc2108a1680ab146c4c940458146022c4ac8045083605f44cc865f12bd01164a48a53084e10944d0865f1401008602f8055071e015c8758021126a017c4e2805500c20114031c61300b1018602f8055071e015c71b82292176008449a865f137626dc14d89c5082e0ffca0b82e50c3203ec07e840f00b21c744df89d30bde537c174832d1d16216202fc055085a19ba02ac0550ab6271202ac98b045608bc21f805507fe01844eb805f0b0a0c0c15489bb0dfa08b41cd84311d1a270a030c05500be161418182591375017e8758055931e274c0228055009710d40254055871e26dc12c89bb06060ffc4c58419087e017c4179201104622348f5844302d20e6c02a405f84b24ad44dd40598bea55aa02bc9b7138a58fc18189350cbe26ea02ac9a91385013e1e48e8c80971e2c3bd92fb12e501261fd88f0808b274c3ea89d6808703847588dda8083180474f403f886e4ae201ec2411c3100de3a086ef0e8500d608b8115005e06a4ae7400b8dce001e14a804b051d00161c3838107ed00060039127000a4414000849f2222126401b8679109a001c8938005220a000425c8f230962446c24f91110016431c874804b186601e425a9121093200d42ca90a313c24354363858b04f60d6c860945b0182006c136824c806b001c8938005220a000425c8f23093e444424c93fc801700d487c8001093200148828007224e127c8888037096a448425c8f23001607840f290a320b64b1c41c920f28a60102005c001093200148828007224e12c488d849f222212e4791807911123eb48748007224e0014882800109723c8c258911b093e4444619912f093219e40054035800e449c0029105000212e479184b12236127c8888c33225e01e425a9121093219e40f4888921d23eb4a8190c70017515c00582b3107a435443286c72bf20d6c80d400180023c8c0029105006a001c3299126806b001c36a9126800300d40039127000a441401e90d50002446c2729121258a00d4000911b099e44440039127007a43548748005220a23940248235007e3eb2000c001225643a401e90d50016431c0258007224e1a9c00291052c6e149c7d6901b02860b1c9964001800e449c01e90d50d4e43a401a8005220a19e4368830b11ce239480d924900e619f47d694590286033488884cf2236451c0009395021100f68748035000e449c00291051c9201dc021869f0d4a444426784d32236448401e8045225614042f390c704f6509c34c913328360eca022c007224e00d402186a52222133c88d86a1225e001488286d511ce49246a88fad009e431c02292df22661d7436b404f84f6553a021c005220a001c89380432c9101260029105000e4f748934043806a001c8938005220a00fc0228fad218e09ecaa7912b0086140488d84e5099e05248908f0f2221010e0029105000e449c33c86d111ce49242374035800a441401a8f23000e449c3298005220a001c893867926661b4c8888037800e449c3538040806b010c01a90d500ee01249d7905b21d200dc8888007224e0014882913f11ce49246e391330f3e43e4a6c9136809300dc888803521aa09ec8638007224e001402491048087001c8938037222200d486a8005220a010c13d90c700933c3489f4043a242001c893803722221a9400291051eae191c9ef905a807b001c8938005220a011c0258fad1286431a01bc041006b00d48958007224e0014882867921d200dc888944d225e097400391270d4e001488286791bfe2394b1b82351f5900de09890c721d2012c00391270d4e00148828043203600f401b89c91f5a58dc88d4043800a441400391270cf2149c034911b1236064201ec0790262431c01a912b21d2012c00391270d4e0014882867929aa44bc48d93c3000201b447388e5247e428c924920f09fe39d47d696372236051c6f1803d017900d609890c7009608a400391270d4e001488286790da2239c4729249241e19f47d68035222200dc14290e921f24f1489e901b2146050c76492cd20b622648904037800e449c00291052c960fcc0a1911b21d2149c80d4035800a441400391270d4e19e436888e7249219f47d688e5046a43a2019c1e11fe5001e00390d5019e00cc791868f253e36e2019c03321f20014882800721aa00d401b905b039e018c7508074806f00cc87c800721aa5204067403585a600ce00390d500c6001488280390066431c01b8035108e212c924935f012a06fc0e681c720b6010c8514037800a441401c800721aa128425b84b32222448488d88e328ce01248514035800e43540318005220a00e401a889b114a4b543fd8e09012a024c89081bf038e049401b90a311c64444982857326b101268748e0f2035010e0af8843270e44ca01bd01b025a43a201ac00721aa00d48958731225e36ac8744035800a21e4882403380f6001e0029105000e0a0c13e82811e46431c87490f9007200cc25084b709664444890911b11c6519c851901b038e)) (q (ReplayFast.packedGroup 6 0xf543e2876b2d620b1c12f83cf0f5e301c2d387a70eca289a16dc2c704be0f3c0d485ff03ce17bc23184612b921ebc60385a7105e24dc2b089aa84bf26040d485ef08c611840f387af0bfe301c110882b1be60b1c12f8427084226ac16b8a27146e06c43c083aa84bf0b6c23184610352079c2ff85ef0f5e301c2d782c7087e097c23184610352572448e81e70bfe1f1c38e85ef11b218a429e8e7085b706a42ff81e70bde118c23095c911b2460a163ca49035217fc0f385ef08c61184ae488d90c5214f43d78c070b4e223c48e83ff0836268c22387c70ed60e6c38e828b8f4e1eac39f875d03d31b64032407b80f64d0a0f3c1e703d220ac53b8221835217bc23184610f5e17fc2e941e983d206a42f796b714ca376c4f8929f144e37cc16341e9844229220f3c1a90bfa079c1108a231491079e11087bf062e07a43eb892711fa29b44d581a90c9e090471582db0c4220cc0f387e90d520a2a0f4c7bf035217bc22f84611372253c07d807d0eee1c7436f8345069205dc45b81e886931924321845f0fae24a447486cf1d690d1692b849700fe1f4a16dc1a90bf6118c22f82da86671e9436f8a2500950c5e51b827d8ef6503c2ee822d26864a5c393872300ca5334025422d86425982110c1a90faa088453b8415082e1064116899d141627fa116d2fb0ef6218c116422183521f5413e8220861f16fc991893f0eca0f24032877d0f4d08860d487d514ee0c3c18b862114da0c5c0d485a914b627c4372871324d238cc03e8a11044226aa18bca6d035217ec4f8917124d2175403e940f1356090451b430f862e0c3a196d435127e103c3b285d70baa1c2c3818f5100f20fac3a987cb0e4e0192187c32d14da0c3c5138821286a376c2fb8a64865b06a416b8a6d144e16a41e487652806296a18bca6d07fe06a418b85a705ae16a452d86e51c7a28dc1ce832d1042208c900888f1c56110c4d5830314162842196c6e5035256c46ed895b14ca155c05a957710121c5c388968107ce1d7439c86bf1876012a18bc1a90bf617bc187882111ae080c6ed862501aa299429e95770e2e1c441f183e71daa30ec03c87ce861f06a4231845f240222fc2c0876b129e218c4d592b5142109f60d48a7705fe26e41f1843913562844abb827d14c90c363be877300950c2e151808e85eb15740a842ed860619b20d4c1a914e10ba620a866c85cb1c8c3e841db882e076a171c61700d2087a16dc1931c5611642c442d7930216ac53642d38116086a123c2470f8d0b1ea9e8980858b15740a742b1882a287a146c46308c21804603428b88be11842fe8532817729945368a490c2a02ea143c727139509f62a081e684f70f3c2e2896284f315043124273821e09ca13bd5b904e209ce085802e8483118c22f824084e3043cad9426b88ba118c2308ead180d097e51f96b714a906161d8818484bb1f5422341e99d8a14ea0f2c497222506a60d48a4903ca552c53b41e583ca54f412e41e584ba550c99b8a6d14b626040f481e51fc626aa0f2c605084e0794502425d8352292212dcdad1b7e1ed20f3c423044106ae231845f08c2079c080860b07ba06aa12cd587048f14bca3a4241832638ac22c858284771cfc11bc75d00e506a60d48a65046b4cdc119c5590be61c4438b86370bbe3b54b3a851c80a7014c9b442138afa31f20f4c9810b5a29b20d4c1a9266e551410981e912b5084e1098950845f17d431a422ba68e16743be835a83cf04040f341a9835229dc30895950b8623ec115805912b508b620b8419132908ae2f8933703d225ec1158a0714420c0c114c417044507a62a681e8835306a4114822d0b761ebc23184610be2376c4ad882100c6220c30289ae845b256caa98063132108a611481e884574cdcaa989e684534cdc2a68a5a8353169c0d485c3130106a60d485bb14d906a630381a908b25a52111c3ff07464f1c6f94221820e079a10ac5c12aad084e2a181e988ba118492e85f11f69079e22f84610c16499410741e590621f9c0d441db860e49e20ecc16903e906b61ff92728257118c23085d3106e20ac107812b040506aea7b88848353118c22f81890b0506662fe888d112a492c44585370b9a18920cac085043d064620d87af05360ff412d418f831e46ec25091ce831f12e425691a6831b480448c89fa830b0c6488a4131826217343184181823605f646088d282f30a7403991530ead05de230846310d505c6218959682bf43b4879849f21dd05762fa879f0f321ee41f194d682af321c3ea8c7a828b19dc747413985ea033475941338bfe180460b4131884a15247de412d860e4aba08dc5ed101d0426b5288d881eb0ff44d240f18be247ba073c7130e7d02ee217840b0bee02ea071c3c302f503462e18f5e819f34ac0b68b8881970cdc9658238806b19ec3674019803200d205fc0191cfd02ee00c8786816300641b040a38032439a04bc01914d1025600c80e68127006496e408f803206a2045c01914f9022600c8a78810b0064539407d80321f6a03dc0190f0901e600c838880eb0064383407380321c92037c01914bd01b600c877e80d300640d540658032295a030c0191495017e00c8a4080af006451c405580320602025c0190ce100be00c802e808b0f943d8875280572dc45a3830316ad009e2ea821a80431c7c42e4019804218ec0108019071e) (q (ReplayFast.packedGroup 6 0x47c1f9c45b1ec904fe0208d790faa04fc5058d9e827f2c442a483a5008235e43ea835d027e36646648d0d020603c209fcb111af20e941ae854908b217bc09f91c6874b01046bc87d5162245c42ea83f3074a56541d5cd99002206b460d43a596220fcc6c983ff0752152406e925d0756209c18389cf101a0e9223ad26900f10fce8ba91710bb61c4c20883f305a20a7421b869925724e143a6817887e712846cc847507e6343225ec87324b912864a780fb0e921c9c39187630095124e081901285031014939410981be390a04cc3a91992320c5e18c9104fa4ad41fd8e59193901065888d790082042425e82810836026424983091786117e2f7890481330d7404c942d111e0a0e41195b085031c4458884a12aee20241f183e71876117c431872b0e9243ac18482f90e7630a414082830db512f608480410e2235e458884bd0836130c2498309185215241ff85ef0d2a59fc46b88e10e3a246444b89a3088e1dac1cd8171193a0e7449f8c9089271c442fb87170f6a1d74039870500961b6439c853d0bde124a261c35d0bde152424944bd8212010458884a11012253c07d87490e4e1c8c38b804a8213115c02040efa4560b4434c84110e2248b4028829d03ee03bc21b944f257229443a680730e12012a020cd791622010420d84bd0bde116426181090235130e7f48cba89271efc07a8492897b35e425e80419af22c4402084ba894356ac664412180f25ad2020cb110a9217bc3898411253e49a48ba83ff0eba05e4020807d08ea0482020c4a10a9e303467f83ff00811286250830719fe2f5406e865c897b17bc58885492cfe1c7438989a7223912ee07b84591f5d117e22f8b108947040c201901289430ea44cf92791819000e9a58002892733241ff85ef2d05026604c8bc289231064939448b87625122240c3bb0eca37b223fc8e107f6260a23dc72d0e5610e43738e330f9a1dc403a447998520c2462b43618dce0f449d387ad06c21eaa239c6c50f190d761ae84728143098c05095c688ef1b9c1e8953e88eb35fc1838d0c88e7320c1838ca888e31824410446f8806080a231c54f130d026604c865c88c30e6c3d643ab875633fa1b9c41706e5117e08f845b2039117698d87aa88b704040818bd488b3037406d8cba88a703f480c43f3a4ba037443943818a8604041c043ef81ee3e621eec6e70f490ece20d84151acd004620d84191835000e0018010875749cc5ea43a98832105c5ea43a78b824fe21d2d3cb17a90e3e0b68d3887131e64062436fa56a33c2077c43703ee1c54206829d1c3a511473580ef06dd0e1e04695dc87033b04a3a437d85121d0a1bdc4eb0d861f72042c31f010904864d28d0d082e04821b9c41519c90dbe0398eb721bd0db618384170536388c56942f39d6e0bcc0dc43659a1a26cc664436187be1b14130878c86bf1524098435d86122aba1adcbd513662f0a1a7c71525650d2e61c830518510d261f28690868b170caab43178bea034216dc71f0a8254b216bc6f900850b1e3bb8a44851b20bc41887e110ee0dca030c0610e850a2e37388fb04c20eec14783df0016575c8a240218606008212fc1071ffd092e2ff8541048f13d495a81070e3e4832110d5db256d058e0b182208483106c1fe9255060647d2110c0810371082e03982fc83cf15040f2c71f22b506ae6ed839b1042208c48c88d92ace1f1c31486270ed61c7429e85a7051506a614e84390e56218c91c94910ea21b1403a922c82ef106418196712569056e08f901c829b1d94229412f8bda460a095d2010177246412340918be2109c4b28abd238d01763618344801f03f490e40038006097a004c24b1d85000e00188ef0012253a001c003135500260f3845f03c9000e0d481e70bde000c727828c8007079c22f911303ce117488381a90c02079c2f7824102ee2364314853d08c2118c2e9883700ba02ec264800307aa0ffc10780fd1e4a04bc0a981aa800702ec26481a90c02079c2f7824102ee2364314853d08c2118c2e9882b112e20dc101820101aa000c20c812b02b5000e0d485ef0c02118423182410ba620ac10180d5040202ec264849903ce05dc46c86290a7a20dc02e8573000606a430081e70bde09040bb88d90c52017472281aa800704940a681a90c02079c0078009000603f4107820b1e4a107c0e2881b012106ae0d58a231295056e0b485a7035218040f38419088e18b4107839b03a2060c07e81f1029e24b205dc1a90bde180423084630482174c4158897106e220402e857303ce1944004826b13e210146ed820101765a9c20c84470c5a0b1c0e882ad07c20cac0ad40bb8ae6088405d8a76858f079cb2c426b8822115c23e964f0d2e1eda0d5c2210356258202ec1e71c9e0b6c135805d03520b5c2d3860103ce17bc23184610ba605dc41b889711b218a416384190c5a111c09581830736256c0f880b501663d32163c1a900ba097c16382d685b701740d4825f05b60b5a135c05d0352097c16b826b05b70ffc163c997149109ae0b481a90c02079c2f7846308c208044108e4f1105097e1108a768483079c727405d835217bc0f3828d0c02189c1ee82c30306235c45f846308be29b428582410b021dac4c08a37077a09ac75d8ecf00ba0e520d5c1a90bde15240d5422183ce118c23081a92b9224742ff8221105617bc16d81690402) (ReplayFast.packedGroup 6 0x1d0401b872e8927395c27944638d320c32098c46315fa04c4231926922ea1d742c784918faa2c52231c45708c6124494f80990bfe35c46778d210e3e128a238c47111a5124693491750eba163c2318d7c865f0c540b6832e88c704c43ea929f08ae49a48ba80990eba163c249811f08c60fec51d8d0309222f62231cd3717d2118c66d4493826249a48ba875d0b1e45c42ec85d7253e026438984570faa14547e1830d05421bdc38e859307f617f46cb84931a11164e69b8cdb0bfa040c1ff90128a2b17bcade96a91a7a2e6428a8d088b1f0a1c172804a8b171b9409e45898b5e387a2c2c4f5020e2012231c30708c5160e08384ee8ae31d942b84581809a13c22bbc73b0db2012a00dc3190f0210c41d8801b28de15c61aa94952579158651493ea8ab71d9c36f87ac8aa70a84025453ba7e2268a295c6c30d6e13c228cc47d0d2e298a1b4c41b082a2fda0f7c369238d04c694f813115fa14640f781310b7a14ac46c88e11046225c8f5838102d2140c29d8af28a5704c42fe85ef2306115c58545198262146454c85ef0aa62bb4011852a8aa7115c17f8ae7087215045678537820e58c228cc1310bde26e4576809908ae2b3c0f38ae6826304c429b85ef0d2a236441184570a3114de0988d208a530c1c7d941318a9207bc2de81310a5217bc482869511b22384411889723d606bc1c08169164e14ec5f84529826217bc34a88d911c2208c44b95bd24ba0e0422b8d568a37105409d4131826217bc482869511b2208c92e845717c104c62f7869511b2208c92e89b908ae34dc09880990a3507be29481ef15f914be2a28a9e83df14a40f785451609138e2a28ae483df14a427185ef0c0218a446b92010c5a060c470889711b2208c20c852f07f628ccaf1839b23d605a429b81ef151d14be0c183ff23d6578c0b485370736070c0f78a8689c714a42f7852f0bfa18a446c88e11046225c8f583810a6e138c551453b877a59f229bc5bf0a05138e2818af30342138c9d1452f8bde2a642fe862911ae24644dc8aed24aa14ae04c8ace8a53152430e845709d106962cf859b034a231a293c5ff1845147645886e7148508ae0d08617045500fe14e803e8a374974669451991a635c228bc17b0a064172057c54f015d145618382228a272e4c4698b6e8a231444289849f1e39144e88684b91e2d144687e9103095a3c52281ca8f02da2ba227bc29d141d13be300962c88b713bc22d9356819747748ed908923561a0c3a380ca89df198c334935689d3159c88e4293852652a427744e79e56138e930855289c3106c46b88e128ee225c12e44df87ee198c19244dd8a822c2a26dc541151913662eb944689ab1bdc025424984923a5475244cf88363f5a02dc0c300b513367a984af12ce4672265c41b084a5aaa264c47916f60e745b744c78aa2153c6c244c38b5e362a0cac437032911e61d083a31a35116e1928ed2831f063c7a444538aa259521d3c56b0ea5006e0d3801a825b0fec096438187f625d21bdc71324590dde18f92b886cb17b4605435d8bda365a1adc541161d0b6e211810705b508d621282da835b55240084163a2ea0044389840b253e11540a0c3ed0c761d5a068c40324e502be30087ed0f1d01063b587c305f500b61bb929100e60be2008c041046a0104aa98b110986034401680af0612004465d81ad178502be5fe8101099900b606884c316220104aa9845901ee0d7400884c702c6364caa98459099236a492e8827115e20341cd955308b2170c1ad802d0dca0e9c3d5876306f6121474080af0d865a02016c5f529a21be43da876308fa00b42a181411fb612dc6c3435ba4ba209c45785f12aa611642fa853d00d603c407e845b27261eec1f1925a82c703442618b110082554c22c835d02c60d6c31c435d9ae62ff41c08d7e81a301042fa8b1106ca0344aa9847906ba11642fa8453061232ec5a7925d0be2209c41288af10e223ec1458e3b1922327437c816d0f6a1d543334453aaa611e41ae84590bea35cc6548b83080a17c46ed8827104a22bc4388e3b0df20ad43da87bb0eaa103c691816d067e0e7c1458d4886cb010430984c31622554c2fa845301a22c44aa985f502c618cc1adc5c11b26116447d925d0be2209c40683650836132c1c38b9482c72c44aa9845900d6157c29e88fb1b2611640b1925d0be203c441380fd101a05041b2841b099602341ad8b3f1cf256945af44cb9716088c696436586ca2e720b1ccc9169e324420d816288a735cc65484cb0be2150c22991ee899b35cc6548bfd0cd635fa261cb110082554c22c80f71192130c02095530bea03ec03588fe89970d746b98ca919e217c49f944c999760e045e144c79b32306c66480df0a864a221b2cd99070e363a1adcb6d16ee19b45a7417987420e8c68b41638be2088a09fc16305ed01060208d9c81331044389917524d21d740bc40419622010409f84572aee0f8c1f3840f06ca02641ad87d5024233240088c1b01b60e961848e4286b732a45fe95b110424804a56945518ae35fc6a4872b2af102661ad835d08b60e9420c8601041e1f54417828301310d961b28a0b1af20eae3ea8d9e86cb115c1d287d50e2e01f41b243a5995226cc678413f80822c446bc87d5074a03dc22c813f09860eac090c72b0fa256542ea88630eee1dc409084c580ca5332261cb110943)))) (q (q (ReplayFast.packedGroup 6 0xcbe201832e86870d341a143f587a2493a0a6c3c30299038e1e780e2837b10840de423d8faa08f21b4c41906d10dee208837a81334a7c04c41638b3e058a116c77504590eb621883ac812f10c404b40ab824a02aa164d237053a10ac1fa840905910b9e1fe82e68bcf10ec56a45cd880a247a051c6ef0145168620c90d0837b062c0de44eb886e437a25fc4051fd912362f78624826312fc6ec40d9882e106c20c8bd88077036401d81310a8a360a098c13109d61f5401d861f01b215242de86e500d216842468b931a064ad4328882e891b00ec2a4853d1396123438e859f21a62b5c42e8ac68b430364336803b0a7a43fc2468c1089d703643368131007614f42a485bd0dca01a4275864f181619a42e68b5a89d716f437280690a2e123637285bd0c2a1de43e587a30f561e2c14387230bce0f4c27580b7091a490ca5485a08d031f541adc54906b519b606c8131137219b4338c7d51b2d19b63368b8e8cdf1b94034466d9372193c2de86e500d219a62f7813b1a61193e20b841b1a0516162f784d387fe287a240c3a10c9d0dae2a085451ad504c66b880d98a8200ea034c765264624fc3d1877d00c9019e2a08b7e807700ec06c87d500ce342403380690f1658d45ae8bd30c020cb4671848119a903666778067807601a406c87d500ce305c3ea836b1b2e1f54098866886d71f545c992b5105e208c3ea8131041b376c5a940678c2a019c3bc820d065a17bc1b54481ab264ada1b5d2b50b0a0d96417958b1a610d763008f68841b1de430a8585171d019e5938779041a169c2d78c050dca019c3d1420d865a17f41b2918917c505662fe862481b335c406c8159049635f20f2cddb1959056606c8d710ef218542c240d980d22fea033c7630ce100ee1ae8481083218040f284d30ae617bc31488d711b223849008823112e083403385370075019e29b8b60807710643008b5b12de17b429386292c62235c46c88e12402208c44b820d23d6471c49e815900ce0dac01d80d9000512061ae81e509a601a45e88b1d17b217b42ff862911b22384411889717b2106c5198bc9127a19541d08bcb09022e8a1aeccef03cb134c03481e506ba008c1b2453787fe47ac0e195e283cb19b426980690a6e079460b466d89a601a4337866c8cef19f494f831a8cdf17b45fc80231aed19b6269866d00d246fc50d86288cdb01a426991bf0c52235c48c9255180117360118b9283cf17b40f344d38cde134c2e68b5b0f1633840c396351f811736269866f0cda19dc3c589cb0e3a1a042e681771931173630092b7030e20cc7e087e90b9a548a340d1571695134e336866f0c0217b431488d72402134c50a86810f16338a269c6810cda19bc20c86010bda18a446b9201041a060c4708897249618543bc878b13962d5c38e838109ea2d542999435090e134a340c66f0bda14dc336466f80d219bc5e9467f912e08fa337c66d00d219dc8758303178119b6034866d19da2f343008b590bda18a446b9201256e1e2c66e466d8cee1e2c034866d0cde2fe46a281870bde3f02337c0690cda17f42f6862911ae236490088230cde4adc18d467d9be62f7233bd17524d219c63ae858e8cdf4ad45f5466d96fe2c8c2f685838846160a335c5ed171d198e0b68d208c7f376c6f98c8a80d318fc4dc80690faa342431f80690faa26e46cb863f00d226e43ea81310cc619a62f68417198a383418186f9044624fc69e4663882e2d4c70683030df236a449f95bd099104c63ea81310bfa197e2f68b990e264a7c31884c30c4a197646c8651904637cc69e423f882e1942034c9b900d233f42f785fd0c52235c48c92551b2d01a64dc863f047e01a4098423f8bda08fc2fe918311b2208c32acddb1901194e6ed8b42847f17b40f3823e8ca30c0ca16423fa1223312034c4110bda26e431f85fd2306235c46c88e11046225c3898069047e4a7c171cdf319a908fe5b083ff23d6471c3d7841b0a4e097406a876b07360b3c14c887f06560d8c5aa92f316ad01a638985ed0bfa460c470889711b2208c208841703ce01a4519929f1a7901a68f591c702d2035416682cf168208fc1f883ed053e0b8c034816704e5193e1ff94248c9b037c18293ca8c93109438f87c90a661dacab2463f9ae233bc5c0863f0b3e191e57e89b3194d18fe31f89b91afa1ebc21295bd194e351c2028e0d0536376c37c8821127e21fc18a8d208c8b208c321cddb194d18fe94f87130c625ab42fe85ed0c7b462469046318ac642ba308c057059d182648192548c0b5a2c67a45f38a822bea2f3d3230ece012a2ecd6092881169604d85a507e90f2e05c86e9079516c63a1873f0db252742d8872e8b732a4455396bd15ed16dea8283ed081218ecabd45b582f64172026c04d090916ce2fe95408b630a8474d43cb87960a52055c09b0156169637c964c8683365c4698d3c85930d0416445a38baa4dda269c5d70b49134626884d32ced16861488e5f24bd167e09880c50b3e1e7c8ba459f82620314934813108120f0c1e684f122a21c4c8ba85d70baa1d5c3ae879d0b360a8402586bf0e7513c63b9877d0f26167a275c4eb0b4213c2231c7ab08c61eb22d0c04d2d2d167e03a87b68b3b040c5304597a8f2166a2cac1c71dd906ee0dd8eed1e26074478d41d39e6641840e981d11de1164e7f5910a8a2b494c98e85a08947) (q (ReplayFast.packedGroup 6 0x38347bc82b51ee91dd629b859f003600ec21b8947184d1ae62fe856b8ad604ba34cc11b0d2f2364411925c8d2717f434c812e8c87150429b859f01ee1abc29b861d223a145c2b386e50b7a01a20d8c1b1118915aeb2888d88a6f006c30b883b007513661d08da4841b015c1bd401b8076006c10686fd164613643ea959f16590f6e1fe962707b61b2a23fc47f025d136601d959f0036083401d8541165a17fc2f6862911b2208c04c83a59bb62c6a140c6930d2e1c82106c03b2b3e006c26c820d1522167c5a980df05020e945c342818036083431d8b40841b109c10687d509b2167c00d86fd16920a0454444d980361364300803b01322d4c2a085ed1bb6208c46c86250a6e130a26cc20d0faa180400d803b013213645a480670bda376c41188d90c4a5ab429bc6b90c6113662a0803b0bda180429b86250b4e2d342e5840b261251ec0c186b92b121c843c984d88a6f23644118ddb1699136e2b59660841b006c37e820d0b3e136c30085ed0c5223644118ddb1506117c5a4420d8c02006c2f6803b0a6e150431488d91046026410645378a8200ec21385ed1c2213bc38e89db01fa0bec93085312225006e01d959f00361bf460b85370faa2fea00dc03b2b3e190c37e801b0a6e167c3ba80df01ee3e641848281084e35f21d2c41907491dd62cf8cc50ea3167c3ea8ca686b71ca4a30401b8a6e190c37e859f007603dc3a8877526461d94207893f00ca006c3be80010eee1ca47d487c106b51dde49f932300ca1df4000840f0eca18042f68fa1072e1ccc0348fa90b4e1f0436386248eeb140c3acc17b1ee51d46070874d95861f54566474988624c023a3c6af1f5e038454a472d821a044401747258776098405b94c68c8700ec29b959f0dfa190c5fd87098faa305a321c03b0e5a190c3ea86012b3e1c1c4109201256e18b46b181830f02293463746438076567c6be803b0e5a1c2430086431042480495b947b0306351c3c0848b02f6198c2f685410c4a414c2b196ac8e131804acf85ed11ae23649008823256e5a6c0f2878128f6060c245863e8a6f00ec37e872d0a6e1a0c2d9c8d91046376c5e045378c0204bc46b88d911c2480441188970a6e180446b9201256e2364411959f03ca5a6c76b83b10e11072e1ff87250b66578c41081cb1f611cfe2ff812e8e5b026401d4725a3d60ffc2d981d12bc51c26470889711b2208c46b92010bda18fc29bc5370c591c1e6ed8cc48dfb54cc01d46ef8a82387a36ac8d711b2480441192b71be6376c64446d390461a9a164c8d92ca20b22368c541114d1b1e46b88d92402208c95b868e8d4f37cc6ed8bb88cd337cc6ed8c948c23235c46c920110464adc2c0cdf31a350bbe80689da8593235c46c920110464adc6f98c950c22322207cc0d50591011e0a88153008e03e2051c53d0e8500ee01d8a2305de33f41778d0905de028c5ae82ef0b3e00eca8f80f702f618ec34385071ee5028e01d951f05de028c0a08fe329fa2d7434d85ff0bda1604312854b179e337c067887b19a1160646b88d92402208c35392e90b010d766ed854b2d7d0bbe2f7803b14460d7417786c7136619a2363c03b05de0d7431d8aba8cd3167c662435d8cd20bbc6cb803b2aea00ec7f182ef0146305c26186c706ba152c5c646c788461b1c0c383871b151b1ea7e86c68d9f4e2c95b46cb9bb6038464246c78c02150495a84f124021c7446b89db0c4a16bc6aa46a9a02237ca2e9c5412d7d16262a08aa889e3180488042ef807613c42c4951f0ba61aa421287af0c762acc698829b0802355c18a82ee8d53167c65c45d3a9fa00ea177c2ef2b4d1626278803b1fc653f4a8f81410b122d2c5928b7316d2192441792b48b133f8c60581412a3e53f465c8d571a624ba4324882e870f152c2c442758b5e09d41c3459b8a96153c56244f18b3613c430b85d30076102c21693150b3e309a2e9cddb1042208c4158919249623642e944db8a9e136a2cdc03b09e2167c06283cd156a2ebc6e68c2689e300ec2ff87bf1fc653f40a0859b014613c42a084250f5e1b1c14d8ddb080a2084900887f0d520c541238b208d8f091c58d40a38b7a028a2cdc765264624fc1e186a500ca1b9c3be87a489e3165c2a084f08b2f16bc1258c0489e317fc3128aa911b2208c6ed84f50e3e3d8c5dc4141881645d4389929f0c6205048ba875d22a217542eb9269253e102c98a84512af613c43cf82a10b36165c35f804a8d874e2c9744649884a1ebcb0f45d38bfe1ebc27a85410ba618942b485a70c911ae637c8e0c8d671c7c2a28e108d5f03747d746ad8bfa2304097469991ae492c1a6461188520edca9a83e5243d099e34c8b2c80eb0e4c1ca83f1063e0c84134826700ea1842354d2b5163d1a9e6ed8c788d4b102c3b2893f253e4afc1e186a187d61c022cbd15126a6175c2ea859709b10b7e16f929f17d11a6e5ae85af19f1130e2618b988d3326245f4468f9bb632822c0cddb176d0b7e6ed8bc685bb462c16f82dd20665abc8b540a38dca158c31889db0e16164405180b10b021212346c6851f5d1a1e06e8a188d0b03740708acc8d0717f4097466d99d25af45ec4669944600ea328c5af1b05187e10081c30586302a30ac1c314cd17ce2a485f289e3104427844c7898e2c22293c7d50a4d097620d825c81e30c2407845b38bde38521a6c5410b65) (ReplayFast.packedGroup 6 0xb8e95a82ee80f70b8c00c82e526ca01ec8b842e385c600642f6801b2be211e42fd85ab0c4e2364411830b0bda16ac2fd862711b2208c46b92011c7203f40898df70cf911e62f686ad05b90b8e00c85ed05c657c497d83b38bf616ac31388d9104606bc1d942e380360b8a1d9cbdd0076333a097c601143604ba1a9c10722dd0c2e6f98ae285c71a0c2f688d9104657c416ecdf31a4506ae151874881f3002c6234097978e08fc5ec4019803210fc00d8097024a153c00886971405025e04b8019003603e40d583ff05ba3fdc46c88e11046225c973868e85bb0ecc6b384d9199106ae04b8019003603e46cf85ed0bf616ac31388d910460b8c33440f98bda03e494f8479035617ec2d5862711b2208c26984150b0106ae1d981aa81f317b416e830b0bf616ac07c86268617072c60d8319086607dc95c829f081a3b4c28542dd8bda0b7418585fb0b56189c46b88d92402208cb4a8353081214ec089826c8a7737cc5f44409835e2bb21a9c1af19b50c2e2f68d410d5a37ca16ec5ed082e06ac2fd85ab0cba189a0d5c13b1a8103e618588d8812f025c00d801901f206ac2f685ab156e236441189e30eda0b746ed8c9a85bb0c642f685ab13c61dac30e840f07621d94a4a83530f4e1e9474c85c6835703e400c801b05ba06ac44a888b0e7d06ae20d85ff0bda0eb41fe81ab04b90eb62408c9c85bb025c00c801b03ce10241d68d050c3a24f40e882dd12fe1dac29d43ad8bda278c55b876b11b2208c30f83ad1bb630a2204c88f0617208c171d1eb02d2061216ec3ad0a0903e694f809780321a6400c801b012e03e428b85ed0b562adc46c88230836553430e82dd0bda16ac55b88d91046376c64742dd8e3a1c4c04c86310e76171c37382dd05c503e669c80978bfe133c013c895111604ba00cc5ed0036025c07c80110b5656ec0138b010a9e189446c882308120792005c3bb04c2002c00c89550616530a013c4090bda006c04b80f90022152c2d595bb0c4e235c46c891910462c1cb4d831b0866190c18c83b10eca06142079435292a4af401346519bb62b0a321c5ed00360044308c5ab0c4e23642dcc8230c7d06163b281848813006c04b80f9002216ac30e8afd0a9e104494f871302f6448c88e87b720ba171c272879f1e4a073487d40f9812e184407c4267831606245fb40f981f203dc34640f98812006c30e80f9085a4afc98a8e6281f316e40b185ab0bf6153caf8951f01f2099a2dcc5ed00362c447fb88d9104637cc57685ab216e47dc2dc4611812e3f8c308461f9bb6320a308c5ed003612ec2a5861101ee1d1a308c01b097610242f685ff0b56189c46b8919160e152ca9a8bf089772c440b184ba8b7b2ff44e68d488083098402096168a170ec43b28ed1292a01b4047946e87ab23644118df30c222fa207cc5ed0b56189c46c88230a1600ec363861107aa19b407c820288572aa466b42ef9be62f9216fc5410c110b26089945d042d025e00d82df0bda0b24add809905de3fdc46b88d91232208c31f81e5160e5a6c04b9435127e175c116806485df15ac65442c988560b2408994fd042e18eca8c83e728b90b26a4c85ed2d3202641778ff711b20b2430a88230b790bbe6cf969929fa0bba30ac8d90daa1b4a2a5c4270a150b7e2f6801b05be3f8c2a58d7f1fee23644118df30c2a07922a5c2df1fc617b42a58ff70b56235c46c891910462c1c6f98ddb0c2a325c63d863f2c060ec420783190ed615c47104615a53e34822a5c2df1fc635e216fc5ed2d32152c30a94fd1b3e3fdc2d588d90cda208c01d8df305bd18566008cf5007635fa2a5c5ed0c2a152c7fb88d711b2480448c882312fa2c1c6f98ddb17b64a7c5dd454b8c2a0bbe60985ed0c3e18a46af854b030e0bbc6c3461f91ae2364900882325d237cc6ed8d17253e327230ac5ed29fa18547fb88d711b24804411897d0ced1856a7e8d788b7b57c48fb86a68b171eac1c983910dce1b64751403b8846142a00dc03b00362e3a29bc3a30b1503c64469201245100ee00d85370b3e185407b803b01e21f54acf8b0f06a232fa078c01b0a6e167c30a81cb0c3e16f44dc80f1161d16f629b801b0c2a072c30f95bd0bde16f230fc59f154256ac5df4537803600ec29b959f0ce2185600d86fd1ae1072e1ff85ef0c0210640e58627143e185416145378076006c37e85ef2b3e14dc089905f1ae2365c2dec41b0276166455b85a70ca219bc698459991c2225c49e83a11aad14de2f7801b0dfa35c41ff803b2b3e006c29b8d968b170e8468945378b1614dc55b458b883623644708823112e47ac49e81d10c3d14de0e58c0a81e356ac65f40e39be62f8200dc6fd0036190c01d959f0a6e01a634085f2803714dc2cf803b2b3e006c30b843700d21bf40718b53170e03c454840e380d21bf432187d5003600ec29b859f0bfe10dc2f6861d15122d2406f861701ee48147d08ddb01fa159c41385bd0b1501a601d853701c61d4403487750b3e567c2cc40f1a40a03f40784775ab3e2c52034c7510076006c321853701c61dd406f85ff0faa167c30b84370bda187407b92051f4203f42b385bd0dca01a409e8d21104e06ba3bac7d515f91d4607185370b3e00ecacf8cc50a6e1d44321459981be03dc2cc8d7c81c714dc2cf801b007603dc21b877508161144a4c894701c654040708c4302da))) (q (ReplayFast.packedGroup 6 0x146c6b943798682006c0db80191b2642941b2c18b03122fba1a0c27d01c50b8e0b68d3084f317bc2a540e38bde038c00c867104f10b7694f83dc84f3006c00c80e31b26009c6cb88d9104647ac0b48df31a6206142cc40e381c600647f18d7084eb2bc406d8c98837b0a8c01740e38bde038c00c951f1ae1038e0bc801904ea2fe460880e317c2208443a94fd037a2fba13ac01902f216ac00d969904ea35dc69b94fd02da21ec6ae427586ca25f20bcc01b0032364a03dc3a307f6110a00cc0190076006c196807b0bf616ac1d985ed0a82189455488d9104602de4b691c680f70cb40bd812104fa0b9421f85ed06e60e3c0bc807b129e11d469c8d0519820c0c111407b802206dc03d904d206a16bc1e981c917da02dc77640198a8200ec00c87d500360eac2d585ed0bf6189446c88230e0e006c00c803b075616ac2fd87d50cbe4a7c1a0425f87fa105c49841d78746075a0d6c5d111ad0536a8b8378821b05b4a5f403b821a00ec7f1894f01f61c8c2f6801b065a11d4b36814d0bf609d20a6c5fd0759043601d8121003604340a680110b5617ec01d85ed0be6189419682e2829b00ec08684072a9203dc00d81ad0b5609e4a7e81b721363e3416e825f01ba43fc0a642dd8712218a12fc11f04be1a1a13cc5ab0bf6060c0c58189230216245ed41ad835a2c4407b84592a661282086c03b065a006c086803b0bda55d416e85fb0b56048413c4387831606245f542dd97fa352416e86010d9d01ee2f6854100f505362d585fb15522f8a086c03b003618740868319086a1dec3ef83b110c6171c2c5410d8bda04342fe877b252e218c38e814d0b5609e613c82e391ae236490088230cfa28142118df3199d05365fe84f119e1043621a861d2be20b8a03dc5fd085601ec312403b8076006c0868fe32b7605342d585ed0c8a1b4213ac5d30c7d099e37383bb0e821d0c01b870b00da1e943ae86d707bd053600d803b021a3f8c6548ddb10462364add8266821b00ec2f6801b2d32043413a8d7f029a079213ac27507e606dc5fd85ab0bda0624213897d070e426c4178831106a208c43b87e712465a6c0de92190eda161c00086ab0f221e54850909d0c821b321f9cbfb07ba17b44be85b9105d0f762078765127e0ec418c870b0e061c0403683dc85e701b43d242759952376c41188d904cf17b4b368278829b16ac2e9410d8816006cb4c810d029a1a1407b863b2a6654d40db8f8d04ce09d20a6c01b2d32043430e94fd029a0bcc6cf410d8816006c086863b2a6654d40db827508124afc3b283c306971a8449f427581ee17b4588854f08b20d2c7c68fa104ea2fb4aef83f2821b006400d861d29fa05340868409881217b4353882110ea2f8c0de8bf0881325f441788231bb6109c2f696b9191d0536a7e94990eca0f0c0a686a529521b9c3d685c709a213b2086d4fd036e05ec609838f29fa043420486210b5e361c6af8563030e4102204c5ed04f100ee01d85ed00364a7ca8b95bb2cda150431e43d5904606ba1d6c5891a450d062f683410a9e2c521a0c5fb0c4a23644118341081100ee00d803b07a90c2e1f6957a8077026494f85ed00762fec1858d2722f233d2185c5ab0bda0eb201dc5ab01324a7cb4c95f1081a14f431288d711b2480443a8823061600ec29d430b92fa0c2c0de8be2881b57c48ba875d01324a7c8b885db0baa104438980e727d21d0c95d957b0b621ad41f6801708b50f56389929f02f60264b4c85ed0c3a058c1c7863104d6171c206908d20f20f54280807b0855103634d859709850f562f6908d20f2140431243ad8312109c37742f38b5617b42a083d50c4900ee95b96671409009e2fd8e868033103401d801900360ffc17992fb004e3fdc46c88e11046225c6ed92e71935009e35c83ad0bfa009a179c1cb05e616cc7fb42f38d5a0bca206c01907670b948b891750baa49a423a875d0f961c9c02541a98e5611ec94b8fb68077006401d81a9024a0bbe5058e54835300ec2a781250bda11e42fd85ab0c4a236441182ef03520c6c01d81250bda10e423c41a98076049417785ed08f2006420881251c9a06a494f83b285df0bbc2064479803612ea21cc5ab0a9e17ec5158624881b049407b86ae835306a427b403b80760cb400c43339bb62b22179cddb178500ee01d85ed00360bcc19984790bf61842199c33300310de630c843b219623bca0b81f7081628746e882f106f10ccea0b80fd0c324aa438e869285e7006400d82f30bda0ccc09083b28667348c0b685b485e755d400c42e3a81e0edca9a8a350ef64a5c8c085dd07ca1b04431872308ca3a8c2c583330b8e568405b8978821b17b430a407b91ae2364900882305c500ee03d84d30b0200642f6801b0076004457785ab2d7a2a740fb843b0c3223bc8658e5305e6396a01dc019007601f436f870f0d3a18c428c403b8032006c01d84391d6e0a74206914f2aa2043405f80572c7a30c201dc1b70bda136401d818b2149160620380188a1715042c144d380f6006400d82ef09a500ee66e803b17d513662f685410b79134e2f6850b08f213642fd85ab0c4e236441184d32d7a19f43958a5c8a1700444b88ae289b311e42f685fb0b56189c46c882309a6235c45f83b3031616ac2fd807d129e1c3c3b586310b0e06bc2448d1c89a706bc688430b9be62f6a177d5490031) (q (ReplayFast.packedGroup 6 0x2f9c089883b06da1754028876f2b421ed2027cd3b07921d9449f804f0e160fac1f8831d00ca01cc9da82f8848704841038ddb10424804194947501fa090c15f8c59127e013c38583eb07e20c7488442bf84860e6c6ed882124020484103832928f6060cab886e704620afc1878466857f376c4138853104248040708d611c56024469f8441057e24fa121cddb104248040908207065251d407e947b04863114627830f18e1090e09080b32ae20f4422d82430eca24fc187965f1c6a0b041f743299a860ca41878da28593330c01783b10042116423c812129f20d8463a87af1ac20c541fd8ddb10422ecc43f843705320b221b0c1212ae21b9c1e883610b7e118c9d386590e0601ba1b0c0b32b8e099419395711b620f4437380a106c21714b4f8f3b1b111166010802f076211642f880e12d4e2084900947b28ea03f423a8479873a358223ac121064e31b422dc183016655c437383d106b636c422d84678b7e118cae6865904a9116e1e886e701420d842e2969f1e760fba22cc1211b410fbe6a981931b19015617288632b2a175402a43b1805e0084636831381661b9cae8402f805e341a160c6e72b8e4f4479d402f998600841f783ff0be200bc6d087af082e0c0c14d80e107620f2449f86f90582213c42a83130fd6119c88f43b185360c0c20b83b0888b1c7c53a43ef804200bc1f783dd1a7510ae08580b302e607aa1f7ccc3082e0c0c14d83ff086a10ac11887af2ae231d2017cd07198609f4737830305360fbc1f9832d17ce18648a0941711de10ec4a780fb219601f427a8d3f01fa042c0cb84970e3a00bc36f8603014e542429e853f2d0234ba1f7c29b06060c9c1d8c3fd1b5210d4118957118b10eb614e8217024e10dc0898197033a0b2402b836d8166052a0b9c17302ea00ba194cc1d1ad2332c113d62b1bb50896112822710fd0c16081810116390b1e222888d10ae21d42f3428b8c0613d429f91ae82e30eec0b8421585ca11d44a74021972e554c0108b972a660ca410a8b4b16b60c145464215865208541458fe316360b1c58e428b8c762cc4306828b16990ca6aa280c50f3e3cda182c0f7060a49aa163cdbb0df20a6c20286cb060a3f8c53f428b9502172c75c4215aa9636ec5a98b6115221be4202829b060a1b2a010cb972aa600820c6d27b166905e629f8f6281bf106c4108823031a44ea010cb970042037c5bf8b4b05162a3418483ee81bf05e45a4828b1512037c59b84f50a860b1c2f88ddb0df2541a0bcc28b042a2a0c0bc85f124ba209c4578b2f27260b1a10ac28b02f24cdc10a830915162a042f88ddb058e209c37c88af09ea14fc286421585160852163d3e900d6454a15dd60f2d990a2e5c7828b1701075e0eb848e85172d3415d95110aca17d4a8d82c71652376c4108b1912320a2c91e95f316410b1e20d8ddb104220ac9008919058e2cf2006cddb1042106c0068da4858f17d4a3a80fd0be218343d78565247a4fa41ad871d00ca1f243ae876b0f7201142b48eae857723246ed88212402544459685f52a362e747158b7b05162d02010cb9700420aec5a58a8d16fe2d6c1638b930c9e036c3d7830307fa0a6c081871f27ee0db4a6f885910a223ec1948b6885772d7416382bb16922e1c73c8a8885770ec40bc82c705760b1c47d8e79075a144a15dc3030536105c54885f50be2010c6d487af0df20aec3dd840f150d0b1e1638b5b16fe2d2c1818a8d07df03dc93542c7858e2d245ac8a8901be0c141f742c7858e2d0c542962f01be0fba163c2ef058d0ec60bc8a83060e12f21d6c80b0c990b1e1638b1b150603fc08f80f702f23d92163c303042b03dc0bc8f9880571c9c1634021972e018c5cb821500562dfc5a58b5b164a00845c9402b91f600ac5918b1b165a2c7458f80d905360c0c22d402b8bea546c47d85650056194c5af8821240238ac5ab8267166100ae47d802b16de2d940108b44805711642fa951b11f615941d686e704ce1d0c37c83b1060600ac5a98b4f08731db45a843b1808610e40248b46875b0eb41818b2e875b2cbc211829b08561ebc5a0421591f617d456d82152a360eb45bf8b4b16b62c945b48b7307622e421d6c3ad16462c6c58e8b21163e10541818478875b2d7425083ad170112865b18b6716da13d4083853f1c2d0eb61d6847b86062d321d6c423075a11e66d4839d16e9116e3d7842a88b30fcc5a4443997062d3c0218b5e886b03849f18dda84bf105c1ce831512a6097a215c5f101c20aec6d4419186060e7418a8190881320bc41188d287e740446ed413f827e4ae21d8c30300910eb65a38049169d0e262f891c6807b104438c803c83af391c0eb4377853a10c41bb434189fa0592158cf311fc23d020ebc6bf24c20bea0bcc0dd01c22a0a086c1ad01c6006400d817906820cb44a7876b141617bc1d988ef0306075c2d5810d1a61075e6b98d5919fe34cc65d83030d1104366f98825103e04340eb8d4482f317bc071801900360d040db817906ca0cb40bd82e3206905e6196812102f106b6aba80e282f3303467f86a91a6505360d68624821b0e7c0868df2804f0ac40a6801902f20e24a1a85eb004e238444b84811ae10e261a080191aad0de600d8d928563053420380e2829b0d04071801900360de40a683890b5617ec4b88d131a3e17bc1ff853705610e266ac85ef1a66) (ReplayFast.packedGroup 6 0x11e4004843f09421f5449f8d03253e1be47068156894310ac94f8d050942208c2478d088943195467e448f923a2c1c671447988ea04345ad8479065a2d8223cc7d516be119c50688d910464a7c3294475828e006a004c43b0c320022233cb5d0b563412230cddb169d10ae21983192b720ebc0cf869104e210aa221c32d08850026a0b88ef2196042c0b9808b00fa0f24004445b8aba01f436f870d0e85110e94f8443081e55dc3ea893f0df233140218d968887110c37f8cc52122365a221c4170eca24fc4fa83ff0bde17fc38e87312a9a24942d38460828f16fc0a38175028e068405381ec86cf2d2c0f38b5283a317bc2ff954d124a0d9c0e896a2826f2b241208b14823b047409b8443253e2b3a221c11d026e4a7c22b83b315ce079c5764137823a04dc94f8cd4826f4a7c22b83b3026e06ce3ea8d3c826f076c698411d826e2b6409b811d15d217bc1ff8765079210fc1ee832d0dfe0c3ca01893f00221be40d987d50e9a010c58741b3882e10fc221830315be434c560859b0eda270209bc11d036604dc66a44598bde1f5420d8fe8826f10fc18780110eca0f241ee832d0dfe500c67b813708ab1f546844137ad5217ec1ff85ef1fd24abc662813718f106ce0d989b3191d06ce0d9893f0df21f541838455065a331222ac29b097d11162f59434836717bc1ff81b30a5104de583876d123a149c4118137238d092630c83c900fa1d9ca198248888711244468919162a2c1c57943db82b222d42a343c38a9e365a08ec11d07861f5416b82ef16dd0b5e196929f0dfe24fc5b08b5305ae2e4a1e1c3c3150a2a1c94f86ff127e2a0c1e08a8d0df20f6a1e1c3c316aa0c1c20b844324f22da2221c45708862d121e1d29f2c5e43aa08ec11d07864bec08684450faa1bfc5764445821a1bfc28b43c3878604721f7c5ef1c4d0f0e21f861d25f6043422b87110dfe56f400885ab07861f5466d89b319290f0e89192b30b8d047608e810d0dfe0f0c3ea8516823b0fbc08e810d0762333422b841518ee110e2f78fe8823b04741f7c7d507620f0e08680791a790ec637f810c82b315240ac411d860e043437f811d11c2225c8f4823f08ae322208ec10d0dfe10fc1d8811d0a92280a08ec01102c6185c38885f702f655dc82e83e3019e48148658555023a113c99684fa87830c1ca1043b18b5e14d21bbc55d01da1c5471689fc82a307dc21d80fb129e505c0a888ee86b7158c71443119e2643cc87684b9294d0ade15b882e8617158cb4042f19e7a3cfc2588f3884230f94a02415185e23062091d055206a0724776409f802a5832027c41101da1c6c91689fd2a72157414f944302aa0544a4b809f024500be017929f061654cc02741418be23992027c02f061610fc02781bf29fa05eca8b83b3028206dc595831102da0e3c66c8d1917ce08446a143118552049481d90450fb224ac4348310861734ec185804f005e104438987bb0f6e17ac3aa8df3104a21c41978d60861735ec69d802f009e1c4c318826b037e05ec8ba83a302da0c2c82783bb0f3a1e7c82b9055096a3182185c1bf076234ea027c02f08ae00bc2088021009e0f04a87830b08a9013e6bd802f0132013c6ca40bf84da044410680bf06ed0b0602586db16f1051eadb819b04e500be0a386ff1986051ca8f8d95058200bc0df8147286a175449f86f9081e35ec0218d0718da044c21b83c706b6087c2b8831d00c90b0601783c307de0b04410920125d230521f7c14707ba3582017cd95028e00841e0802f1af50f0e0a3832d1b41015602a86c505f50d86200829b0889051e0a387110aba4fa46364339877a1a4203cc5f70e221ed43ae957707c61c5c172807927aa012a0a3c1472a7a35ec0a3953d037e00bc6ca42ab9b624cfa14bc6e909e636c414b414799860aacb5b80211fc6051caba833917ce350c36182c086974e2ca3d433985563f8c0a395752d6e00842058da106720b04410920125d254645eb4339862a100421087af05360f843f582c0828f0aacb5b81471ab63f8c5fa8ddb104254cc90092b519cd0aae6618d3b1af6051c5cb83a3080205ec0b68d61082a0c5415783031a0e08ec1608821104a21c419c82ab1c1621fa15bc40110de56043f042618e061c2c032830d09b5091e974875b0ccd051ea7e8146847717dc388855d0e2e08ec3da41498bee1c44afb414798da052413083bb0dce1c94133829507be051c3d690db0b8d052612382670aba00842ae86e71af60e6c1d183611926336469a823100860adc0a48296848f0d2c1dd82670aba00842b1853d21b2091c1d88d24848f091c13895bd24de43bc1e183031a150f0e65a8489198d091e1238cd9076305b40bd904c848f0c0c5e28cbd0c1a091a19ec17b06790d861ff83a31926336469a829b060610d21a5c27d1b022e7c6878ccb1a860c0c1d183bb21b10cf60b6904a83b3076410243298786102c95f876506950b2605992168583376c6ca42bd855a21fa157c41507fa110c447816d062a21bc411820103fa0ce419e85cf05720abc15e41798eba4a82027c02f0e26008431883b322e2175c2ea804f02f2368460a8d611a0e362438f82bf0486367215fd21911760a2a121c5bf045708acadb4179a42a3052027c60b1b42341c6c4871f09ea05e2017c021005e0ec41648cc30486013cab882bf286a175441d8c14857f))))) (q (q (q (ReplayFast.packedGroup 6 0xccc25d9257032e044c1b68095024a06fc2e281dd295e1b9c25083111e4a41748899129028a44d20bac09100be0ccc1e48217033a065c0938437022606540fa817503790656048805f06660f2410b8127086e044c0ee945d07ce0652199c217033a065c0938113086e029c05981bc832b5174247814a80bf282c048840f032a0c640cf83af034638bc99482a304de05cc02f4195812218741e48765032a1bfc1ab83c5089e0ccc88e85490a821514581444f9c6a159a1abc76501220f241ab940318b50d5e3b2809107921874a0184e88667171405c86eb24861ea4233848484eb35dc5838d4483370ccc58541958792185c0d085bf033606540ba942f06ad07960f28d76844f194457d409d81ba09d2048d29f064e047409080910dfe043400d809d064e0474a4c83dd089e115422d87d517262d4c1138b7a88ab2e743ea8b82889f2cb43ea8b2281230c9c08e812101210f1e5b98ddb168d024637f810d0cd6006c04e8327023a52640488b2d170e2e741d284190586064c1ee8b7a8123027437f810d003619ac1e38327023a526430e846907ba006c5938359089e2d3c0488b76878f1bfc00d809d2d32189c46c882311ae24640868327023a0ca41288427058631f40c1876b09160d646ed83c6874b055c6cf42f581aa0bd21acc027003611541854329803611841944251874a2c9204ec327023a026404e4245848a123208bc6df0e85027637f801b064e047404e8117022a10dc207876507ba1ee449f85d50e16086c74b92bd1a02447c1288358897b0c9ca4c811c813b0c9c08e8437240a1754a1a4087813a098c04342b19e620ac47f08e011fb112ee13286dd052912863b3875f113e01cc4e842fd8b560bf224bc1c30b290f1e5a38b0716a50bf62d48b8884a30f1c12841bd837a5102152c2a505f9123e1f8940a86ab10142f7820080bf10dc0fb938900be0d5223cc55d081e1c443de87690ec201cc38282fb0e7a1aec02f44678cb6195c3c64305860a4fea227c44f164d0476a8f83b108ce04741d882d708f20cb494f83dd089d11e61d8847580122c9a233c3b105ae002422dc6ff253e0f745bf8b490b962c8c7158b7088ab2dcc9048b92889f2dd49048b98887756b46ed4435a8e2012a16bd51f05ad101e37387ac86932a541af8bc685af04ac16b8d790692103c3b2929f0f6e1be40218cc086931bfc16b8d92865304345c8430b804e2e4216bc6ff061e006a15fc6e50b8a02d4b4087ab092e07c204bd255012d069e0138b8280eb03b42ae837707a21b9c059897711ba45740a794e50f02069c9c783e500e904ae66a803b807654f409542ab8c760ca20d9c41f0326387a095d29f007600240d9812a851f1b9418541b383660cb4124c45519dd06ce3b2840f0f7a0c3c1ee832d2d2606cc6849209091e31e4b288ce0836733fc6868c8319ca0246070809082572f340d987d5025506ce3b2840f176e1ef418783dd065a2f445ea8bd91bb6208c247412b865a2f62030c601025500ee01d96b7036500ee0d9843f00c22d5401d8cd2835b5adc0d641b380c22d5466781b30faa336c03c810c836700240308bc9199e072c5aa4061aa3e01841d88b59023b1f5416b4061801206cc5ac85ef07fe0cb45b080610dfe006c2334061963a180431384e105ba2d5a004c11d00120184124953d199d092685b8cee848b2304ad840618012091430c8249051e3e4c0628b55021a01844a7428f84920914004811d086a2d62124c2ef048b002412290b716aa5adc07142458012047466782ab16b101862ae92a90e4e4ac43cb8060842b0d2485f40099fc6002408e8d2083c3113cb664007851e001caeb41478a92138a004c147042a00240a382150492051c10a88cf023a051c10a9141079201f436f87670ab63a0ca01805d11de07740f0824506ae2aac45582be842b051c08e8215080e2e0421ac45b021910ae3708b9a857f3cbc628421585de051e08e8215086a4d146be842b028e0f2438f87650dfe500c6a38d71057e35b20a3c1471af110d685b811d086a4a7c58089b3195910d610a811d253e0c3c00883c9086a1c7c37f876507ba2beca018aef057e2be221ac3c90e3e26cc20787652aee0f74a018ca5192e0afc65142b98b5235b2155c6ff01c5085608e90b7286a17dc0718b80831b13d40c641b38dfe009a0c6d5c90aea14ca0abc5ab1731047608e815719a904760ab811d031a06cc744891111de505c085808b014e03f42f780fb0e3a01e42fe82ab0a820d3445b87e91046236c8f58ddb0c4a05a42d381f507a2085461042ab92ee31020f3c8ef282e042c04580a7032e10ec30c90cb012a17820d9c1b30faa055c69e41b3836604740c681570bde0aac69e841703ce1c7c6998c412a9a456c2d480b312ee1b9c29e8d2927a25a02155c11d02ae0684ade95b7021e16fc28a8977188e079c62041b382ae06cc388811d02ae06340e8855d0bde0ffc9f4912d0556432415c823f18410ae6446888f1232208c92a8203057232520e8c55d01da568c1bb418d82ae074423a810d16d24bec1ff894f082e08545a28303053636a421a807d0736063411886df260511d60e8845b023907460ab81d101c62dbc0f38b6883a3055c08e81d10faa157438893e9188d07460ab8d3d07fe105c120871f03a2115c5a2444381da1c54b1989fc82af110c08e86ff08ea) (q (ReplayFast.packedGroup 6 0x99c5d7417d8b4e002c0a286010bde05fa0a2c0310bde2ee45f485ff156e106c00b814502fa55320cec5ef0c4e2364411819c82ff189c46c882302fd06360c685a70b922364411855d0bde06767df846e831b169c01885c911b2208c2ae818d0bde322c17a96a6831b169c2e488d9104617bc0bfcfbf238d05f60958bdb0e3a56945d2416182fe07e40b04167ad3635120a4cf81066e3fba093c17d0c5103d620087af083603d49ed825c812b1a145874017882e005a014c5fb0319005e18183ee8017002c00b8937194d005e00b800b2b5607ea005c00b1372049c00483fb0016005c04a85fb02922b2464085ef082e0c1c0144149ab5617ec2f78ad9082e0c0c84883ef1e6a2c2c2d385a90a7a2c1403e8657085504de5058008824f282c005c5ef001636bc0938137029207a40f5414983b235f209bc127001636bc00b8ad9026e2bf2093c00b034236bc0a4819d03d617bc0188459191e152434a852711c21dac44b8c270702049c64d4149801636bc00b803115922c545748afd02922bcc0d88ab48293106c3d784050bde0c541c0839d111e17346d2886f06760524585400b8016059c0ce95ab03cd002e005816703d610dc92841ebab56329a0b3c00b002e07ea005c5ef002e10fc008800b02ce07640f4c45903cf0d7c64041d9998a47c468441678016005c09b8ad8801700c40b3819d08b2323c0a98c9b0016309a0ced5ab1989059e00b8031162a2ba40a98af300162ad20a8d5ab1915051620d87af07fe235c46c88e11232208c44b89a3040624f4a1683630579049e1dc9598812b24dc0084017802e025421f85ef282e042c8a08df9024d025600b8df90012100c8a08e89012a357c6608d05042e35e204ac5ef002e505c0858df922820254093c1e702a102566fc80091d12079c02f85fb012a32e423f8c9a812b105c2fd85ef0606424479a89e50a8a05a463283f51b05017e6408ce304e633f200bc05f001217bc2018127242a067c21985f9002e0ed404a85a70c4e2364411820102d207ac0598214812b10cc0f94017824e56f402f8167002e330468282411af1005e2f7801703b206746b84017a42a17e42f78031012a320400b856b19f90256adc80fd033e025438f902f0b4e0b2461340958f5e08fc446888f10ae0ef41734017a42a177c2ea83bd0aba025400b831f280e051204ad2150bbe17540cf827104ee0254053936f0a3d059e09392150bf217bc02f8d09198a35f418184171e6a0fbc4f285450b4e05a46c583bd21b9049e02f953d0012049c0f4800903ea059c1ce820482cf17fcada841307d60684adb85ef1faa16140b485a702ce065c0f641f59a1233146b183031c6e097a093c009024e35f467781f5194d049e0938d9f1abe33040c88d04824f049c0a98205993609046714153960e47cc1c041279a1233146b18e4f04bd017e0188ff50666044c09385fd0bde017c1028153029614f406a8629118211ba13accc51ac6365c139c415073a3692102cd151a7a34e469884210eda15044e04197814e09ca0a8c27511de065c74489370012100c4778183282e03f430c81f70062329c6778d4701c20c5420e82e502a203ec4a784fd0e3a1dac3a7834d0bd222dc45c87b31046576443b82051db20cd41ba4275926e35c210bc303073a0b1a0ecc0311a42329c07082750b4e16a46b680b503b233bc11a836101fa56e46a341d98806085c09381831a8e0c545839317123a0e6c41181d884eb17ec2a086090c4633bc46b8127123259a20fdd53d15f907ce0cf82c903e61a44053831f04ed07d66bc83611a8d0676018855d0e2207d490a82711daa06742d141f5801207a66778d7d24aa247465386491a8d067604a8db1063e051621995710671017e1998217022606740cb8095058900c6222805f064e02441e4803105ae00243b281450b52500c6024145864e05140f4805f00620b5c2fd80090076189c46c88e11046225c11f831b0dfe2fe20f4c3270062017c0048bc0828b54f4048405f888a0aac3b28327006200ec04883c905ae07a419686ff07ba500c2b9814512d607d402f414591c219fc0a241f5a122360a02fc05f1a8d07a63b2832701220f2401882d703d216a4a018cb083d30c9c0188353007506f67159203047d051646b88d91232208c6ed82751ae5017e9048d7c8063017c0de8bc1065a02440a28765079207a42d381bd061e331401894031966482464d41e98c0206f404883c9061e0f7419681850bde1dac31388d72402246463e8cc91c5632820eec685197d06f602f81bd0bde103c04881dd03d2169c1e48765030a1edc3d686b70dce1cc4448870083d3017c04883c9061e1bfc19681852d321dac31389e311b2594460841dd8122560c5fd41bd881e02440de83c90eca0c3c1ee86ff065a06143db876b08ce1c0c0ee85a70f5a1b9c6d3870083bb117c2f786010c4e0f644f188d711b203f490088231bb607747158d9883bb2bdc23c8d5c80ab1cac02a96b4837b0244ac1832d1afa0c3c1ee8d792412351a0c2c40f0eca1ee42eb87b70f4a3a440f441458792103c0a28184835718042f784e10c52106403041a38ac60afa0cac82d195905d606e80db177d05ce0c985a0828b0c640d1817303f606aa02fc09103ee10dc02f8217033a0ccc1e48175028a07d40b982a3068655c20a2c091086e085c0ce95b50792) (ReplayFast.packedGroup 6 0x35e05995fe8177000c07e80310bde0ffc05d80d70c02106422f820f105e4804411888d23d6471c96d844901ea376c11f82ad01be2b9c56b812106565a4458740f581ae117c05d8ac881bf035c00580bb0bde180400180fd0832083c900888d25b620bc41191eb238e0ffc22483d90b4e58c40188f43055a0acc1cd80d502d214f4b0780df06561f840b595d71c61037e556862b028d035e05d80030016047c0f380bb0bde002c06b888f1046569c55140d7801602ec00180fd0062035c1c080df001656ac54d8a931c8214ba06fc0d70bde3c641c085ef104647ac8e395a701ea2a6cab98aa681af2a642358309082a26f45ed855117be39045d240bb8bde000c07e81450c021064b18820f105e4804411888d23d64b6c0b4839b02fa02ec06b853d057e150463f80df195d035e4118ddb047e33f205dc60101fa10641079201111a20d441785ef07b2169cb18803102fe06543008419041e480444683810bde58c429e80310242035c05d41958a8232320bfc41907fe112496d839b0bde208c8e391eb0062376c156817f06560f843d781211b2d05fe29e8c410a8a02cc14b8d2882fb180407e8419041e20bc2f79201111a20d4b18853d047605f438893e9184d05f62f78823238e035420c83ff08924b6c8f58031047e0ab47a182b302560cac1f0871102d714846d88e60828b079c005819b028a05f40bf827d02d610541ce8da5181505fe005819b028a05fc84881aa82fb00c45dc8be1212204aa0a2c00b028a2efc34188e1112e06520a2c121028905ae35c8bee828b002c0a285ef0bfa05ac0be888f1046376c605417d8a8a0e042a08c0317de1c945d6414580620514460817c833701e40cd81e780162f020cdc00b0476305c1208bd2832b002c0188bb907022eec1898ba0824f153c0934003800607a40ca85f30bfa17bc31488d91046089cad3815111a632920cac19503d2000c00581e708be066c3418ac702ee048456b419b88be2364411819a83cf17bc0f785fd21fe56a44a0419583d2002c00181eb0be617f42f781e70c5223644118195044d07ae005800303d207ac22f86010bde03dc7d780950362066a0f5c5ef03d607be0ba81ee83d717f42f7803115322a5487f816a82a300c40a841e980f2002c00181e903ce2bf40cac5ef2b5606520d8c821104606c4b4741e98016000c2f783ff03d207ac22f8ac883d700c45e38bb906922a5420d8bb70a921a5470889a511c21c745d488972b4a0e045dd41e983d2000c0f541f38bde18a446c88e11046225c8f580f5238d07ae0bb845f0bee1c44abb87170f6a0f8c1f3875d04162b620f4d5ab0016000c55141e7977a56ac54e41e583ca1ab46bb41d9884a1aca0d5c6b9176d05fe5e88bbf048230420bec68317c105ae31488d911c2225c0b5416f8a8a300a0b5c823238e47ac6ed80f5182105165dc8ddb17c104162a28ec6816f2f7c2d48be48007000c2f78055194e04146b886ad016d0416653855d047633bc06f8d6d016a4ad4417882302f9037e21181070a8a13ba02fd2b50d0633b202ac00b17f501064108017a4022464109947a8007005c020800300be015406b80231901035e0d58c9b0626309a02ac055198a32042f780790a1632e205dcca104ce30b202ac05519890186011812a80bf00c464740038bde18040188061028a035c06f8003017633f402f8ddb104630dc46c8eff04cd02ee0d585ef083218040828ddb1042208c90088d9017504166ab831318c9037e06f810502ee09f402f41059b2e424468440df80aa09d41898c6e81af05140bf81d9000706ac3d783ff0bde1064300823f0606037c44689e50406480448c822502de05ac06b862d041e1f142be810500064eb20ecc17f035608ec2ae803119c6099c61b40bb817618a20d5c3ff070206ac446417f847605dc03c8d08828b0ffc2f784190c0200c41f785850586189c1cd818311ae23644118201040605a41958331055a07c443f80b3049a3972030c5ef08321804018814512da34c41c490911042208c09588d900aa18a40308d3c828b05dc0a24173873a05ca0a2c23b0255010600585ef03b20514020817f0d06302a020c14500162f046058c171bb6424420d88211046369448c88d9073a00c42fe86290a7a01045e58267174501062fe868318222fbc0208bac83b301e40a2855d001617bc2fe8c1708362f041208bd3175e02cc0a780d508de4ecc410839d123201045f8417d9c7e5a9a0a2c00b00622f8a00bc00b0b4e05f42f7801717f6180431388d9104604ce65380b79bb635c200bc17d0bde169c09986010c4e23644708823112e02dc1c0814500aa005c13e8c9a802f005c0c6cddb19f9051605b84190bde18042d383fb143e4cf431388e1112e0e0446c882311160804101832b028a326c6628c2706261fe464041459bb60ab46cb87af07c102de2d385ef0c02189c46c8823006202da099c17d0bde169c0058145031a04ca0bfc17f178104ce2f785a7001604cc60585b30c4d05160188bb917c20514848812b00ab453c1f38054833b208c1fd82030402376c07a8d9682fb01e40be418d9782169c7c8817f91c2225c1c0823f17e22ebc8c88bd282fb169c005818d02fa17bc8df862711ae480448c8d7d04b22fea0bec18d0a7a169c0be817f0c0206720d8d201123209620bfc00b0062305c11e839d17e2))) (q (ReplayFast.packedGroup 6 0x1b9405a85c500aa18c2033c30305d10186086857303d618742348b71036615040868b7e80a317ec02888c30fd20d3429c84891ad5014615c85fb0b0e12246b6404180be01440888051008201840d5806717ba09e4693406780a20184005855d1fee072c46b88e11232225c388804f0476025c9f48ba280c3002c020823b0011014603a8041012201445b7805f80f2002a028c00b047601d4020806108e9010603a80910016115c005855d0ae601d430e87110bee00f40bd87b50e864fa42e382fd29ea1e748478985233500f638892b280531574076871513fa0ddc1be8154801b38ac1e3400b801600f403a80272a6655d408e800d02562da416d8b6e801b002c03a95332aea00f400d8027001a2d7c0fa82db1739003600580c50736494421480752aea00f4013863b249a27ac59a400b80ea0034013802900162d62014c075004e00345bf812f00790036006800b8242002a006c075007a006c013800d16be04bc0fa400d801a01d4048800b007a009c13e802902562d140de8b62805301d401e800b04fa180401383fb005205cc5b94029807a18041fd8173001a002c013807504fa2d5c8488b46801b0ecc005c00b001a01d4013809916a601d400d8027172600f41d2805e801b003403a8027007a2dfc0d3800b013200a2006c02700ea00340488b69007a0d640058601017e2d2c0f980a516750036005803d00ea024400d802700822db49048b63013200345a2404180ea02642a08050801700f403a802700162e4c0978b60801701d400d802700162d7c5c181f5212204fc5a7400b80ea00f4013813f00162dfc014cb491bb6010402f400b807a01d42f7813f004e00a4048812b00162d1201ec075004e2c9c7f18075004e00f45918067163a01d4013801b165217ec0488b1f0bde021c1288823111e23641c0862916422c64052c53d04cd021e03a808703522cb2043c07501222c7c0a980bf1641019e03a8027164a424409f8b1a807b01d4048802700ce2dac505803d00ea009c0528075004e01442a08b8e80a3009c2fe85ef0c5223644118b4d1bb607cc5c9403d80ea024400d843702260a7417b93d103ee0b44136803f021e0dec0288195007a021c10583230419019e03a802708ea04fc01380750052019c052cb7f0d722d22033c0670bde029429e807d0e16045a052c41707f6009c2fe847b255d019e0138b5b0d722d0a014c075004e0294014814f028a019a0a7c027111a24642a09255172500a601385fd0bde18a446c88e11046225c194814516fe00a40f24145804e08fc1b340a5804e17f45ac8b4316c202940f9413f8e2601d4048801b004e18740bd863120ba171c06791230b522e52087c29d04da04fa05bc4fd14f502962a08b5a80531c7c304802924a901d6a9e80030132029400180b70aae01d205bc145014b043c05b814f028e02920a7c14f00061efc2b180e6829f043c05b86010bde0dac31488d724024ad4677410f828e043a0a5c457000501d603a81ee828f0ecc001410f821e01fe04c800280eb02d407687150dca0a3c0a7873d00fe23ac2b9819b00e9043e08780b6828b07bc001410f8006043c29e80e788224a7c38980e722ea49a49f487430b221d5c36c8552821f17bc300862911b2208c8e380d52c6203f4001929f0e2649a40a540b78006026405b4029923a24843f4802880af16fc11595b700ae15b40cb40e581ca500a05bc003076602da072c0b5002e0dfc0d140b7816e4a7c00140b78006074405b40d9899633d420e8d4c80af16fc11595b52b6e185c0d085d70bc615b41f183ed021e058402b95e8816f02dc06c8bfb000645c42ea816f00061c4c31891710bae090c2fe826b028a25dc37380e524c2063c6b740e58bde000c4bb84770dce49840c78d6b01ca33aa0a2c26b22e217548ba875d24d205f41f682a10436012ca7986d9031e314206cc0030e2618c42f780d9028a04ac5f481d917bd036600187130c6209ac8b885d5037e049406c814702df02cc053817d07da0a7c16940d98bfa05bc06c41478bde44b48838f2503f6051c22641fb8bde23644708823112e471c1c085091aad02de2f780030e2645c431885d509ce48542fe816f016e03645fd40b78bfa04ac5f480b70c1105be2a0816e81b303641ff85ef0c523cd446b88d911c2208c44b91eb088e2f4c60b8119865604620d0c1a103d9029667a812f1aed022e04580a48297052c16680b3014e094a08cc4250f5e0462072c0b3000608d416f80fd0b4e052c06b80e501150276092809c834f006c0d341f98a9213720d6d6870c09051e2808146822306fc0d640878222021a0fac01b061507be2ae844281eb106407a41eb8cd6008201fc1f7007d07a63b984da83cf04ac66c41ab837e0ec208ec3270239066e19382d680770c9c01d40e3837e038a013c1bf004d006627f8018821b06fc086419587e21762016c431005905fe20e828c82fb1044abd416b89ae096a0a3c03905c105161d6800881bf153cad440bbad6e0a0423e4003aa7a000a02fc6010bda10ea02ac49302a9005e372835a801710641fe823f0ff2005c4464003801602ec00180fd00aa04cc410882324022364a3a81e50242017a005c1450006002cb07932d0176037c7d74145828a02ec11d80791afa008c67741458176015207ac427084633d206fcafd01b6329a057c5ed015d) (q (ReplayFast.packedGroup 6 0x40c04480f7013a3d92044c307073a012400c8893101a05d423640298d122234014819880af1bec47340558b520f6a028c07d0dce0f442e280b90526195c2aa85c5085500a62bd87ee80330fec5c24017a2d2458425c8f28801b005c006953d2d6e006a006c019002e0034a9e96b701c62e5200cc0790032005c511800d021a2e5200cd53d002f014401480190faa08ec00b80a500360c3c69e4017805208ec00c87d500a2005c00d85bf00aa31ba00bc32700a200a411d80e3013200643ea800d08aa31cc4bb83d12ae21b9c18980a1016609946d88d6724ae005c1ce8f3b1b1d0066014800d0476006401480970b7e315402ac97707a255c43738265274e118c032865900dd006600d80188053014402b87d51a120144006819b014a015400d802900ae1f540448c95060617bc05a408980ae105c3ea800d0336029402a801b00521574028871127d2022405340bf87aa223a053c5ef04462e62044c3031859015e02a80a500ae006c006819b0aba00a41338c5480af33bc006819b014a015400d80290112015c5b28bdd1a22322c49c80ed27160d5202bc05500a20364006819b014a006c014855d00ad022602880d9001a066c0528055003600a42ae800900af55dc388880907f24fa43aa8d7d0f5e31242f7831501da5ac4410882510fe21c414d832f1691015602880570faa342402880570faa00340cd80a5014e0154014851d0b7e02fc4bb83d12ae21b9c05992530f560a3c044927f0e760ac438e8d8509e2302205fc00d0336029405385bf22ea1c4c8b8926902fa1d7431885d70baa02fa053c05100ae1f54052851d001a066c2df80a718dd02fe150804b061a1b640d2873a814f25dc1e895710dce1eac3d6931d0026568202bc0a50b7e31544bb83d10dce117406b405580aa015a052c00d00a20eac04bc00d1af10146090800d033601441d9807904fa020c00c837306f204345bb8b4f16be1d141ce8b6c80332e0c00c8d7280a300340cd8051025600241d980790106324469983f317c901460068051076601e413e85ef0106025c05280a71042480495a8d04814f11bc66080e11b2502961d48bf3181a2f541768bc2812f2ff41b7938b0265020e14382ff07d60f8c0f482612c02163a028c00d13724bec488897718d501162ee8044801b0144a9e84bd00a254f42fd96b71fc653f408685ef001a54cc1d9871300c218c429e82fd0c4a235c9008097164d0036028953300a254f47f194fd2d6e17bc041853d0ac60bf408685fb001a1892041c0512a7a53f4b5b810d167a0f3437393e90e82001c3608082812f38ac95a8b56801b235c46c9201104600341284083a502001c1eb82550026497a028c0830122014404180970faa24fc37c929f0eca1bfc2fd83c928060ae40528ca701ca35c2052c0bf1ad5025e49f86f9253e1d9416e86ff0bde103c2fd85731afa02441e49403030a025c29e83970f5a169c31288d9104647ac0b48e25063a11cc4bb8c69185a03946314097812e15cca978104812f32dc7068d848107025c3ea80510106029401e80a6816b2e6469e82291a11029e0868b98814b055c2fd8d8b173234f42a28aa88107025c3ea80510106158c07e80830aba158c29e8051012e1f542f785fb014a1894934841122ea1c4c13588d90eba208c6c591c701aa0b3416782a100961b6439d8a290d7e25dc12980a70a21020e02880970faa15cc03080e70bee1c4438b93e90f6a093c3ae810b0dca02d42e296810e7223acb14808303d9042e07e8d8b0a8a17bc2fd8573024a189446c8823238e03542908523090613e400980a7009649bc36c965c81cf014404b87d501ce1b9405a8e29295255c463740e781ce03f62d48d8a81cf01842fd80a50a8a15046c240a58bde189446c88e1112e362c0528d3701ca3252052c5ef033a331204bc09701ce158c052808a81db198c5c040e7812e039c2ae808a81cf014403080e7014b1c4405240e7812e15cc30e84690bf604345bf8b7d169203962f7835c817f38346514097812e1c442ae80a5a7d2315204bc0970ac61b9405a8e29295255c462a40978bde01442fd82b9012e02641b5862511ae492c6be8d6d19de1c7c1458d70812f0ae42fd8133104623641b5862480c30264073405180a2025c10380910ae604841d9807904fa043403081b716ba2dd40c98e2b1c3620bc41180a516d2376c5a240a59c56064c1fd8049073a0c540bf409780a2025c1968121076601e413e810d08ea0294590932b16362c9458e84150e89029613e83b30242253c3b588ef03062dd45ae847b0d11025e0288079011704345c0406787ce39f2028c32d02420ecc03c827d00a2019c0458621012e04ac64783f31a61025e04b8c9b190232e40c98b51020e13d42bc864a812f025c6ab83f319c5025e7158049105e0c0c411818c8117106404585410a8a360c07283d118c9022e2f785fb0c4a387c46b819324024ad467140679ae2329c1f98cee80a301e413e83b302420cb4028808b18162fc45e08be300ce2f4a045c27d024215cc03e894f01f62444a0b88ef00ba1c2c36f876b0e3a25dc07e810b0306022c053828f014a17bc0518096814b15cc7a640978bf60532028c0790ae6014405a828f17f6017602e894e80a30dac5fd894f01f6505c477876b0e3a03f40c18050810f235c46c9201104638ac0b340558ac6) (ReplayFast.packedGroup 6 0x13e0118027001a01d45ae4049801a009c03a8023001e2d840e5811119e9008e0068023004e00340058075001e5adc024804f039605dc5a94049801e35f2013c027001e01245ec8a97001a01440018bb7163a044422c8bcc80a3009c0248a97001e2f64095800d08ae06045e84049809200340138051023a10941af800d0bde29fc54c811102762a72028c00d0006115c013800d000601242128aa300ba4a7c00680030b3e003c30e80a700a22f840ed8bdc80bb003408d8c0a80a3238444b8bfb060e579a024c027007f003c60b403b836206ba013c00d004e5adc034803b0092021a01dc00f2d6e03d400685ef08ae000c01d812b16c204ec67a403b801e02d46624027801a009c01d8051151e01740068027025606045ad403b8036003c006861d000601a401f803b014e021e22f8cee807f003400185ef00361804007861d0f1e480446b845f253e029c01f406995b20034011805f801e2c5202ec00d004e02bc5c74051801a009c0078b9316c202bc5484049801a0d7a018d29f0061003e006800f00f2009a007c00f001a012402f82ee809300340a3400f801a017c090800d028e003a01fc00d0be618a200dc00d0036167c001400f801a0c140ad400d8092021c0078051007e02243ea8cc5001a012404487d5010e1bfc02e80910eca0f24a0184c700d20c3c00885fb01fa0912044c087001e014401f8069194e021c3b286ff00ba0124034800d01220f241879403002256ec22980a2807f45d43899385007d014602480510e120222007c04900a2003c0048709001e0024044c05100d22fea043c049001e025a02ec05d00930cb4007805100922f8a028c0510a92022a028c0890c0201a4006808b01421bfc048929f05ba1d9449f830f079203dc2f78011280603640288f9b1f421cdc7cc87ad0882169c043862481b301a406c87d501fa180412240d98c02028e15c82448143003c044809780d234f43ea8d208117022402ec06900b902261968089001e0ecc090807902561e3c419880d1a6219346474089865a003c0068ae880d3547caba96b701c6003ca9e8b6a8093003c09b402987760bca007c02900920224007806901160394071408b81320362034c00d0112003c154802900d2039407180f706a2028a034c00f0112022c04485fd001e012438888090e2e1d74039870500961b6439c853d0aaa5ab412280a080a300343a680510faa0772028c0dd1949003e014800f009202640448ca70faa3312007c0970bfe1f5407285ef0052022403480e7009209142d381050dca35c402895b11042480441380db0bfe52b409e800f17f50146ad88821249617fc12287af001a004427a8e0d11061be4028410581ce00a404480e500d2036c0068049013203dc30e85671f41025e073800d00520124044809901ca01a46be83090bde03dc06d95b11046223c00c8097002204143728a431ac5041630e85671f91025e18495b11046223c00c88d9012e358c6c58e4118dd039e014808900b901a6006806881cb012438888090e2e1d7403987050aed035e2fd85ff17390226a99804880a31cec2ba8fb8809300a4024824901ae022401480e50faa45c422b85eb060e01446cb40e581ae0124044802908ae35f42388d7081af035c07287d50052342200cc39d0031039602480d719dd03665a487d516a501462a7805081af012406c87d501ae329a06cc0d701b1014606e810300a103660148cc481af26cc04440b58f1e0a0c41740a7abe21034a8283ed02fa029c2b34049809200a4b5b80e316ba18ec05a40d58f5a1eac1ef930325fe4c6c49d81f0816b24dc02496b7011200a461a88d31042480461e94ad1745012631d840b00525adc0718089064e003405a917502c605f41f68451079e1e749a9871d009102d601496b7011202d400d80e316762d342a7861d168214142ff8244816b5adc2f78089005224dca7e80b502ea11bc4108ba108060a6c5da8ba70f5e545205ad6b701121e3c417882311a656c465c40a784f65aec9f383ca812f16a40ac40898052022404b80a700b902ce14d9514814f00a4071800d126e2a3a052c3bd00da1eaa04bc029012e0172051c00d15121f5454840a18052017204bc0290112038c006953d150a29fc546824b1521022601496b700bb00342488afc80ab40c4801857f205901468f6846e8093100c2f785fb0206404c02a8b3b069e2ce2014d5750092282c014800d0766191c67740498052003409083b300f233bc57e8bfb194e37346b84029809203ec38e894f0ed6282c02e800d0c3a020c1d9827d00f201f40088911021a1b7c385808915a22a1405180510051022630e800d0092020c1d98079141609f4488810d00fa1c2c04480110dbe017407d871d129e1dac051802915e5022650580510781012602e800d010604841d9827d00222b64579804906062b22024c049154501760068121076601e402e82ef021a58bc08f8305201101760068083002201e413e83b302421874044807d129e03ec488870b0ed61c7404b854900a200a4671405180fa1b7c02e8aab0e8601442b340298d123aac01440978bf60fec1838549020600a44d99013193100a62fd839d00520062044c00d0106004403c827d076604840448097179631e467084190612042204bcbd300920c246404089801a048408f8083002201e413e83b30a92)))) (q (q (ReplayFast.packedGroup 6 0x5ec0db8fff206a05b4010407b826a081c0a6800b02760e8c0a880f100f62b4c18380fb035f026409e41ab8842041c3d782d903f906a63cd87388347068c001407580ea42620d3c1730a7e05ba0b9c17309621294854416f82de0d946ac41a5836e033c5f69034834705ec0dd41a1966651d207ec117021a03f41a58dda833b0e9c2b781b48337002c084413f81fa39e40f340e181b6038409f41998552036c9be4197832e073c0e28edc832f3dc40e48eda831b063483a9087096a42120c6c18d2116127483d418d895206320cacff11fba127c7f3418f839213040e79042831b127c83c4185830a06348ee849b23710636252849f235906168e191a5096247320add1cb238212c48d1407582b601d483b81c3215501d624f84b100ea070c858405baafa016a0c0c1e7060e04120bfcae10a9a344a02ec60f0b7601720bbc67326ba059a0bac46526b9059e0b384cd095e19920b9d0b52166126c856416f86ca061c606416998a60e846254123824605a40e081cf213505a678d81c51e01059e26681670966126c7a741679e8e129c8d0416382a202bc211811482c357940b0917d098245fa0b0c4ab095a461a07dc0fb01be2f040b68327037e05ec0b08c9b030e40d4aa181b682c32b6c662842702c2551431c8ac90ab2034465c416195b63314306842702da169c2dd8cc103123db41d194fd194d03ee06f861301f6169c11740fb81f6058406f86130bea3f8c31b816302d20e8c0b341698aca2b0a0b3c16d037e41340698c2682c7184c2fa86371fc617040b68327037e049465383a3209a1e7c0699145018636b4abe8f21209e411c0468de481a7184c2fa86370b761e7c1dd8abf228a0f8c10e8a7b01a6143c3784161864e06fc0bd40fb82da0c9c0df817b20a901f64a7877101f61af4262807c820f05b4a67810682b742d48cb81c3211105662928f01039a40d2083c31502da556a010c117020e079a001c0030041055e0018b2a82ab000cb104153800639420a8c0031cf5053e0018914829b000c57a414b80062b720a3c00317ad05160018afe827f000c586413d8006339a09dc0031a3104de0018d5a826b000c6a54133800635a2098c003162504be0018d94825b000c5cb412b800635ea093c0031a0d04760018da08237000c607411980062fd208bc00317cd04560018bfe8227000c5524111800635d2087c003192504360018d348217000c5754109800634ea082c0031a4903f60018d4281f3000c56540ed8006327a073c003178903960018cbc81c7000c65540df8006330a06cc0031889035e0018c4e819b000c63a40bf800631b205ac003157102be0018cf2814f000c6c040a380063072050c0031b35025e0018b168123000c687408f80063642045c00319f502260018cb4810f04540474085a0a6415c252905080ff41dc03ad089093e420a034cf732096411c8298a1320ad018647b907280bf03340a1952480bb17d4319405380062bfc57a839d15d501460368050809f000c024876d1b4101260018d60807300e433c8130805f000c0174041a9e649bc9fe962903d900fe38888090b46014c76a40319e5a45b409a8fc48047008c013c0030f11008e0018aff15960c0c56e401b800633cc5ff8c2f1b01003e1588c50801b0f44203400b80060efa004c29b0b39000e001800d0061000e00680270082000c00580230012003c22c8c8e801f008c004800b001a0542004c009001a145a001c0090016000c007800d15da349c5b785ef08be2fa434a88e1112e120401f400b808201740058009003617bc006841b0276008c54784591699006e004800d02f603b482e400b80060034005800d009217bc00d81af1046223c46c8695009d006e02485ef001e00340048b871522132400d844b16a50126007800d009225c400895bd182e003c00681cb1af90126007800d00122a4400d804880bb000c006800a809f003c0068b0107022bda00dc003001e00340b189711522006c5c3845f01de2cb2020c40b2a32000a01fc0f91a3500ee21b808f04de48c40428398804f000c005c23b0015008e04c80028013000c006807e8007002408880028013000c01180090082009c05f84ce804f009c6774003807600fc006800300ea058a01dc00d007e00ec00184570082009c0118009001a060467e4041804e003c684403f804e2d7201dc027001a010456c40278076009c0118009001a49541ea891c8077008c7f18027001a0d7c013803f0076003402782411699013e2f7800d004e17fc0118009009e18a429e800f00c100ee0118009004e00ec00680750bde17fc02781f90c5100fe01f8b8080a3067c9ff404f87f6109446b88d911c2208c44b96b108920464223403f801a01d457e4027804e06fc0118009064e05ec0b6803e809356ac5a94027801e009c01d8b98807f003482e403b801a052a013c02300120034005801b0006058c01d85fb0bde0034007800b00be0f0c013403b8046002401d801b8bde0034007800b00362e4c54880d7024d00ee006800b0046002400181630bf600ec01f8937004500fe006800f001659bc6bb85ef01be11ba01dc00f126e2c02013c00d082e04b2011c02317a600fc01d8023001a009c03a811d001617bc5f18425001a04ecb5b8bfa807f008c013800d00ea2c9a01dc03f00470124011812b0c02003402785ef0075) (q (ReplayFast.packedGroup 6 0x242c8b2401d896241d2004c00500ba17043ae876327de1e7c3c8804f0b86554c47d80370e86012c51486f90e221ec4b2780070056026c62e81670186018c0048395007a030400e801f054e52d41fb80c5087900f600a809f008d00262328176800b1ccc39a893f00921d8c0278005001615642b295530abe01ac23e8021001216ec2e1879f27de14448a683df018500263998005001615642b295530abe01ac01085f500921d8c23e8dbb009e24fc39a803d0562006c8a68aab07be0f44001817b031a140c06e82e2800b01243ae8763009e1ccc49f87350e3a53f413e80050bea15642b295530abe1eec035847d07ca0f8c1f48021007a002400d8aab07761eac1ef876b0f020e340088057062e307c303806f21a62b7c617868680df03d40d681290341015e001817b267500262dd8008807b546c9f740218332588a00dc0212056275200cc0c30345002631787910f3e0e441c98a290de60592002c27d29fa01243ae8763009e1ccc49f87350e3a00bc0028457007a55dc2fb802307ca0f8c1f4801900121e441c8839314524bdc37985e90b1a186c0cf85c68013008c09887ab0ed61e04a97800902c2006c0818126803704c400880230912151c7429027116e22f406f811f03c2217c09382e70255002604580890012023a00cc3bd07761e7c0bd80c321c2412c8718f110982033a002c02f0e6604c4a7e8049009e24fc00c800302f600141dd81530a0e412a002c733127e53f400c802f00a645c42ea841102f6000c09880ab00921d743b18567009e1cd402b84e50f2201bc0be82cf000a0b0414a80f30272149433085e500363ffc0e38ee680df1bd42b04005882205f4002829480af1eac99d806d070a0e2c7694019805e01243b1856709321ccc09880ab29fa013c49f8735077a290c2e280a50f561bd403780f700ae067caef801880df05f420880b90706571a02bc0110262008c03d80f71f9a3f3c7e28f8f1f9619d4074857b1f764f447e340498e6624fc390917510124514017800b00a60ef4a01804880a703dc098807b000605ec7b9808302da02d2027c763046d01264049145005e159a013c12501ee39cc15d8e6c804b13f437982a48043121c4ea849d095245da00cc01b00f63d92005c025001604b2006c40307fe0412005c0bf00a6003400596b72aee0f8cada880907a21b9c00c807908ae1bfc1ef81250022009c12b804f023a0bac093400b801a002c00cc7110dce1c5c404875d00dd002e006845700a6049400696b700161c4408f801b202e058c27f802707a21b9c03c900b202a0064305820f1066216c09380212662038c076839d021d008633a86ed00ae378200dc1010206051a00cc11901ce028c08a81170322051a006c05300320f44a878125015e003407b80f32ad24c3c2088713013204942d2800b087a006c1a385670dd254fc14a8a3109be497a00dc5a5015a02e4518856707ee0b2c192828926490036092800d06f6047c7399267293d0036a8780af0016049404b807b0dce024402480110b7e00349d387ab0ec61dac3be806500de047c00d8f65073a0082057c00b024a02bc1d9809700f6048408f8f6502020084059839d023102be09283b301ed01ee092807a812f049407b807b1f350246092809101050126095839d022e043c0c980fc8033014c04b812b025e066c4698823111e012420a839d00322b4c18380df0132049a04bc40b246900960128053805e04c2012c0250016042400581bf067900960298025012e02bc18380d7019a06ba06bc00b01320602066c4150e261044066823101ad033618a84150e26104406c40af8e2610440058135022a04141cf8315019a02bc20e80d704620366165829910da46c419740d7862a0e7c20188110dc6041a066c0ef05a204441188140812f002c0138091016a0c5404b811501c6282c20080db02da06ac053409780160c2404b40b5820a0c2408740b3820602ba048c135061203b2041c0f71f3201ee06e80e101c9014ea8f802500a645d48a887550bd60124a8b811724820cba029c02500a65adc205802f01ee01ec07381170232046c06d840511a654646e788210166051a03dc02f2d6e03dc0128053037e01ec09b813b01da027446985f102da100c4138825115e21c471d86f90e4203143aa839b02f60cfc15a8f7880f7009402996b700f6043c07288d301ba17c44138825115e21c4197875527261c8203dc07b01b2102c98f407b805e5adc07080f7037e05b43ac4053881600bc089842d262a02d2012c025005e014c30696b72a66547c03d92b7105e16dc04180f90296192408540838b6e1efcb5b8083021a04fc08740838b6e049c30692b7105e208cb5b864911a6039203dc14d026e04f409d84091ccd014e10381bf00a6061c0ab80830265014e31d80b50c76033408080d7083e002c104883110ee03642178a4f0ed625143e787270baa56240ff875d00c90096017807b01e2009404c809100a6025c07d80a7020a4ba40b6840101b653aa07dc3a11856223490092e90239025e07d810e80a7107c0a2809701f2042c02987af25d20c54157816d056d00960128091801604c2012c0f1021206fc0bd8187040e0e7c0b6904d206a0f4c01286e71ff60244306822110f61dac2d387a3024e1d5407f82470289024604b80ff012103c60c381bf040e0cb40908083023e) (ReplayFast.packedGroup 6 0x17040028034803f003400580290b8217d4002801f0c6e00fc01ac47d2c9e1a2c8a2402d9a9e31446318c3f08722eaa00fc02d001a002c02e81b7004a00a42e080c32aa623ec2fa863702f600fc00180f70a4a007c0b4402d801a002c02e80252aa623ecb5b8003036e03dc0bd801f18c900ae0bd80f7000606dc5f680cf00423dc2014c00d0c72002a012c00d0016159431c800d001615942fa8005004a1ee43cd8740804b00340058565000a1d04006800b07ca1b643cd8795228a01943a985dd00b1007e283801f004a2e9c0c58bb0804b06240c38c4c803f427c820400d80261c2c381806d001a17d4015801f2ac6009401486d90f361e8403287b906420f8c1c8839301020672014c01f001a15940028740804b007caa2800c803f00a4009870b0e06003401680350e221c4c07b802b00da0b7413e8005003e00941db8037266e047c061949e804b1eac2e094fd004900a6009870b0e060034016806d000a0eec01487ab0eba4cdc03282690d9219cc1ca401f80261c2c381800d005a00d4036800502e2007a01ac5c30149007e0098711005a1c4c00685f505ba00143a093372a3636b406181d7003d00b600685f500261cdc36c8065045a177431b402b801a17d4009870b0e0601b4389871105ba0014309831700c610cc0bd80f700561b9439b86d90dce4a6c319806500b61e6c3d0856f2ada3afc3dc8ea307ce13aa015c0130e22003418b800305ba05ec0318fe30e26001401a83bb005a2aac3a084951b5a030c28380f720ce3de4831802b1de100de0bd8503006d00b601a83bb001a018c00987110e2603dc16e831702f610cc30985f50e161c0c03680050e8212546d6805b005a1ee4a7f8038805b07dc009870b0e0601b4002875d0f62019401682a3007500e61f384330422021c180403781ee2aac836906920d63de43e08094806b003403180130e221c4c18b82dd1fc61c2c381806d0f561e942e0875d00ca00941348006804b009455a402f81ee3dec779907120de00ae25c8020804b030c07b800302f6008c2838f7b1de60234010402398860e8c62a400da9fa0b74006802f00261c44389870b0e0601b413e8005004603dc098807b00023ea47d787c10142029c051815524e5008e16e80130e2600bc3888053077a1c0c3858433033e014475f806504d202fa00fc17b01ee144406780211ee5004e002873b0dce004c05f401d8db21b7c00288092aee1d741f384348027001439d86d90dbe17d48a287bb0eba1e6c1f3804b00131bdc2ef8634800b002400286e7017d001600980050e85004e0098009001653f4385870300da1c4c388802f000a0ef43d2875d009e04c407b807b016229bc0118fc71fa23f347dd8fc91f8a01c4252874a8027002400594fd0e261c4416e802f00a50026002863900121cc43cd91448013170c2e085a7000a0174aa988fb0bea002440491450f72000c0bd870b0e060fe4009957d27de0074067802500c6007c6c18183036e17c403682010f4a20941cd9410804b008407b80c31db63de47c28f751efe38147c0401f8b86000c2e085a7024a018c6c185f10402209440f9409207e410c81b94a303a9007600985c1001220248a2964f0b86001402e81670186018c0ba80130b8617040048809228a593c00281670186018c47d95532afa03ac381870b02f6000c02e801f003a0e3c0128189034e01b40c2857f02b60cdc29f8be0803f141c03f40138bea00243dc83e707c6170440491452c9e1c0c38585c311f605ec0018f37000a0174aa98029002601cc0eb801f02ce00ac0128035002203dc0c5803700ea1e640c2857f21063f9404e8502806f05fc0b6801d803a421c24d907a806b17040eb802502ce170c0bd80032a2205bc01a853f00e90076252801c806b02a43cc827f0ade1cb417b402b836e018c019402582e600aa00fc5c100124514002805d0026075c38580730e520b5438180290bea1ee41f483e707c62024b2785c311f605ec0018f372aa6033c01b801f05ee001c01a805f050a01a200fd4e504c6007c0db8e530372184c01280930add007e820903f0a5a3fe2009c009228a1c2c38180290bea1ee41f183e50b822024b2785c311f605ec0018f37000a0174aa9801f0026059c0678037006a1b0453781790e5d00d60b38291000e575c3cc8e97006a40ec820903d208600e481c40379a9e2fb40c58063002100d677b8eeb1dde234477e40139b664fb414880132bad009e6668c891a26010c688401faaa600248a288fb0e161c0c014914d000e057414285c302f620240018f370b82001402e8037003e033c6a784a30d3e009c03181b717da40ec8218f71283a40da013c011004200cc0c58f70803f17042e1803503c200dc002805d27de17d400487b907c620248a2964f1e6e554c47d8033229a001c3cc815d09461a7c00f8613043d007e008817b0006009c0d3801f0a0601540648f80806b00dc002805d0b824fbc0048809228a593c38585c311f605ec001955300c6099c05481b7229a095400380eb0f32057496c84a30d3e069c83280cb006a19ec473927d047252ac0a44037800a01742e093ef001220248a2964f0b8623ec0bd80032aa617d407b8143024a018c13388ff008e06940db914d26ea128c063869f003e0e3c042401f830a069c8328055003e00ae85a90ab093e42c200fc1890afe))) (q (ReplayFast.packedGroup 5 0x554c00785c10b761e6423e801701a600649fe82bb0045006607b80191dda023404a801d0972415a00ed07d20fe1f0484040199efa3e1425c8eda802f002caa980f700423e1c7c58f890f82362a007c00d001600248a287030e16202447d800107a61b9c3d1830d001e11f4b2f804d0abe14ac740400f801e00340058009228a1c2c38188fb00020f4c37387a3061a05ec00285f50f724cd44048025092a002caa980f72a5e06340108f7d1f0e3e147bb8f7f1b1619e438f81e2801f00340058009228a1c2c38188fb00020f4c37387a3061a05ec0129553101203dc002827f27a248f424a8dad002e003a004c00d001623ec00083d30dce0094aa980050f3e05ec004827f0e7648f424a87111b5a498407b82b1019e003e0108f7d1f0a3b6c3588f7e8013003400585f500021e7c3ae8763000a003c032804b0f760f9c004400f801a002c00280010f2617d43cf88fb07a61b9c3648f5f001d005e00c801d098212dc83d4015800605ec00a80170032063c00ecefb096a3bd200cd08b1df212e483c401781ee000c281808d0032005c7ac8ee11e0a0dc404e4019838a3c1c78186a31e11005607b800302f6033c01081971f05003e006800b0bea00043cf88fb02f6546c99b8639036e4ff42ac81230005000600e800d00161564001855f004a554c47d85f502f603140008019001e16ec31780290df21c2c381809b005e009c061800704ca01dc03280bd0eba00543d284fd012500be0db8e53086e02da014c01d018a000400c80050e750066006800b0bea001439b86d90dce1eec1f18066801f0074006800b11f600942ac855f000a003c8a98018801f0074006800b0abe15643d6876308fa1eac9d380c5000223ec0bd8003004a554c3818065061a075c36283df0186141c0e9800f005e110403040018002003400588fb02f60034005861303ee00742ac80030abe00942fa951b0c6a007c0138e531cb60f8c3dd87b90e060d02013c525092e056200fc03303c20862000c00d001600742ac80030abe0094aa988fb0bea0014a8d8011036e05ec015802701864ff4373933b02d6057c39d80070df24bfc00f800120a215fc81a40278a4a05641c3818b03120e8c5ed4023a0a23fec2989058803b001491e801c803f000c0b68003004e0e84690401d803a000c012800d0016554c47d80290b82030c00f8fe3006a00c4011817b000600bc28180cf011a0bc2018c025001a002c00f9553003a03dc01480350b8223ec0bd803900b617d403e8fe30186000c00286d90f361e5403287b90ade0f9c2758aab006e008c0184039801a002c00281a9228900760028711003a1ce201ac00d0016) (q (ReplayFast.packedGroup 4 0x1b643cb879d228a1ee439b8065008a18ca002c00100060f441e780170012003400585f50b86558c18b88fb000a0d14a8d801100821cec00595530c7236b401681bf0562006c8ef81df1752063400785928007005c004800d001617d400085c32ac60c5caa988fb000a0d14a8d8015274e1eb43d587632a5e11cc23e80132a7a001c008802d0562000c8ef82fb2c1e3af200ac00d001600042e185f50c6a177c31c80050dbe1b6439b85f50029005e004800d0466002a00ad1450f761d741f384d4801f003c0c98d471a2a2bcc6ab836901a1003e00790ad093a42ca007c14f095242a2001c0d51556006a000c00d00164cdc006800b0bea00040018f370f3e0094aa996b70f261e7431d8fe311f602eca8d80c3036e00ac00a890d0561000e0018009801a4cdc0054003801a002c47d8025001e140caa980091012000c17180dd228a1c0c38580f700020f4c373847d019e005c3cc830d002254bc2d68194802f003400588fb00122024001800f05c6009428180cf011a554c06e80f700020f4c37387a31dbe003400585bb11f6009400785032aa60024404800305c603742fa87b907ce0f8c07b800107a6001413f923d05f218bc00f811f27fa27a47b2400f801a002c47d817b000a17d400487b9266a45143858809000600041e986e7004a) (ReplayFast.packedGroup 0 0x6800b0bea00042e18003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39066 : (runProg 6 (evenMask 217) (s39066,get4 s39066 0) p39066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h42 h62 h80 h88 h103 h106 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R Z7056 u88 88),(R u1 Z3 1)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4378,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),Z5267,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6146,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z128 65),Z3591,(R Z7256 u128 128),(R u65 Z128 65)⟩,⟨Z1024,(R Z4735 u20 20),Z1024,Z1024⟩,⟨Z1761,(R (R Z5424 u42 42) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2529 49),(R Z6454 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3830,(R (R Z7446 u16 16) u80 80),(R u39 Z309 39)⟩,⟨Z1200,Z4858,Z1200,Z1200⟩,⟨Z1936,Z5554,Z1936,Z1936⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z6764 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z4095 u42 42) u106 106),(R (R Z7659 u88 88) u128 128),(R (R Z511 u78 78) u106 106)⟩,⟨Z1400,(R (R Z5005 u42 42) u106 106),Z1400,Z1400⟩,⟨Z2210,Z5746,Z2210,Z2210⟩,⟨(R u124 Z3035 124),Z6909,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3451,Z7088,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4431,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5314 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2452,(R Z6246 u88 88),Z2452,Z2452⟩⟩,⟨⟨Z175,Z3637,(R (R Z7304 u16 16) u80 80),Z175⟩,⟨(R u93 Z1077 93),Z4775,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5453,Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z6542,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3884,(R (R Z7472 u16 16) u80 80),(R Z351 u103 103)⟩,⟨(R u93 Z1293 93),Z4925,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,(R (R Z5601 u42 42) u106 106),Z1973,Z1973⟩,⟨(R Z2809 u56 56),(R (R Z6790 u16 16) u80 80),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z545,Z4210,Z7735,Z545⟩,⟨Z1419,(R Z5193 u20 20),Z1419,Z1419⟩,⟨Z2239,(R (R Z5846 u42 42) u106 106),Z2239,Z2239⟩,⟨(R u124 Z3098 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z7180,(R u1 Z43 1)⟩,⟨Z922,Z4516,Z922,Z922⟩,⟨Z1624,(R Z5343 u20 20),Z1624,Z1624⟩,⟨(R u49 Z2492 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z191,Z3719,(R (R Z7403 u16 16) u80 80),Z191⟩,⟨Z1119,Z4801,Z1119,Z1119⟩,⟨Z1838,(R (R Z5488 u42 42) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z6614,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3994,(R Z7505 u88 88),(R Z379 u16 16)⟩,⟨Z1335,(R Z4951 u20 20),Z1335,Z1335⟩,⟨(R u39 Z2032 39),Z5642,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6839,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z567,(R Z4265 u20 20),Z7773,Z567⟩,⟨Z1451,(R (R Z5215 u42 42) u106 106),Z1451,Z1451⟩,⟨(R u124 Z2285 124),Z6006,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3216,Z6966,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3545,(R Z7227 u88 88),(R u1 Z90 1)⟩,⟨Z967,Z4588,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5377 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6383,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3764,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u14 Z267 14)⟩,⟨Z1160,Z4826,Z1160,Z1160⟩,⟨Z1860,Z5523,Z1860,Z1860⟩,⟨(R u120 Z2666 120),Z6724,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4047,Z7590,(R u65 Z441 65)⟩,⟨Z1363,Z4978,Z1363,Z1363⟩,⟨Z2074,(R (R Z5688 u42 42) u106 106),Z2074,Z2074⟩,⟨(R u126 Z2979 126),(R Z6880 u128 128),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z600,Z4326,Z7818,Z600⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5238,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2321 109),Z6078,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,Z6996,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3392,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z11 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z4384,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),Z5276,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6174 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z141,Z3596,Z7266,Z141⟩,⟨Z1031,Z4740,Z1031,Z1031⟩,⟨(R u39 Z1770 39),Z5431,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2549 113),(R Z6466 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z321,Z3852,(R (R Z7453 u16 16) u80 80),Z321⟩,⟨Z1215,Z4867,Z1215,Z1215⟩,⟨Z1943,(R (R Z5571 u42 42) u106 106),Z1943,Z1943⟩,⟨Z2770,Z6777,Z2770,Z2770⟩⟩,⟨⟨Z519,Z4120,(R Z7668 u88 88),Z519⟩,⟨Z1404,(R (R Z5014 u42 42) u106 106),Z1404,Z1404⟩,⟨Z2215,(R (R Z5769 u42 42) u106 106),Z2215,Z2215⟩,⟨Z3043,Z6915,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,Z7124,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4444 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5321 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2459 u16 16),Z6266,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z179,Z3644,Z7353,Z179⟩,⟨Z1095,(R Z4784 u20 20),Z1095,Z1095⟩,⟨Z1826,Z5458,Z1826,Z1826⟩,⟨(R u49 Z2586 49),Z6562,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z356,Z3889,(R (R (R Z7478 u16 16) u80 80) u128 128),Z356⟩,⟨Z1309,Z4931,Z1309,Z1309⟩,⟨(R u39 Z1978 39),Z5608,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2820 120),Z6811,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z550,(R (R Z4226 u42 42) u106 106),Z7741,Z550⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5197 u20 20),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2247,Z5958,Z2247,Z2247⟩,⟨(R u124 Z3102 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R (R Z7189 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z927,(R (R Z4527 u42 42) u106 106),Z927,Z927⟩,⟨(R Z1630 u16 16),(R Z5352 u20 20),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2497 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3730,(R (R (R Z7410 u16 16) u80 80) u128 128),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),(R (R Z4806 u42 42) u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1848,Z5498,Z1848,Z1848⟩,⟨Z2626,Z6630,Z2626,Z2626⟩⟩,⟨⟨Z392,Z4006,Z7524,Z392⟩,⟨Z1347,Z4955,Z1347,Z1347⟩,⟨(R u39 Z2039 39),Z5657,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2921 113),(R Z6847 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z574,(R Z4276 u20 20),(R Z7781 u128 128),Z574⟩,⟨(R u124 Z1455 124),Z5222,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2297 45),Z6034,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3237,(R Z6974 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,(R Z7234 u88 88),(R u1 Z100 1)⟩,⟨Z971,Z4620,Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5389 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6398 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,Z3795,(R (R (R Z7432 u16 16) u80 80) u88 88),Z285⟩,⟨Z1172,(R (R Z4831 u42 42) u106 106),Z1172,Z1172⟩,⟨Z1864,Z5531,Z1864,Z1864⟩,⟨(R u120 Z2673 120),(R Z6747 u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z459,(R Z4060 u20 20),Z7612,Z459⟩,⟨Z1369,Z4982,Z1369,Z1369⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u126 Z2990 126),(R Z6889 u88 88),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z611,Z4332,Z611,Z611⟩,⟨(R u93 Z1487 93),Z5246,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6098 u128 128),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3335,Z7004,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3408,(R (R Z7074 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z750 u13 13),(R (R Z4395 u42 42) u106 106),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5284,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2411 109),Z6194,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z163,Z3616,(R Z7291 u128 128),Z163⟩,⟨(R Z1038 u88 88),Z4750,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1813 u103 103),Z5437,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),(R Z6486 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z332,Z3861,(R (R Z7459 u16 16) u80 80),Z332⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z4883 u42 42) u106 106),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1957,Z5587,Z1957,Z1957⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z528,Z4195,Z7691,Z528⟩,⟨Z1408,Z5023,Z1408,Z1408⟩,⟨Z2222,Z5782,Z2222,Z2222⟩,⟨(R u124 Z3081 124),Z6922,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨Z35,Z3463,Z7150,Z35⟩,⟨Z883,Z4476,Z883,Z883⟩,⟨(R u93 Z1590 93),(R Z5329 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2472,(R (R Z6295 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z183,Z3675,Z7362,Z183⟩,⟨Z1106,(R Z4789 u20 20),Z1106,Z1106⟩,⟨Z1830,(R (R Z5466 u42 42) u106 106),Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z6574,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z363,Z3982,(R (R (R Z7485 u16 16) u80 80) u128 128),Z363⟩,⟨Z1321,(R Z4938 u20 20),Z1321,Z1321⟩,⟨(R u39 Z1996 39),(R (R Z5618 u42 42) u106 106),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2867 120),(R Z6820 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z557,Z4232,Z7748,Z557⟩,⟨(R u124 Z1443 124),(R Z5202 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2263 u42 42) u60 60),Z5974,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u126 Z3202 126),Z6946,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,(R (R Z7193 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z932,Z4536,Z932,Z932⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5363 u20 20),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2502 49),Z6350,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R (R Z7415 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1146,Z4814,Z1146,Z1146⟩,⟨Z1852,Z5511,Z1852,Z1852⟩,⟨(R (R Z2651 u20 20) u56 56),Z6658,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4011,Z7532,(R (R Z403 u80 80) u88 88)⟩,⟨Z1354,Z4961,Z1354,Z1354⟩,⟨Z2048,Z5666,Z2048,Z2048⟩,⟨(R u113 Z2934 113),(R Z6855 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z581,(R (R (R Z4288 u20 20) u42 42) u106 106),(R Z7793 u128 128),Z581⟩,⟨(R u124 Z1459 124),Z5226,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2306 45),Z6046,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6980 u88 88),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,Z7242,(R u1 Z104 1)⟩,⟨Z984,(R (R Z4655 u42 42) u106 106),Z984,Z984⟩,⟨(R Z1734 u42 42),(R Z5403 u20 20),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2521 113),Z6414,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3810,(R (R Z7437 u16 16) u80 80),(R Z294 u78 78)⟩,⟨Z1190,Z4840,Z1190,Z1190⟩,⟨Z1869,Z5536,Z1869,Z1869⟩,⟨(R u113 Z2713 113),(R Z6752 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4066,(R Z7643 u88 88),(R Z483 u42 42)⟩,⟨Z1380,Z4991,Z1380,Z1380⟩,⟨(R Z2133 u106 106),(R (R Z5718 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3026 124),Z6901,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z615,(R (R Z4343 u42 42) u106 106),Z615,Z615⟩,⟨(R u93 Z1493 93),(R (R Z5251 u42 42) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6114,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3351,Z7016,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R (R Z7078 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z772 u80 80),Z4419,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),Z5298,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),Z6218,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3620,(R (R Z7298 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z1042,Z4771,Z1042,Z1042⟩,⟨Z1818,Z5445,Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6506,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,Z3880,(R (R Z7464 u16 16) u80 80),Z347⟩,⟨(R u93 Z1281 93),(R Z4921 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨(R u126 Z2778 126),(R (R Z6785 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z541,Z4202,(R Z7711 u128 128),Z541⟩,⟨Z1412,(R (R Z5041 u42 42) u106 106),Z1412,Z1412⟩,⟨Z2235,Z5806,Z2235,Z2235⟩,⟨(R u124 Z3088 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z7175,(R u1 Z39 1)⟩,⟨(R Z907 u20 20),(R (R Z4488 u42 42) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1594 93),(R Z5334 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z6306 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z187,Z3683,(R (R Z7398 u16 16) u80 80),Z187⟩,⟨Z1114,(R Z4794 u20 20),Z1114,Z1114⟩,⟨Z1834,(R (R Z5474 u42 42) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6594,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,Z3990,Z7492,Z372⟩,⟨Z1328,(R Z4942 u20 20),Z1328,Z1328⟩,⟨(R u39 Z2002 39),(R (R Z5632 u42 42) u106 106),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6829,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z562,(R Z4256 u20 20),Z7757,Z562⟩,⟨Z1447,Z5209,Z1447,Z1447⟩,⟨(R (R Z2268 u42 42) u60 60),Z5990,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z6954,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,(R (R Z7198 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z957 u20 20),(R (R Z4562 u42 42) u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5368 u20 20),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2507 113),Z6366,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3759,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u14 Z256 14)⟩,⟨Z1152,(R (R Z4819 u42 42) u106 106),Z1152,Z1152⟩,⟨Z1856,Z5516,Z1856,Z1856⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6707 u128 128),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4022 u42 42) u106 106),Z7548,(R u1 Z408 1)⟩,⟨Z1358,Z4968,Z1358,Z1358⟩,⟨(R u120 Z2070 120),Z5674,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z2970 u42 42) u60 60),Z6867,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z593,Z4314,(R Z7802 u128 128),Z593⟩,⟨(R u29 Z1470 29),Z5234,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6062,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),Z6992,(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,Z7250,(R u65 Z118 65)⟩,⟨Z1017,(R (R Z4672 u42 42) u106 106),Z1017,Z1017⟩,⟨Z1750,Z5419,Z1750,Z1750⟩,⟨(R u49 Z2525 49),Z6434,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3816,(R (R Z7442 u16 16) u80 80),(R Z298 u78 78)⟩,⟨(R Z1196 u88 88),Z4849,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5544 u42 42) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6757,Z2734,Z2734⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4080,(R (R Z7651 u88 88) u128 128),(R (R Z507 u78 78) u106 106)⟩,⟨Z1389,Z4997,Z1389,Z1389⟩,⟨Z2197,(R (R Z5732 u42 42) u106 106),Z2197,Z2197⟩,⟨(R u124 Z3031 124),(R Z6905 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4366,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z5259,Z1500,Z1500⟩,⟨Z2382,Z6130,Z2382,Z2382⟩,⟨Z3357,Z7037,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,Z7060,(R u1 Z7 1)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4380,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5268,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6154,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3593,Z7257,(R u65 Z129 65)⟩,⟨Z1025,Z4736,Z1025,Z1025⟩,⟨(R Z1762 u106 106),Z5425,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2530 49),(R Z6458 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3843,(R (R Z7447 u16 16) u80 80),(R u39 Z310 39)⟩,⟨Z1203,Z4859,Z1203,Z1203⟩,⟨Z1937,Z5558,Z1937,Z1937⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6769,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z512,(R (R Z4096 u42 42) u106 106),(R Z7660 u88 88),Z512⟩,⟨Z1401,Z5006,Z1401,Z1401⟩,⟨Z2211,(R (R Z5754 u42 42) u106 106),Z2211,Z2211⟩,⟨Z3037,Z6910,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3452,(R Z7095 u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5316 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2456,Z6254,Z2456,Z2456⟩⟩,⟨⟨Z176,Z3639,(R (R Z7305 u16 16) u80 80),Z176⟩,⟨(R u93 Z1082 93),(R (R Z4777 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,Z5454,Z1823,Z1823⟩,⟨(R u49 Z2577 49),Z6546,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3885,(R (R (R Z7473 u16 16) u80 80) u128 128),(R Z352 u103 103)⟩,⟨(R u93 Z1299 93),Z4926,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1974,Z5602,Z1974,Z1974⟩,⟨(R u120 Z2815 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z546,Z4216,Z7738,Z546⟩,⟨Z1425,(R Z5194 u20 20),Z1425,Z1425⟩,⟨Z2240,Z5856,Z2240,Z2240⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6939 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z7182,(R u1 Z44 1)⟩,⟨Z923,Z4518,Z923,Z923⟩,⟨(R Z1627 u16 16),(R (R (R Z5345 u20 20) u42 42) u106 106),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2493 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z192,Z3721,(R (R Z7405 u16 16) u80 80),Z192⟩,⟨Z1121,Z4802,Z1121,Z1121⟩,⟨Z1845,(R (R Z5489 u42 42) u106 106),Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z6618,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,Z3995,(R (R Z7511 u88 88) u128 128),Z380⟩,⟨Z1341,Z4952,Z1341,Z1341⟩,⟨(R u39 Z2034 39),Z5646,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6840,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z568,(R Z4266 u20 20),Z7774,Z568⟩,⟨(R u124 Z1452 124),Z5216,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2287 124),Z6014,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3232,(R Z6970 u128 128),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,(R Z7228 u88 88),(R u1 Z91 1)⟩,⟨Z968,(R (R Z4594 u42 42) u106 106),Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5381 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3767,(R (R (R Z7428 u16 16) u80 80) u88 88),Z270⟩,⟨Z1165,Z4827,Z1165,Z1165⟩,⟨Z1861,(R (R Z5525 u42 42) u106 106),Z1861,Z1861⟩,⟨(R u120 Z2667 120),Z6729,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4048,(R Z7596 u128 128),(R u65 Z446 65)⟩,⟨Z1364,Z4979,Z1364,Z1364⟩,⟨(R u120 Z2075 120),(R (R Z5692 u42 42) u106 106),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z6882 u128 128),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z605,Z4328,(R Z7826 u128 128),Z605⟩,⟨(R u93 Z1484 93),(R (R Z5240 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6086,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R Z7000 u128 128),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3393,(R (R Z7071 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z4386,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5278 u42 42) u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6175 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z148,Z3613,Z7272,Z148⟩,⟨Z1035,Z4741,Z1035,Z1035⟩,⟨Z1789,Z5432,Z1789,Z1789⟩,⟨(R u113 Z2550 113),(R Z6470 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z328,Z3854,(R (R Z7454 u16 16) u80 80),Z328⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4869 u42 42) u106 106),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1946,Z5572,Z1946,Z1946⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6778 u128 128),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z522,(R Z4190 u20 20),(R (R Z7672 u88 88) u128 128),Z522⟩,⟨Z1405,Z5015,Z1405,Z1405⟩,⟨Z2217,(R (R Z5773 u42 42) u106 106),Z2217,Z2217⟩,⟨Z3044,(R Z6916 u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R Z7136 u128 128),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4466,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5322 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2460 u16 16),Z6270,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z180,Z3647,Z7354,Z180⟩,⟨Z1096,(R Z4785 u20 20),Z1096,Z1096⟩,⟨Z1827,Z5459,Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R Z6566 u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z357,Z3892,(R (R Z7481 u16 16) u80 80),Z357⟩,⟨Z1310,Z4932,Z1310,Z1310⟩,⟨(R u39 Z1983 39),(R (R Z5610 u42 42) u106 106),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2822 120),(R Z6817 u128 128),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z551,(R (R Z4227 u42 42) u106 106),Z7742,Z551⟩,⟨Z1440,(R Z5198 u20 20),Z1440,Z1440⟩,⟨Z2249,Z5962,Z2249,Z2249⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z6943 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z64 65)⟩,⟨Z929,(R (R Z4528 u42 42) u106 106),Z929,Z929⟩,⟨(R Z1631 u16 16),(R Z5354 u20 20),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2498 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3733,(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z218 u13 13)⟩,⟨(R Z1143 u88 88),Z4808,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1849,Z5502,Z1849,Z1849⟩,⟨Z2628,Z6638,Z2628,Z2628⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4007,Z7525,(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,Z4957,Z1348,Z1348⟩,⟨Z2041,Z5658,Z2041,Z2041⟩,⟨(R u113 Z2927 113),Z6848,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z575,(R Z4278 u20 20),Z7784,Z575⟩,⟨Z1456,Z5223,Z1456,Z1456⟩,⟨(R u45 Z2298 45),Z6038,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6975 u88 88),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3555,(R Z7236 u88 88),(R u1 Z101 1)⟩,⟨Z972,(R (R Z4650 u42 42) u106 106),Z972,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5397 u20 20) u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6402 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z3797,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z286⟩,⟨Z1173,Z4833,Z1173,Z1173⟩,⟨Z1865,Z5532,Z1865,Z1865⟩,⟨(R u124 Z2674 124),Z6748,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u14 Z465 14),Z4062,(R Z7617 u128 128),(R u14 Z465 14)⟩,⟨Z1370,(R (R Z4984 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u109 Z2121 109),Z5708,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z6891,Z2999,Z2999⟩⟩,⟨⟨(R Z612 u80 80),Z4334,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z5247,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6102,Z2329,Z2329⟩,⟨Z3337,(R Z7008 u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R (R Z7075 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z767,Z4402,Z767,Z767⟩,⟨Z1553,(R (R Z5292 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6198,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3617,(R (R Z7294 u16 16) u80 80),(R Z164 u20 20)⟩,⟨Z1039,(R Z4768 u20 20),Z1039,Z1039⟩,⟨(R Z1814 u103 103),Z5438,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),Z6494,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,Z3866,(R (R (R Z7460 u16 16) u80 80) u128 128),Z334⟩,⟨Z1254,(R (R Z4884 u42 42) u106 106),Z1254,Z1254⟩,⟨Z1962,Z5589,Z1962,Z1962⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z6782 u16 16) u80 80),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z531,Z4198,Z7697,Z531⟩,⟨Z1409,Z5028,Z1409,Z1409⟩,⟨Z2223,(R (R Z5796 u42 42) u106 106),Z2223,Z2223⟩,⟨(R u124 Z3082 124),(R Z6931 u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R Z7157 u128 128),(R u1 Z36 1)⟩,⟨(R Z904 u20 20),Z4480,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1591 93),(R Z5330 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u128 128),(R (R Z6298 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z184,Z3679,Z7364,Z184⟩,⟨Z1107,(R Z4790 u20 20),Z1107,Z1107⟩,⟨Z1831,Z5467,Z1831,Z1831⟩,⟨(R u49 Z2591 49),Z6578,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z365,Z3984,(R (R Z7486 u16 16) u80 80),Z365⟩,⟨Z1322,(R Z4939 u20 20),Z1322,Z1322⟩,⟨(R u39 Z1998 39),Z5619,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2869 120),(R Z6822 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z559,Z4250,Z7749,Z559⟩,⟨Z1444,(R Z5203 u20 20),Z1444,Z1444⟩,⟨(R Z2264 u42 42),Z5978,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u126 Z3203 126),Z6949,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R (R Z7194 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z933,Z4550,Z933,Z933⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5364 u20 20),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2503 49),(R Z6354 u88 88),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R (R Z7419 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z4815,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1853,Z5512,Z1853,Z1853⟩,⟨(R (R Z2652 u20 20) u60 60),Z6662,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4012,Z7533,(R (R Z404 u80 80) u88 88)⟩,⟨Z1355,Z4965,Z1355,Z1355⟩,⟨Z2067,Z5667,Z2067,Z2067⟩,⟨(R Z2942 u125 125),Z6857,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z585,(R Z4294 u20 20),Z7797,Z585⟩,⟨Z1460,(R (R Z5228 u42 42) u106 106),Z1460,Z1460⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6050,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3263 u125 125),Z6982,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,(R Z7247 u128 128),(R u65 Z115 65)⟩,⟨Z985,(R (R Z4656 u42 42) u106 106),Z985,Z985⟩,⟨Z1735,(R Z5407 u20 20),Z1735,Z1735⟩,⟨Z2522,Z6418,Z2522,Z2522⟩⟩,⟨⟨(R Z295 u78 78),Z3811,(R (R Z7438 u16 16) u80 80),(R Z295 u78 78)⟩,⟨Z1192,(R (R Z4842 u42 42) u106 106),Z1192,Z1192⟩,⟨Z1870,Z5537,Z1870,Z1870⟩,⟨(R u113 Z2719 113),Z6753,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z488,Z4070,(R Z7644 u88 88),Z488⟩,⟨Z1381,Z4993,Z1381,Z1381⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨(R u124 Z3028 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4344 u42 42) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1494 93),Z5252,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6118,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,Z7017,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R (R Z7080 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),Z4422,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1557 29),Z5302,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2433 u103 103),(R (R Z6235 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z172,Z3632,(R (R Z7300 u16 16) u80 80),Z172⟩,⟨(R u29 Z1044 29),Z4772,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,(R (R Z5447 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6518,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3881,(R (R Z7466 u16 16) u80 80),(R Z348 u103 103)⟩,⟨(R u93 Z1286 93),Z4922,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1970,Z5597,Z1970,Z1970⟩,⟨(R u126 Z2780 126),(R (R Z6786 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z542,Z4204,(R Z7717 u128 128),Z542⟩,⟨Z1413,Z5042,Z1413,Z1413⟩,⟨Z2236,Z5810,Z2236,Z2236⟩,⟨(R u124 Z3092 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7176 u88 88),(R u1 Z40 1)⟩,⟨Z908,Z4492,Z908,Z908⟩,⟨(R u93 Z1595 93),(R Z5335 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6310 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z188,Z3684,(R (R (R Z7399 u16 16) u80 80) u88 88),Z188⟩,⟨Z1116,(R Z4798 u20 20),Z1116,Z1116⟩,⟨Z1835,Z5475,Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R Z6599 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3991,Z7497,(R Z374 u16 16)⟩,⟨Z1329,(R Z4943 u20 20),Z1329,Z1329⟩,⟨(R u39 Z2003 39),(R (R Z5633 u42 42) u106 106),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6830,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z563,(R Z4258 u20 20),(R Z7758 u128 128),Z563⟩,⟨(R u124 Z1448 124),Z5210,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 Z2274 124),Z5994,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z6959 u88 88),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3540,(R (R Z7200 u16 16) u80 80),Z87⟩,⟨(R Z958 u20 20),(R (R Z4563 u42 42) u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1659,(R Z5373 u20 20),Z1659,Z1659⟩,⟨(R u113 Z2508 113),Z6374,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3761,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u14 Z261 14)⟩,⟨Z1154,Z4820,Z1154,Z1154⟩,⟨Z1857,Z5520,Z1857,Z1857⟩,⟨(R u120 Z2661 120),Z6714,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4023 u42 42) u106 106),(R Z7551 u128 128),(R u1 Z420 1)⟩,⟨Z1359,Z4970,Z1359,Z1359⟩,⟨Z2071,Z5675,Z2071,Z2071⟩,⟨(R (R (R Z2972 u42 42) u60 60) u62 62),(R Z6868 u128 128),(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R (R Z2972 u42 42) u60 60) u62 62)⟩⟩,⟨⟨Z594,Z4316,Z7805,Z594⟩,⟨(R u29 Z1474 29),Z5235,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6066,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,Z6993,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3582,Z7251,(R u65 Z125 65)⟩,⟨Z1018,Z4690,Z1018,Z1018⟩,⟨Z1751,Z5420,Z1751,Z1751⟩,⟨(R u49 Z2526 49),Z6438,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3817,(R (R (R Z7443 u16 16) u80 80) u128 128),(R Z299 u78 78)⟩,⟨(R Z1197 u88 88),Z4850,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1906 109),Z5546,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2755 u56 56) u62 62),Z6758,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4083,(R Z7652 u88 88),(R (R Z508 u78 78) u106 106)⟩,⟨Z1391,Z5001,Z1391,Z1391⟩,⟨Z2198,(R (R Z5733 u42 42) u106 106),Z2198,Z2198⟩,⟨(R u124 Z3032 124),Z6906,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4370,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5261 u42 42) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6134,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,(R (R Z7038 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,(R (R Z7068 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4382,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5270 u42 42) u106 106),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2394 45),Z6158,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3594,Z7258,(R u65 Z130 65)⟩,⟨Z1029,Z4737,Z1029,Z1029⟩,⟨(R Z1763 u106 106),Z5426,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2531 49),(R Z6459 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z317,Z3847,(R (R Z7451 u16 16) u80 80),Z317⟩,⟨Z1204,(R (R Z4861 u42 42) u106 106),Z1204,Z1204⟩,⟨Z1940,(R (R Z5566 u42 42) u106 106),Z1940,Z1940⟩,⟨(R u120 Z2763 120),Z6772,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z513,Z4100,(R Z7661 u88 88),Z513⟩,⟨Z1402,Z5007,Z1402,Z1402⟩,⟨Z2212,Z5760,Z2212,Z2212⟩,⟨Z3038,Z6911,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3454,(R Z7107 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4442 u42 42) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5317 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2457 u16 16),Z6258,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z177,Z3641,(R (R (R Z7306 u16 16) u80 80) u128 128),Z177⟩,⟨(R u93 Z1083 93),Z4779,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z5455,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6554,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z353,Z3886,(R (R Z7475 u16 16) u80 80),Z353⟩,⟨Z1304,Z4928,Z1304,Z1304⟩,⟨Z1975,Z5603,Z1975,Z1975⟩,⟨(R u120 Z2817 120),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z547,Z4218,Z7739,Z547⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5195 u20 20),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2241,Z5915,Z2241,Z2241⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6940 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R Z7187 u128 128),(R u1 Z45 1)⟩,⟨Z924,Z4520,Z924,Z924⟩,⟨Z1628,(R Z5347 u20 20),Z1628,Z1628⟩,⟨(R u49 Z2494 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z193,Z3726,(R (R Z7406 u16 16) u80 80),Z193⟩,⟨Z1127,Z4803,Z1127,Z1127⟩,⟨Z1846,(R (R Z5493 u42 42) u106 106),Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z6622,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z383,Z3996,Z7518,Z383⟩,⟨Z1342,Z4953,Z1342,Z1342⟩,⟨(R u39 Z2035 39),Z5654,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2893,Z6841,Z2893,Z2893⟩⟩,⟨⟨Z569,(R Z4270 u20 20),(R Z7775 u128 128),Z569⟩,⟨Z1453,Z5217,Z1453,Z1453⟩,⟨(R u124 Z2288 124),Z6022,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3234,(R Z6971 u88 88),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,(R Z7231 u88 88),(R u1 Z92 1)⟩,⟨Z969,(R (R Z4595 u42 42) u106 106),Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5383 u20 20) u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6390,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3793,(R (R (R Z7429 u16 16) u80 80) u88 88),Z276⟩,⟨Z1167,Z4828,Z1167,Z1167⟩,⟨Z1862,Z5526,Z1862,Z1862⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6730 u128 128),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4054,Z7597,(R u65 Z447 65)⟩,⟨Z1365,Z4980,Z1365,Z1365⟩,⟨(R u120 Z2076 120),Z5693,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z6886 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z606,Z4330,(R Z7829 u128 128),Z606⟩,⟨(R u93 Z1485 93),Z5241,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6090,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,Z7001,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3395,(R (R Z7072 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4388,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),Z5279,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z6182,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z159,Z3614,Z7273,Z159⟩,⟨(R Z1036 u88 88),Z4742,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1800,Z5434,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z6478 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z3856,(R (R Z7455 u16 16) u80 80),Z329⟩,⟨(R (R Z1224 u20 20) u56 56),Z4871,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1948,Z5576,Z1948,Z1948⟩,⟨(R u120 Z2772 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z524,(R Z4192 u20 20),Z7688,Z524⟩,⟨Z1406,Z5020,Z1406,Z1406⟩,⟨Z2219,Z5774,Z2219,Z2219⟩,⟨Z3051,(R (R Z6917 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,Z7137,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4468,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5326 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2461 u16 16),Z6278,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z181,Z3649,Z7356,Z181⟩,⟨Z1098,(R Z4786 u20 20),Z1098,Z1098⟩,⟨Z1828,Z5463,Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R Z6567 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z359,Z3975,(R (R (R Z7482 u16 16) u80 80) u128 128),Z359⟩,⟨Z1315,Z4936,Z1315,Z1315⟩,⟨(R u39 Z1984 39),Z5611,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2831,(R Z6818 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z555,(R (R Z4228 u42 42) u106 106),Z7746,Z555⟩,⟨Z1441,(R Z5199 u20 20),Z1441,Z1441⟩,⟨Z2251,Z5966,Z2251,Z2251⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z6944 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R (R Z7191 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z930,Z4532,Z930,Z930⟩,⟨(R Z1632 u16 16),(R Z5357 u20 20),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2499 49),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R (R Z7412 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),Z4812,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1850,Z5509,Z1850,Z1850⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6650 u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z401 u80 80),Z4008,Z7527,(R Z401 u80 80)⟩,⟨Z1350,(R (R Z4959 u42 42) u106 106),Z1350,Z1350⟩,⟨Z2043,Z5662,Z2043,Z2043⟩,⟨(R u113 Z2928 113),Z6849,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z579,(R Z4280 u20 20),Z7785,Z579⟩,⟨(R u124 Z1457 124),Z5224,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2299 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6976 u88 88),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,(R (R Z7237 u88 88) u128 128),(R u1 Z102 1)⟩,⟨Z979,(R (R Z4651 u42 42) u106 106),Z979,Z979⟩,⟨Z1712,(R (R (R Z5398 u20 20) u42 42) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6406,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z289,Z3799,(R (R Z7434 u16 16) u80 80),Z289⟩,⟨Z1186,Z4837,Z1186,Z1186⟩,⟨Z1867,Z5533,Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z471 14),Z4064,(R Z7635 u88 88),(R u14 Z471 14)⟩,⟨Z1374,Z4985,Z1374,Z1374⟩,⟨(R u109 Z2122 109),(R (R Z5710 u42 42) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨(R Z613 u80 80),Z4336,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1490 93),Z5248,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6106,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,Z7009,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R (R Z7076 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z768,Z4417,Z768,Z768⟩,⟨(R u29 Z1554 29),(R (R Z5293 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6202,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3618,(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z165 u20 20)⟩,⟨(R Z1040 u88 88),Z4769,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1815,Z5442,Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z6498,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3868,(R (R Z7461 u16 16) u80 80),Z340⟩,⟨(R u29 Z1255 29),(R (R Z4888 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,(R (R Z5591 u42 42) u106 106),Z1963,Z1963⟩,⟨(R u120 Z2776 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z536,Z4199,Z7699,Z536⟩,⟨Z1410,(R (R Z5036 u42 42) u106 106),Z1410,Z1410⟩,⟨Z2224,(R (R Z5797 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u124 Z3086 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R (R Z7173 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z905 u20 20),(R (R Z4486 u42 42) u106 106),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5331 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z185,Z3680,Z7371,Z185⟩,⟨Z1108,(R (R (R Z4792 u20 20) u42 42) u106 106),Z1108,Z1108⟩,⟨Z1832,Z5468,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6579,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,(R Z3986 u20 20),(R (R (R Z7487 u16 16) u80 80) u128 128),Z366⟩,⟨Z1323,(R Z4940 u20 20),Z1323,Z1323⟩,⟨(R u39 Z1999 39),Z5620,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2872 120),(R Z6823 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z560,Z4252,Z7750,Z560⟩,⟨Z1445,(R Z5207 u20 20),Z1445,Z1445⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z5982 u88 88),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z6950,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,(R (R Z7195 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z934,Z4555,Z934,Z934⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z5366 u20 20) u42 42) u106 106),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2505 49),Z6358,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3756,(R (R Z7421 u16 16) u80 80),Z247⟩,⟨Z1148,Z4816,Z1148,Z1148⟩,⟨Z1854,(R (R Z5514 u42 42) u106 106),Z1854,Z1854⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6666,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4013,(R Z7538 u128 128),(R (R Z405 u80 80) u88 88)⟩,⟨Z1356,Z4966,Z1356,Z1356⟩,⟨(R u120 Z2068 120),Z5671,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2946,(R Z6862 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z587 u16 16),(R Z4296 u20 20),Z7798,(R Z587 u16 16)⟩,⟨(R u29 Z1468 29),Z5229,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R Z6054 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3274,Z6983,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7248,(R u65 Z116 65)⟩,⟨Z986,(R (R Z4670 u42 42) u106 106),Z986,Z986⟩,⟨(R Z1736 u42 42),(R Z5411 u20 20),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2523 49),Z6422,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z296,Z3813,(R (R Z7439 u16 16) u80 80),Z296⟩,⟨Z1193,Z4844,Z1193,Z1193⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5541,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2720 113),Z6754,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,Z4072,(R Z7645 u88 88),Z499⟩,⟨Z1383,(R (R Z4995 u42 42) u106 106),Z1383,Z1383⟩,⟨Z2191,Z5720,Z2191,Z2191⟩,⟨(R u124 Z3029 124),Z6903,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4346,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1496 93),Z5253,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6122 u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3353,(R Z7021 u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,(R (R (R Z7081 u16 16) u80 80) u128 128),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z4424,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),Z5306,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6238,Z2435,Z2435⟩⟩,⟨⟨Z173,Z3633,(R (R Z7301 u16 16) u80 80),Z173⟩,⟨(R u93 Z1070 93),Z4773,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z5448,Z1820,Z1820⟩,⟨Z2574,Z6534,Z2574,Z2574⟩⟩,⟨⟨(R Z349 u103 103),Z3882,(R (R (R Z7467 u16 16) u80 80) u128 128),(R Z349 u103 103)⟩,⟨(R u93 Z1287 93),Z4923,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,Z5598,Z1971,Z1971⟩,⟨Z2787,(R (R Z6787 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z543,Z4207,Z7733,Z543⟩,⟨Z1414,Z5046,Z1414,Z1414⟩,⟨Z2237,(R (R Z5838 u42 42) u106 106),Z2237,Z2237⟩,⟨(R u124 Z3093 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7178,(R u1 Z41 1)⟩,⟨Z920,Z4510,Z920,Z920⟩,⟨Z1604,(R Z5339 u20 20),Z1604,Z1604⟩,⟨(R u49 Z2490 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z189,Z3688,(R (R Z7400 u16 16) u80 80),Z189⟩,⟨Z1117,Z4799,Z1117,Z1117⟩,⟨Z1836,Z5476,Z1836,Z1836⟩,⟨(R u113 Z2612 113),Z6602,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3992,(R Z7502 u88 88),(R Z375 u16 16)⟩,⟨Z1330,(R (R (R Z4945 u20 20) u42 42) u106 106),Z1330,Z1330⟩,⟨Z2030,(R (R Z5637 u42 42) u106 106),Z2030,Z2030⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6831,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z564,(R Z4260 u20 20),(R Z7765 u128 128),Z564⟩,⟨(R u124 Z1449 124),Z5211,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2276 124),Z5998,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z6961,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3542,(R (R (R Z7201 u16 16) u80 80) u128 128),Z88⟩,⟨(R Z959 u20 20),(R (R Z4564 u42 42) u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5375 u20 20) u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6375,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3762,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u14 Z262 14)⟩,⟨Z1155,Z4821,Z1155,Z1155⟩,⟨Z1858,Z5521,Z1858,Z1858⟩,⟨(R u124 Z2663 124),Z6715,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z429 u13 13),Z4028,Z7553,(R Z429 u13 13)⟩,⟨Z1360,(R (R Z4972 u42 42) u106 106),Z1360,Z1360⟩,⟨(R u120 Z2072 120),Z5679,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z6873 u128 128),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z595,Z4318,Z7806,Z595⟩,⟨(R u29 Z1476 29),Z5236,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z6070,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,Z6994,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,Z7253,(R u65 Z126 65)⟩,⟨Z1019,Z4692,Z1019,Z1019⟩,⟨(R Z1759 u106 106),Z5421,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2527 49),Z6442,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3818,(R (R Z7444 u16 16) u80 80),Z300⟩,⟨(R Z1198 u88 88),(R (R Z4852 u42 42) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5552 u42 42) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2757 u56 56),Z6762,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z509 u106 106),Z4088,(R Z7653 u88 88),(R Z509 u106 106)⟩,⟨Z1394,Z5002,Z1394,Z1394⟩,⟨Z2199,(R (R Z5737 u42 42) u106 106),Z2199,Z2199⟩,⟨(R u124 Z3033 124),Z6907,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4374,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),Z5262,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6138,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3366,(R Z7041 u88 88),Z3366,Z3366⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R (R Z7069 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z724,Z4383,Z724,Z724⟩,⟨(R u93 Z1527 93),Z5271,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6162,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z139,Z3595,Z7259,Z139⟩,⟨Z1030,Z4738,Z1030,Z1030⟩,⟨Z1765,Z5430,Z1765,Z1765⟩,⟨(R u49 Z2532 49),(R Z6462 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3850,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u39 Z320 39)⟩,⟨Z1209,Z4862,Z1209,Z1209⟩,⟨Z1941,(R (R Z5567 u42 42) u106 106),Z1941,Z1941⟩,⟨(R u120 Z2764 120),Z6773,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z518,Z4118,(R Z7667 u88 88),Z518⟩,⟨Z1403,Z5011,Z1403,Z1403⟩,⟨Z2214,(R (R Z5768 u42 42) u106 106),Z2214,Z2214⟩,⟨Z3042,Z6913,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3455,(R Z7109 u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4443 u42 42) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),(R (R (R Z5320 u20 20) u42 42) u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2458 u16 16),Z6262,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z178,Z3642,(R Z7308 u88 88),Z178⟩,⟨Z1091,Z4783,Z1091,Z1091⟩,⟨Z1825,(R (R Z5457 u42 42) u106 106),Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6558,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z3887,(R (R Z7477 u16 16) u80 80),Z354⟩,⟨Z1307,(R (R Z4930 u42 42) u106 106),Z1307,Z1307⟩,⟨Z1976,Z5607,Z1976,Z1976⟩,⟨(R u120 Z2818 120),(R Z6805 u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z548,Z4220,(R Z7740 u128 128),Z548⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5196 u20 20),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2242,Z5954,Z2242,Z2242⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z6941 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R (R Z7188 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z926,(R (R Z4526 u42 42) u106 106),Z926,Z926⟩,⟨(R Z1629 u16 16),(R Z5351 u20 20),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2496 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z194,Z3729,(R (R Z7409 u16 16) u80 80),Z194⟩,⟨Z1140,Z4804,Z1140,Z1140⟩,⟨Z1847,Z5494,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R Z6626 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z386,Z4000,Z7522,Z386⟩,⟨Z1344,Z4954,Z1344,Z1344⟩,⟨(R u39 Z2037 39),(R (R Z5656 u42 42) u106 106),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u49 Z2895 49),Z6842,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z573,(R Z4274 u20 20),Z7776,Z573⟩,⟨(R u124 Z1454 124),Z5221,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2290 u106 106),Z6030,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3235,(R Z6973 u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3550,(R Z7232 u88 88),(R u1 Z99 1)⟩,⟨Z970,(R (R Z4596 u42 42) u106 106),Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5384 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6394,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,Z3794,(R (R (R Z7430 u16 16) u80 80) u88 88),Z277⟩,⟨Z1169,Z4829,Z1169,Z1169⟩,⟨Z1863,Z5527,Z1863,Z1863⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z6733 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z455,Z4056,(R Z7604 u128 128),Z455⟩,⟨Z1368,Z4981,Z1368,Z1368⟩,⟨(R Z2078 u103 103),Z5697,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 Z2987 124),Z6887,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z607,Z4331,(R Z7831 u128 128),Z607⟩,⟨(R u93 Z1486 93),Z5242,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6094,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,Z7002,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3399,(R (R Z7073 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z4394 u42 42) u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5280,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2409 109),(R Z6186 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3615,(R Z7277 u128 128),(R Z162 u20 20)⟩,⟨(R Z1037 u88 88),(R (R Z4744 u42 42) u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1812 u103 103),(R (R Z5436 u42 42) u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),(R Z6482 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,Z3857,(R (R Z7457 u16 16) u80 80),Z331⟩,⟨(R (R Z1226 u20 20) u56 56),Z4875,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1953,Z5580,Z1953,Z1953⟩,⟨(R u120 Z2773 120),(R (R Z6780 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z525,Z4194,Z7689,Z525⟩,⟨Z1407,(R (R Z5022 u42 42) u106 106),Z1407,Z1407⟩,⟨Z2220,Z5778,Z2220,Z2220⟩,⟨(R u124 Z3080 124),(R Z6920 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z7145,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5328 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2466,(R (R Z6294 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z182,Z3672,(R Z7361 u128 128),Z182⟩,⟨Z1101,(R Z4788 u20 20),Z1101,Z1101⟩,⟨Z1829,Z5464,Z1829,Z1829⟩,⟨(R u49 Z2589 49),Z6570,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z360,Z3976,(R (R Z7484 u16 16) u80 80),Z360⟩,⟨Z1316,(R Z4937 u20 20),Z1316,Z1316⟩,⟨(R u39 Z1987 39),Z5612,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2839 u103 103),(R Z6819 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z556,Z4231,(R Z7747 u128 128),Z556⟩,⟨Z1442,(R (R (R Z5201 u20 20) u42 42) u106 106),Z1442,Z1442⟩,⟨Z2260,(R (R Z5970 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,(R (R Z7192 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z931,Z4534,Z931,Z931⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5358 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2500 49),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3738,(R (R Z7414 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),Z4813,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1851,Z5510,Z1851,Z1851⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6651 u128 128),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z402 u88 88),Z4010,(R Z7530 u128 128),(R Z402 u88 88)⟩,⟨Z1353,Z4960,Z1353,Z1353⟩,⟨Z2045,(R (R Z5665 u42 42) u106 106),Z2045,Z2045⟩,⟨(R u113 Z2933 113),Z6850,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z580,(R (R (R Z4286 u20 20) u42 42) u106 106),(R Z7786 u128 128),Z580⟩,⟨(R u124 Z1458 124),Z5225,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2300 45),(R (R Z6043 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6977 u88 88),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,Z7238,(R u1 Z103 1)⟩,⟨Z980,(R (R Z4652 u42 42) u106 106),Z980,Z980⟩,⟨(R Z1733 u42 42),(R (R (R Z5402 u20 20) u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2519 113),Z6410,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3800,(R (R Z7435 u16 16) u80 80),Z292⟩,⟨Z1187,Z4838,Z1187,Z1187⟩,⟨Z1868,(R (R Z5535 u42 42) u106 106),Z1868,Z1868⟩,⟨(R u113 Z2708 113),Z6751,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4065,(R Z7636 u88 88),(R u14 Z476 14)⟩,⟨Z1377,Z4990,Z1377,Z1377⟩,⟨(R u109 Z2128 109),Z5716,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3023 u60 60),Z6896,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4342 u42 42) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1491 93),Z5249,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6110 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3341,Z7013,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R (R Z7077 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),Z4418,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5297 u42 42) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6210,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3619,(R (R Z7296 u16 16) u80 80),(R Z166 u20 20)⟩,⟨(R Z1041 u88 88),Z4770,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1817 u103 103),Z5443,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),Z6502,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z3875,(R (R Z7462 u16 16) u80 80),Z343⟩,⟨Z1278,Z4897,Z1278,Z1278⟩,⟨Z1966,Z5592,Z1966,Z1966⟩,⟨(R u126 Z2777 126),(R (R Z6784 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z539,Z4200,Z7706,Z539⟩,⟨Z1411,(R (R Z5037 u42 42) u106 106),Z1411,Z1411⟩,⟨Z2233,(R (R Z5801 u42 42) u106 106),Z2233,Z2233⟩,⟨(R u124 Z3087 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,Z7174,(R u1 Z38 1)⟩,⟨(R Z906 u20 20),(R (R Z4487 u42 42) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1593 93),(R (R (R Z5333 u20 20) u42 42) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R (R Z6303 u16 16) u80 80) u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z186,Z3682,(R Z7382 u128 128),Z186⟩,⟨Z1111,(R Z4793 u20 20),Z1111,Z1111⟩,⟨Z1833,Z5472,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6586,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,(R Z3988 u20 20),(R (R (R Z7488 u16 16) u80 80) u128 128),Z369⟩,⟨Z1327,(R Z4941 u20 20),Z1327,Z1327⟩,⟨(R u39 Z2001 39),Z5624,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2878 120),(R (R Z6828 u88 88) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z561,(R Z4254 u20 20),(R Z7753 u128 128),Z561⟩,⟨(R u124 Z1446 124),Z5208,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2267 u60 60),Z5986,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z6951,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,(R (R Z7196 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z936,Z4556,Z936,Z936⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5367 u20 20),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2506 113),Z6362,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3758,(R (R (R Z7422 u16 16) u80 80) u128 128),(R u14 Z255 14)⟩,⟨Z1149,Z4817,Z1149,Z1149⟩,⟨Z1855,Z5515,Z1855,Z1855⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6694,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z406,Z4016,Z7546,Z406⟩,⟨Z1357,Z4967,Z1357,Z1357⟩,⟨Z2069,(R (R Z5673 u42 42) u106 106),Z2069,Z2069⟩,⟨(R (R (R Z2969 u42 42) u60 60) u62 62),Z6863,(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R (R Z2969 u42 42) u60 60) u62 62)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4310 u20 20),Z7799,(R Z588 u16 16)⟩,⟨(R u29 Z1469 29),Z5230,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6058,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),Z6987,(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z7249,(R u65 Z117 65)⟩,⟨Z988,(R (R Z4671 u42 42) u106 106),Z988,Z988⟩,⟨(R Z1737 u42 42),Z5418,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2524 49),Z6426,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3814,(R (R Z7441 u16 16) u80 80),(R Z297 u78 78)⟩,⟨(R Z1195 u88 88),Z4848,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5542,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2731 u125 125),Z6755,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z506 u78 78),Z4076,(R Z7646 u88 88),(R Z506 u78 78)⟩,⟨Z1388,Z4996,Z1388,Z1388⟩,⟨Z2194,Z5724,Z2194,Z2194⟩,⟨(R u124 Z3030 124),Z6904,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4350,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5257,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6126,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3355,(R Z7030 u128 128),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R Z7083 u88 88),(R u65 Z25 65)⟩,⟨Z776,Z4426,Z776,Z776⟩,⟨(R u29 Z1565 29),(R Z5313 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2449,Z6242,Z2449,Z2449⟩⟩,⟨⟨Z174,Z3635,(R (R Z7303 u16 16) u80 80),Z174⟩,⟨(R u93 Z1076 93),Z4774,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5449,Z1821,Z1821⟩,⟨Z2575,Z6538,Z2575,Z2575⟩⟩,⟨⟨(R Z350 u103 103),Z3883,(R (R Z7468 u16 16) u80 80),(R Z350 u103 103)⟩,⟨(R u93 Z1292 93),Z4924,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,Z5599,Z1972,Z1972⟩,⟨(R u39 Z2807 39),(R (R Z6788 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z544,Z4208,Z7734,Z544⟩,⟨Z1416,Z5050,Z1416,Z1416⟩,⟨Z2238,(R (R Z5842 u42 42) u106 106),Z2238,Z2238⟩,⟨(R u124 Z3094 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,Z7179,(R u1 Z42 1)⟩,⟨Z921,Z4515,Z921,Z921⟩,⟨Z1606,(R Z5342 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2491 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z190,Z3716,(R (R Z7402 u16 16) u80 80),Z190⟩,⟨Z1118,Z4800,Z1118,Z1118⟩,⟨Z1837,Z5480,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6606,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3993,(R Z7503 u88 88),(R Z377 u16 16)⟩,⟨Z1333,(R Z4946 u20 20),Z1333,Z1333⟩,⟨(R u39 Z2031 39),Z5638,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6833,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z565,(R Z4262 u20 20),Z7770,Z565⟩,⟨Z1450,Z5213,Z1450,Z1450⟩,⟨(R u124 Z2278 124),Z6002,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3211,Z6962,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,(R Z7203 u88 88),(R u1 Z89 1)⟩,⟨(R Z960 u20 20),Z4568,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5376 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6378,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z3763,(R (R (R Z7426 u16 16) u80 80) u88 88),Z263⟩,⟨Z1158,Z4825,Z1158,Z1158⟩,⟨Z1859,Z5522,Z1859,Z1859⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z6716 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4046,Z7562,(R u65 Z434 65)⟩,⟨Z1362,Z4973,Z1362,Z1362⟩,⟨(R u120 Z2073 120),(R (R Z5687 u42 42) u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 Z2976 124),(R Z6877 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z599,Z4322,(R Z7816 u128 128),Z599⟩,⟨(R u29 Z1477 29),Z5237,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6074,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,Z6995,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z7255,(R u65 Z127 65)⟩,⟨Z1023,Z4734,Z1023,Z1023⟩,⟨(R Z1760 u106 106),Z5422,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2528 49),(R Z6446 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z308,Z3823,(R (R Z7445 u16 16) u80 80),Z308⟩,⟨(R Z1199 u88 88),Z4854,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1924,Z5553,Z1924,Z1924⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z6763 u128 128),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4094 u42 42) u106 106),(R Z7654 u88 88),(R (R Z510 u78 78) u106 106)⟩,⟨Z1395,Z5003,Z1395,Z1395⟩,⟨Z2209,Z5742,Z2209,Z2209⟩,⟨(R u124 Z3034 124),Z6908,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4375,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5263,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2385 45),Z6142,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3373,(R (R Z7053 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39066 ok39066)
