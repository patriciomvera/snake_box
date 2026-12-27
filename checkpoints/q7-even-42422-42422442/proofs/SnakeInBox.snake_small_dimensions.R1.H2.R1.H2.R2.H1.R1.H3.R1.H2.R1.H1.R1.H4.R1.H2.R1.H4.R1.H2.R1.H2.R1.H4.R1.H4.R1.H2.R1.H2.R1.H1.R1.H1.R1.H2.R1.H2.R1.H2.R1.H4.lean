import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s37360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 8707502788712033533960) (lf 57349)) (node (lf 8486322024707295297670) (lf 13087719478) (lf 1107976775717486630) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 8265060166213724373022) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 1130494775062216712) (lf 7047258149) (lf 7047258149))) (node (node (lf 13356032135) (lf 3178841) (lf 9445777875628221857800) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 1135024766928781398) (lf 8781695115361749106744) (lf 91277957943850287122169870)) (node (lf 7449731147) (lf 139649520484396) (lf 7449731147) (lf 7449731147)) (node (lf 110016824881924623630630988) (lf 972862741193359374) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 711647915559436422) (lf 95668451541038) (lf 8781623034677966864398) (lf 711647915559436422)) (node (lf 93696104730989123407855638) (lf 1144009972528431150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 9298122882434240004148) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753663541484) (lf 1130538757407031332) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14563860617) (lf 954870333990141982) (lf 6789149506826970382372) (lf 14563860617)) (node (lf 1564735) (lf 8264952078723155656732) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 117661435084876) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634747998) (lf 1044942876092203076) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1597575) (lf 3244337) (lf 9002749773083725561864) (lf 1597575)) (node (lf 7046733833) (lf 1135017070347386952) (lf 9445777892120896274470) (lf 7046733833)) (node (lf 48933166948361) (lf 139648580960286) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 1130534357481406472) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3211625) (lf 747674507178983436) (lf 11476787339)) (node (lf 7583703087) (lf 16912449603) (lf 9076843027138708570180) (lf 7583703087)) (node (lf 7584096329) (lf 918829986730311726) (lf 7584096329) (lf 7584096329)) (node (lf 1957999) (lf 137998641790996) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1597584) (lf 747678905225494548) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 954875280852942924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549287205854937160) (lf 1008906378532208694) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 64328208916533) (lf 1130533259983028262) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1269899) (lf 918828892922937388) (lf 1071946878650023972) (lf 1269899)) (node (lf 17114325151) (lf 8855355975473992138780) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 1135023662652096590) (lf 6375989279) (lf 6375989279)) (node (lf 70927023743073) (lf 1062958374113345606) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 1044909887320358920) (lf 4630814725)) (node (lf 59926672416811) (lf 1135019264605519939) (lf 1098986069003108400) (lf 59926672416811)) (node (lf 1044953874296258756) (lf 9371765739143089799212) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577847527) (lf 828747552983023628) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 3195253) (lf 9445795892225754628108) (lf 95117487743109)) (node (lf 31339638464533) (lf 1144000076923781148) (lf 8707908156658962727000) (lf 31339638464533)) (node (lf 64327403610181) (lf 8265105211006091182126) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372026984762366017710) (lf 137998776008726) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12147990677) (lf 900827138327379996) (lf 9076897043945958047764) (lf 12147990677)) (node (lf 1564861) (lf 1080981567977685078) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 7822338331533634011208) (lf 680011) (lf 680011)) (node (lf 13798700558169410289718) (lf 138004279394352) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 999903581552459918) (lf 900827139535339566) (lf 9002893903664964468772) (lf 999903581552459918)) (node (lf 1728707) (lf 9371909845535072895004) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942040) (lf 9298122900026426048596) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227907) (lf 1153059507812696152) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 9076680864566774104072) (lf 4764803079)) (node (lf 130303739076749) (lf 139648916504654) (lf 1071986461069115440) (lf 130303739076749)) (node (lf 7315496973) (lf 11543363628) (lf 7315496973) (lf 7315496973)) (node (lf 131957033566408) (lf 1130538755796418572) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 25840603750411) (lf 3539325) (lf 9445471634152094990350) (lf 25840603750411)) (node (lf 134702322458773) (lf 900814493138354220) (lf 9445804952201567518828) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 900818886755680308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084186217) (lf 137999715532836) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 972859988790083606) (lf 14429642899)) (node (lf 1548349) (lf 7895981168451274506268) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 131954818023496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 972878684984377400) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 963869287243235380) (lf 9076843009546522525732) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 810734799580200990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 138553498501216) (lf 1876163) (lf 1876163)) (node (lf 3260685) (lf 1108015258960576620) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3440927) (lf 8707529810309797806088) (lf 90119)) (node (lf 7046750245) (lf 918844288233209928) (lf 8560118003799113007142) (lf 7046750245)) (node (lf 57729259987013) (lf 963857187447881758) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 1130504670667014152) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731907719) (lf 3342681) (lf 9445795890026731372552) (lf 9731907719)) (node (lf 131403384971431) (lf 15033172035) (lf 8560181070686570725444) (lf 131403384971431)) (node (lf 7449731087) (lf 7379517380278345973806) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091597) (lf 1062934733740933134) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 783713206178758790) (lf 109964250185800) (lf 9076870019049658892302) (lf 783713206178758790)) (node (lf 101717107957911) (lf 918834389206007862) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 131953475846196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913395) (lf 137999849750566) (lf 7986913395) (lf 7986913395))) (node (node (lf 14564139157) (lf 10940039198) (lf 8560036937906308562980) (lf 14564139157)) (node (lf 4228243487) (lf 7896026204447548293148) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 123158993305676) (lf 14832738461) (lf 14832738461)) (node (lf 115457101795695841518534718) (lf 1071964473856475204) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3424565) (lf 6789149491433807593480) (lf 1335443)) (node (lf 7046897673) (lf 112163272900684) (lf 9076897053841562697766) (lf 7046897673)) (node (lf 7047028745) (lf 8264925065921484406828) (lf 7047028745) (lf 7047028745)) (node (lf 7047274567) (lf 1130538755527983112) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 3342697) (lf 1098955282677366796) (lf 24740957888523)) (node (lf 3691421747) (lf 17047249022) (lf 9445795923012080205892) (lf 3691421747)) (node (lf 1513271053890732104) (lf 8855355985369596788782) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 69826438324271) (lf 1130522263658627092) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 139648916652158) (lf 1044916484390125588) (lf 1220629)) (node (lf 1515577) (lf 13691387980) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 116560447045686) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664461525) (lf 1107976778201088038) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 103914386137229) (lf 107213927071788) (lf 7231952429390097743908) (lf 103914386137229)) (node (lf 140750240579768) (lf 1008892084881047580) (lf 140750240579768) (lf 140750240579768)) (node (lf 15101321375) (lf 1135024762163740750) (lf 15101321375) (lf 15101321375)) (node (lf 141304358904033) (lf 1098987171132375110) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 1107960283043069960) (lf 13221568645)) (node (lf 33538393350157) (lf 116553870327875) (lf 1062958370958917680) (lf 33538393350157)) (node (lf 1044953874296258696) (lf 8855337969871575646252) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577781927) (lf 891797947766325260) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 3252619) (lf 9076473702282449567758) (lf 112711552868493)) (node (lf 93089501971846011145191444) (lf 819742003264143390) (lf 9076861052532334362712) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 8855446057362144362542) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144045712696983726) (lf 972862741730230294) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295670933) (lf 85767142006812) (lf 7231862349700968775702) (lf 14295670933)) (node (lf 2056381) (lf 1135030261064368224) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 963880277192065096) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 130852286480432) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 19328139292) (lf 107214061289518) (lf 8781541981979301953572) (lf 19328139292)) (node (lf 97926681115943860034904130) (lf 138548935098396) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589668568) (lf 138552693194836) (lf 140752589668568) (lf 140752589668568)) (node (lf 3350935) (lf 1130534363923857512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3211601) (lf 8707754990291166740488) (lf 2617434119)) (node (lf 1062944631225090188) (lf 1008922871206674499) (lf 1108016358136594480) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 116559775957036) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 738675560569667598) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448981879698046982) (lf 3441023) (lf 8781397854696597929998) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 1008900884195442732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 8855355988668131672116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584194609) (lf 891802896575283236) (lf 7584194609) (lf 7584194609))) (node (node (lf 12282159239) (lf 774706001822973982) (lf 8560172038198548529174) (lf 12282159239)) (node (lf 4094009373) (lf 7527055294175667142684) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 963882476215320652) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419772) (lf 1062950677531951160) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1026915284114751620) (lf 12080930868) (lf 9445795905419894161444) (lf 1026915284114751620)) (node (lf 1630279) (lf 9297969747952281223198) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 139654083887216) (lf 1892547) (lf 1892547)) (node (lf 3260687) (lf 1108016360619688046) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 6125057697579801018376) (lf 1106053)) (node (lf 3825524745) (lf 109964249645128) (lf 8560181054193896308774) (lf 3825524745)) (node (lf 4899528713) (lf 1134993975838097438) (lf 4899528713) (lf 4899528713)) (node (lf 16443580645) (lf 1130512367248523272) (lf 16443580645) (lf 16443580645))) (node (node (lf 110510650499205) (lf 3490139) (lf 6051207673089068548108) (lf 110510650499205)) (node (lf 855780147877691534) (lf 16107462768) (lf 9076689904751377694788) (lf 855780147877691534)) (node (lf 6510207053) (lf 100067235512366) (lf 6510207053) (lf 6510207053)) (node (lf 130307497500845) (lf 1130537656418992142) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724123619464) (lf 10939924558) (lf 6125057704176870785044) (lf 79724123619464)) (node (lf 101717107859607) (lf 1135007171320184886) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 9372080995515052818484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 1130511269750145062) (lf 16577880243) (lf 16577880243))) (node (node (lf 118759605059732) (lf 1134993975838007326) (lf 9076545771971115532324) (lf 118759605059732)) (node (lf 1564847) (lf 900805692616146972) (lf 1564847) (lf 1564847)) (node (lf 6510338135) (lf 9298239989218691383372) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099734106334) (lf 1107993268392067099) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 872488965) (lf 3408183) (lf 8560036922513145774088) (lf 872488965)) (node (lf 11745468587) (lf 1008918473160097859) (lf 1044936275599491120) (lf 11745468587)) (node (lf 110514274869385) (lf 7896017206044386557996) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 1130481581190922252) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121270128132100) (lf 3309933) (lf 7305793435686459179020) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 783712106733486108) (lf 8707908146763358076998) (lf 12148170899)) (node (lf 14430150867) (lf 963865983540903982) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332299202606) (lf 1130533258775068692) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182981059645083369476) (lf 878296495806578716) (lf 8560117993903508357140) (lf 10182981059645083369476)) (node (lf 1515703) (lf 117657408553038) (lf 1515703) (lf 1515703)) (node (lf 14564384969) (lf 117659958689846) (lf 14564384969) (lf 14564384969)) (node (lf 1103514964915290292) (lf 138001057775664) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990895282651873420) (lf 1008913530458210348) (lf 8707691955289546227748) (lf 990895282651873420)) (node (lf 17181409464) (lf 7896161312436369653788) (lf 17181409464) (lf 17181409464)) (node (lf 1843297) (lf 1144037459110920270) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 1153030366660919366) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 8560117987306438590472) (lf 11074183301)) (node (lf 90673421184014633310388236) (lf 131952334995534) (lf 1071975465952673840) (lf 90673421184014633310388236)) (node (lf 7181295691) (lf 8265060173910305767468) (lf 7181295691) (lf 7181295691)) (node (lf 13282160193960349040712) (lf 1044920335097200652) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552966797) (lf 3187075) (lf 6789140487533087719438) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 963857191340261406) (lf 9076861061328427384936) (lf 93091568025198314593222676)) (node (lf 134704738771155) (lf 131953073193006) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584211053) (lf 1071941933532561430) (lf 7584211053) (lf 7584211053))) (node (node (lf 1237015) (lf 963877533110681628) (lf 8707601875600417259542) (lf 1237015)) (node (lf 2056383) (lf 1144046256412147824) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1144024264971239496) (lf 1827019) (lf 1827019)) (node (lf 1112522164304265398) (lf 135250333057072) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 417827) (lf 13087653934) (lf 8560262117887677497380) (lf 417827)) (node (lf 97926681115943859833552900) (lf 7822194193255813709854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827427) (lf 131955757547606) (lf 827427) (lf 827427)) (node (lf 3178761) (lf 1130538761970434152) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 9445624753240890982408) (lf 10134560903)) (node (lf 1433647) (lf 14227767363) (lf 7305793459875714990136) (lf 1433647)) (node (lf 130306960629901) (lf 9371909854331165917228) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 137998239137806) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 89620667826204) (lf 1152999578522746894) (lf 87420906365067)) (node (lf 31339772796951) (lf 1144008873016803372) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 1008905279020580916) (lf 48934106488855) (lf 48934106488855)) (node (lf 8657969201) (lf 1044925283906158628) (lf 8657969201) (lf 8657969201))) (node (node (lf 118208171532435) (lf 878300893987373086) (lf 9002902903167637831702) (lf 118208171532435)) (node (lf 1548461) (lf 8855220867485170778140) (lf 1548461) (lf 1548461)) (node (lf 6241820701) (lf 1144026463994495052) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719085) (lf 1130537659237564472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691372583) (lf 900827140072210486) (lf 9445840941416167948324) (lf 3691372583)) (node (lf 98531217785703672605851654) (lf 100066161770526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 1130480481410842632) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 1153059509825962102) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 7305649318299359805448) (lf 1597573)) (node (lf 3288637449) (lf 13422362659) (lf 9002983976757023670310) (lf 3288637449)) (node (lf 5973286981) (lf 123155906297886) (lf 5973286981) (lf 5973286981)) (node (lf 15906676933) (lf 1130531058946473992) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3195235) (lf 7305649320498383061004) (lf 1138699)) (node (lf 1071961176664227982) (lf 1135039055815114819) (lf 9076770969544670511172) (lf 1071961176664227982)) (node (lf 7584096335) (lf 7822320302841473335342) (lf 7584096335) (lf 7584096335)) (node (lf 8855504637150434525356) (lf 1130493676355878932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 131951059927107) (lf 7305649324896429572116) (lf 1204243)) (node (lf 135801968418967) (lf 1008916277358231624) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 8265060179407863906358) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415253) (lf 1130522264866586662) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 253979) (lf 819749701120606252) (lf 891802890870849572) (lf 253979)) (node (lf 12819292319) (lf 918820091125661724) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 9372081008709192351820) (lf 6376054863) (lf 6376054863)) (node (lf 9408965512754617893054) (lf 972886381565771846) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 828737101985349640) (lf 1409392645)) (node (lf 15772016811) (lf 13691543628) (lf 891820483057057840) (lf 15772016811)) (node (lf 128107668906181) (lf 9297969755648862617644) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 747682759690207244) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 3285391) (lf 8560262104693537964044) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 85771571281948) (lf 9445777909713082318918) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 1135002771931119662) (lf 16309182611) (lf 16309182611)) (node (lf 132507192058031) (lf 738675561106538518) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 810737553593761820) (lf 8560262109091584475156) (lf 99516339626131)) (node (lf 516139) (lf 139647641436238) (lf 516139) (lf 516139)) (node (lf 15101272265) (lf 131953610063926) (lf 15101272265) (lf 15101272265)) (node (lf 69826975162455) (lf 138001997414448) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 86441664369572064459407374) (lf 1135014320024813612) (lf 7305793448880598712356) (lf 86441664369572064459407374)) (node (lf 680003) (lf 8265105201110486532124) (lf 680003) (lf 680003)) (node (lf 8657838169) (lf 17046683726) (lf 8657838169) (lf 8657838169)) (node (lf 3162371) (lf 1062968269717995608) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3260743) (lf 8560172030501967134728) (lf 1105927)) (node (lf 95119232770189) (lf 639043) (lf 1062977062656868400) (lf 95119232770189)) (node (lf 1679437) (lf 954857684640317484) (lf 1679437) (lf 1679437)) (node (lf 131957033582820) (lf 1071941932861472780) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 8560027918612425900046) (lf 7527046286980976582794)) (node (lf 103916265447589) (lf 1134993977180651550) (lf 9076897090125446414440) (lf 103916265447589)) (node (lf 119311307415701) (lf 8264961099116549947444) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913457) (lf 747687708499165220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777031044682629126) (lf 10469531676) (lf 9445471638550141501462) (lf 10256777031044682629126)) (node (lf 1400987) (lf 8264852999531353325596) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 8265105225299742343240) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 882806692436803640) (lf 1040507) (lf 1040507))) (node (node (lf 1466531) (lf 98966985883700) (lf 9445705833427346587684) (lf 1466531)) (node (lf 117111478853765) (lf 783713201815928862) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 9372081014206750490710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 1099008061853302892) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 8707908112678497615880) (lf 11208351879)) (node (lf 61026049777679) (lf 1144030862041055299) (lf 8560181064089500958776) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 9371954890327439704108) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 882783600545136654) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938927759) (lf 86871082819614) (lf 7969885230639977381902) (lf 96217938927759)) (node (lf 30239992635415) (lf 95667175931950) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 116560312827956) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419363561) (lf 1071946881670430756) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659209) (lf 89620801503262) (lf 9076861016248450646038) (lf 10134659209)) (node (lf 12685058205) (lf 7527082315773431414812) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 116561923440716) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513899808129212) (lf 891820486613844036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 819750800901554310) (lf 1008906378532118582) (lf 1044926379994775590) (lf 819750800901554310)) (node (lf 1035945575462789314) (lf 7896107270340352737310) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 698140414741495816) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 6051171642093026263048) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 8781289765007005958152) (lf 90117)) (node (lf 3288653861) (lf 1135007169977540662) (lf 1153012772662280230) (lf 3288653861)) (node (lf 1646665) (lf 8855355976573503766558) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 85221278351368) (lf 7852630117) (lf 7852630117))) (node (node (lf 7305658333200028598407) (lf 3211609) (lf 8781713103371979554824) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 1144031966183538774) (lf 8781713129760258621496) (lf 91277957943850287122137102)) (node (lf 5302214671) (lf 9372080991117006307372) (lf 5302214671) (lf 5302214671)) (node (lf 110016382146554406048989228) (lf 1130522263255973902) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783705509597364358) (lf 107214061830190) (lf 9002983963562884136974) (lf 783705509597364358)) (node (lf 93696104703966975552176150) (lf 98965710815284) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164759) (lf 123157382692916) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753663541480) (lf 1153011674963247140) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14564139159) (lf 1008895937332641822) (lf 7231871364596804927524) (lf 14564139159)) (node (lf 4228309039) (lf 98966515908636) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 9298122895628379537484) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634747966) (lf 1130531062973005892) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1204363) (lf 3326257) (lf 9076536749378697986056) (lf 1204363)) (node (lf 3825606665) (lf 1144024269602144328) (lf 9076861025044543668262) (lf 3825606665)) (node (lf 57729259970569) (lf 7527055302971760164908) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1098963530357309448) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3228009) (lf 8560036924712169029644) (lf 13624270987)) (node (lf 7583703085) (lf 16913031292) (lf 9445777908613570691140) (lf 7583703085)) (node (lf 12396716473472877428808) (lf 7822338317239982850094) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 69826572574799) (lf 882790749048438804) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161207443) (lf 138549405024380) (lf 8560036929110215540756) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 963882480107700300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054346977352) (lf 1080963973643878454) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 13724936101522781798484) (lf 1071947981182058534) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1286173) (lf 918841537910636588) (lf 1098968476816900132) (lf 1286173)) (node (lf 17248542905) (lf 112160655638556) (lf 17248542905) (lf 17248542905)) (node (lf 8523603999) (lf 1008923970718318670) (lf 8523603999) (lf 8523603999)) (node (lf 70926889525345) (lf 1130533262130511942) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 1062924286098276360) (lf 9463472261)) (node (lf 59926403964941) (lf 1135019269370642508) (lf 1153029265336860720) (lf 59926403964941)) (node (lf 972888033719779464) (lf 7527172396562072010796) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911047) (lf 1130504670935449612) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 3309941) (lf 9076870017950147264524) (lf 112709673787525)) (node (lf 64325255864357) (lf 774706006990356510) (lf 8781695132953935151192) (lf 64325255864357)) (node (lf 48933972254741) (lf 8855401021365870575662) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 1130511268676403222) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295474325) (lf 918820090991370268) (lf 6125057705276382412822) (lf 14295474325)) (node (lf 1548467) (lf 14362476630) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 8855355999663247949896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421719) (lf 129752774836272) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8191210140077751713934) (lf 918829992434565166) (lf 7969885242734605287460) (lf 8191210140077751713934)) (node (lf 1613893) (lf 123155772080156) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 123159530176596) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260675) (lf 1062977065811017832) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3408207) (lf 9445615746041636225032) (lf 1543626759)) (node (lf 130304812884109) (lf 139646433083459) (lf 1099008059235991600) (lf 130304812884109)) (node (lf 59928551661581) (lf 1144008871808450604) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1153059502712422412) (lf 1925227) (lf 1925227))) (node (node (lf 43432789794827) (lf 3359103) (lf 747675606690611214) (lf 43432789794827)) (node (lf 6936804533563976614036) (lf 918828891647868972) (lf 9076897092324469669996) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 8265042163909842763828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584194665) (lf 828752501791981604) (lf 7584194665) (lf 7584194665))) (node (node (lf 10671546503) (lf 1144000075715338268) (lf 1107967979624464406) (lf 10671546503)) (node (lf 4094074925) (lf 94568469331996) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 138551887888456) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1130522266074546232) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 1008905279020490804) (lf 9445777891021384646692) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8264952079822667284510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 139653010145376) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 1130538762238869612) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 7231799291609604079624) (lf 155655)) (node (lf 3825606695) (lf 109956397858851) (lf 8707691956389057855526) (lf 3825606695)) (node (lf 40136939708425) (lf 1008893184392675358) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 882790748243132424) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499207) (lf 3359067) (lf 9076897037348888281096) (lf 110510650499207)) (node (lf 131403384971407) (lf 15033983072) (lf 8707755023276515573828) (lf 131403384971407)) (node (lf 61028197523471) (lf 819750794927980590) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091565) (lf 1130533258372415502) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 79724190736521) (lf 112161125957708) (lf 9445804900524521013262) (lf 79724190736521)) (node (lf 135802102669491) (lf 100065222443062) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 9298239976024551850036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 828753601303609382) (lf 16577896691) (lf 16577896691))) (node (node (lf 14564139145) (lf 10603749406) (lf 8707610890496253411364) (lf 14564139145)) (node (lf 8523341871) (lf 8264961085922410414108) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 9298167931624653324364) (lf 16980353181) (lf 16980353181)) (node (lf 141304358953199) (lf 1130534361507938372) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597587) (lf 3473717) (lf 7231871349203642138632) (lf 1597587)) (node (lf 1400875) (lf 954875276826345539) (lf 9445831935316424818726) (lf 1400875)) (node (lf 57730333745161) (lf 8855220876281263800364) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 1153006725885853704) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3178861) (lf 7231952416195958210572) (lf 42334217805837)) (node (lf 3691405331) (lf 1144052852273938499) (lf 8560262136579375169606) (lf 3691405331)) (node (lf 1513271053890715720) (lf 112161863598126) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 69826438291503) (lf 1044920335634071572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190509587) (lf 139651064135806) (lf 1098959680723877908) (lf 46731190509587)) (node (lf 3825655861) (lf 1135019265948090444) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 9298113876334496874550) (lf 14564384981) (lf 14564384981)) (node (lf 1135041812513980628) (lf 1130538757541249062) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 846763051944411276) (lf 954857684640227372) (lf 7305739405685070168100) (lf 846763051944411276)) (node (lf 140750240579768) (lf 1080949679992717340) (lf 140750240579768) (lf 140750240579768)) (node (lf 17114587351) (lf 1144031961552699470) (lf 17114587351) (lf 17114587351)) (node (lf 17249067249) (lf 1130537660177088582) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 1152996279987863560) (lf 10000375941)) (node (lf 59926672416781) (lf 116561319460942) (lf 1107994367903711280) (lf 59926672416781)) (node (lf 1044953874296242312) (lf 109962706092076) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15503777959) (lf 1130512367516958732) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 3277175) (lf 9445408583757311688718) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 918821195066474526) (lf 9445795934007196483672) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 123156980039726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 1044920335768289302) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 107212853329948) (lf 7305649325995941199894) (lf 99516339626117)) (node (lf 1564851) (lf 1144037460319125600) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1008916274136858696) (lf 2056413) (lf 2056413)) (node (lf 1144050111280365782) (lf 138004682096688) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 303139) (lf 1080959579020197934) (lf 9002902910864219226148) (lf 303139)) (node (lf 97926090784102505085681668) (lf 139648446742556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589652184) (lf 139652204838996) (lf 140752589652184) (lf 140752589652184)) (node (lf 3449251) (lf 1099005862830047336) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 8781541966586139164680) (lf 4764917767)) (node (lf 1062952877763674252) (lf 1080980466318344259) (lf 1153052355081388080) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 8265105209906579554348) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 747682759824424974) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593097067773902854) (lf 3473791) (lf 972855590743572494) (lf 9961593097067773902854)) (node (lf 9002857884217955877012) (lf 1080958478233501740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 112162266251316) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8657969257) (lf 1130512369127571492) (lf 8657969257) (lf 8657969257))) (node (node (lf 14429642887) (lf 783715955963707422) (lf 7969885235038023893014) (lf 14429642887)) (node (lf 8389107757) (lf 783712102304301084) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 1008918473160114252) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658288700) (lf 1130533261190987832) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1026919682161262724) (lf 12080144436) (lf 9076870031144286797860) (lf 1026919682161262724)) (node (lf 47834058006599) (lf 9371756724247253647390) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 9372081028500401651824) (lf 1892515) (lf 1892515)) (node (lf 3326223) (lf 1130538762373087342) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 738665108900970504) (lf 1138821)) (node (lf 7046897703) (lf 954873085252239432) (lf 9076689888258703278118) (lf 7046897703)) (node (lf 57730333745223) (lf 8855392005370522796062) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 972862740790706184) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3318163) (lf 8559964867118130970636) (lf 13490004101)) (node (lf 1071961176664260774) (lf 16107044931) (lf 9445624786226239815748) (lf 1071961176664260774)) (node (lf 7583948877) (lf 9297978763947629002798) (lf 7583948877) (lf 7583948877)) (node (lf 139104127393965) (lf 1107970730014720014) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731948684) (lf 9664315459) (lf 738671705970737172) (lf 9731948684)) (node (lf 135802102669479) (lf 918844284810657864) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 8855337975369133785142) (lf 1777753) (lf 1777753)) (node (lf 16309182643) (lf 891803996086911014) (lf 16309182643) (lf 16309182643))) (node (node (lf 118759605059720) (lf 1135014319085289502) (lf 9445480653445977653284) (lf 118759605059720)) (node (lf 1564831) (lf 7896107269240841109532) (lf 1564831) (lf 1564831)) (node (lf 6510338127) (lf 9372026965513663807564) (lf 6510338127) (lf 6510338127)) (node (lf 9445881521099734106302) (lf 1130538759554515012) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 8707610875103090622472) (lf 1409359877)) (node (lf 11611234443) (lf 1008918479804039244) (lf 1062950674377408560) (lf 11611234443)) (node (lf 128107668906183) (lf 8264952087519248678956) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 1130484879725854732) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321394720907) (lf 3342701) (lf 8560172032700990390284) (lf 86321394720907)) (node (lf 16308936883) (lf 819740903752515612) (lf 8781695123058330501190) (lf 16308936883)) (node (lf 16309199059) (lf 1008901980485697582) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735787) (lf 1071941933398343700) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537312403) (lf 783715955829489692) (lf 7305793440084505690132) (lf 10537312403)) (node (lf 1515701) (lf 131951059927118) (lf 1515701) (lf 1515701)) (node (lf 123709622493385) (lf 9371909859828724056118) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041811574325428) (lf 107762541953072) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8117414155484147122316) (lf 1080958476085649452) (lf 8781478931584518651940) (lf 8117414155484147122316)) (node (lf 565315) (lf 116558702215196) (lf 565315) (lf 565315)) (node (lf 794719) (lf 16107044942) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 1153059506604736582) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 8707691939896383438856) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 131948912164931) (lf 1098997064119550000) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 8855355984270085161004) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 1130531059214909452) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 7231862345302922264590) (lf 6346382602072256233604)) (node (lf 101716973740197) (lf 1008893187614048286) (lf 9445795942803289505896) (lf 101716973740197)) (node (lf 134704470319301) (lf 138550143057966) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856946225) (lf 1130537656955863062) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 30238650327059) (lf 1080949679992627228) (lf 8781388851895389683734) (lf 30238650327059)) (node (lf 1466539) (lf 16912613500) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 7896161336625625464904) (lf 2056415) (lf 2056415)) (node (lf 1144050110474928310) (lf 138005219033136) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1351843) (lf 1144009973803499566) (lf 8781623046772594769956) (lf 1351843)) (node (lf 117111747322053) (lf 94568603549726) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 9372026971011221946454) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 1153059508886437992) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 8560262102494514708488) (lf 11208302727)) (node (lf 26941189316623) (lf 14228676692) (lf 8560172056890246201400) (lf 26941189316623)) (node (lf 1062970472097464516) (lf 8855446056262632734764) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930667) (lf 828747553117241358) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 96216999387275) (lf 85771571191836) (lf 8781478919489890746382) (lf 96216999387275)) (node (lf 31339772698647) (lf 819750799357165614) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1080962874132250676) (lf 65426915254295) (lf 65426915254295)) (node (lf 111225898279995991999184944) (lf 1130531060825522212) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 100615985488007) (lf 819741998096760862) (lf 8560262110191096102934) (lf 100615985488007)) (node (lf 1548445) (lf 95667980976156) (lf 1548445) (lf 1548445)) (node (lf 8389369933) (lf 7896161338824648720460) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 1153022670079524920) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811120685952352403462) (lf 918834384642531382) (lf 828753594659766310) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 9297978755151535980574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 698136016694919176) (lf 1990851) (lf 1990851)) (node (lf 3162391) (lf 6124949611188743929864) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 7969732104954111623176) (lf 1138823)) (node (lf 7046832165) (lf 13423108168) (lf 9445705834526858215462) (lf 7046832165)) (node (lf 7047028805) (lf 9371954882630858309662) (lf 7047028805) (lf 7047028805)) (node (lf 15906676901) (lf 1062934733338279944) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3309923) (lf 7969732107153134878732) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1135039060579942512) (lf 8707908145663846449220) (lf 8781505959233624260750)) (node (lf 6510190665) (lf 7896107279136445759534) (lf 6510190665) (lf 6510190665)) (node (lf 9298240007368015970476) (lf 747682760227078164) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1543675923) (lf 131954482741360) (lf 7969732111551181389844) (lf 1543675923)) (node (lf 135801968320663) (lf 1080973871396290632) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 112162400469046) (lf 53332287332425) (lf 53332287332425)) (node (lf 64329148440629) (lf 1044926383417786406) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1286299) (lf 819749694678155308) (lf 972867685371478052) (lf 1286299)) (node (lf 17114325175) (lf 7822338307344378200092) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 963886874261880910) (lf 8523604055) (lf 8523604055)) (node (lf 2105473) (lf 1130522267014070342) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 882780298319101960) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 13690830915) (lf 972885277557686320) (lf 8633859947400709554314)) (node (lf 119310502109321) (lf 9371756731943835041836) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 1130494775330652172) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 3309935) (lf 8707908114877520871436) (lf 112710479093899)) (node (lf 1482805) (lf 1080949682140479516) (lf 9076861042636729712710) (lf 1482805)) (node (lf 8929188018558074372242) (lf 1144009971320078382) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735727) (lf 1130493676490096662) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670547) (lf 810733699330375708) (lf 9003056024455457079316) (lf 117108525670547)) (node (lf 516123) (lf 1080980468466057300) (lf 516123) (lf 516123)) (node (lf 1008925627905638600) (lf 138550679928886) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975162423) (lf 118757658394672) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 855771350710796430) (lf 810743594935025710) (lf 7969876235535350530084) (lf 855771350710796430)) (node (lf 1614019) (lf 8855401011470265925660) (lf 1614019) (lf 1614019)) (node (lf 1056865) (lf 1144052852273938510) (lf 1056865) (lf 1056865)) (node (lf 3187075) (lf 1130533263338471512) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 8707745983091911983112) (lf 1006706695)) (node (lf 130303739125925) (lf 1597518) (lf 1071984262045827120) (lf 130303739125925)) (node (lf 5167996997) (lf 963864884029276204) (lf 5167996997) (lf 5167996997)) (node (lf 1080992019110461640) (lf 1130534357749841932) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7527046286980775231620) (lf 3441021) (lf 8781388847497343172622) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 1144001176435408926) (lf 9445831971600308535400) (lf 101716973625493)) (node (lf 134704738771093) (lf 100067638165556) (lf 134704738771093) (lf 134704738771093)) (node (lf 8657969263) (lf 1130494776941264932) (lf 8657969263) (lf 8657969263))) (node (node (lf 10256777044238822162438) (lf 13087506460) (lf 747680004737122326) (lf 10256777044238822162438)) (node (lf 2056363) (lf 86871887822876) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 117661166649416) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 1130511270958104632) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 98961281540148) (lf 8707908128071660404772) (lf 1351717)) (node (lf 125908377247941) (lf 8264925058224903012382) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 131956428636256) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 1130537662727225452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 8781695088973470040072) (lf 13355835527)) (node (lf 91276186993368266130636814) (lf 14362632278) (lf 8707755016679445807160) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 131952938975276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 1130511268139532302) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911371) (lf 107212988088350) (lf 8560181040999756775438) (lf 96217938911371)) (node (lf 65424633159703) (lf 1080959577745129518) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 9298113875234985246772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347177) (lf 1130534359360454692) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12416376981) (lf 86866653634590) (lf 9003083047152732979222) (lf 12416376981)) (node (lf 12684992669) (lf 810733700068573212) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 9298113888429124780108) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 1130512371275055172) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1035927981531652258) (lf 1080963977066709046) (lf 1062940778772693030) (lf 1035927981531652258)) (node (lf 963880284776317062) (lf 8265042151815214858270) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 738675560167014408) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 6124958618387998687240) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 7231790284410349322248) (lf 155653)) (node (lf 3825524773) (lf 1144014371850010678) (lf 7231952430489609371686) (lf 3825524773)) (node (lf 4899528773) (lf 112160789856286) (lf 4899528773) (lf 4899528773)) (node (lf 7315693637) (lf 137997836484616) (lf 7315693637) (lf 7315693637))) (node (node (lf 1122313) (lf 3227993) (lf 9003074032256896827400) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 15033172003) (lf 9076861034940148318264) (lf 91277957943849737030778894)) (node (lf 7449731143) (lf 8264952088618760306734) (lf 7449731143) (lf 7449731143)) (node (lf 132507057873069) (lf 1044920335231418382) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783713206245908618) (lf 107214598701110) (lf 8781695092272004923406) (lf 783713206245908618)) (node (lf 93696104730989123407757334) (lf 12080775220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 9298167918430513791028) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753663525096) (lf 1153059504323035172) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12416360585) (lf 1008893184392585246) (lf 7305658340891777351716) (lf 12416360585)) (node (lf 4228309023) (lf 9371756723147742019612) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 9371909871923351961676) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634616894) (lf 1062957274601717828) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1335435) (lf 3375413) (lf 9445471630853560107016) (lf 1335435)) (node (lf 7046897713) (lf 112161125417036) (lf 9076870032243798425638) (lf 7046897713)) (node (lf 7047159881) (lf 783720898397323308) (lf 7047159881) (lf 7047159881)) (node (lf 7449944167) (lf 1130537656016338952) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 891789696731316236) (lf 7453250302387237781643)) (node (lf 1369155862660497452) (lf 17046986878) (lf 9003074065242245660740) (lf 1369155862660497452)) (node (lf 1513262256589733960) (lf 7896125293534955274286) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 69826572574767) (lf 891797948303196180) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161436819) (lf 138548129792067) (lf 9002758786880050085908) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 1008918476381487180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054346960968) (lf 12214452278) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 13724904574675183108148) (lf 1130534359494672422) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1946329101) (lf 94568939372588) (lf 1107975676205858852) (lf 1946329101)) (node (lf 17248526521) (lf 954848888547295260) (lf 17248526521) (lf 17248526521)) (node (lf 15101321431) (lf 1080981565829988430) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002337) (lf 1071965573368102982) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 1071931485487235080) (lf 10000343173)) (node (lf 26941055082509) (lf 1144026466477916236) (lf 972886377069330480) (lf 26941055082509)) (node (lf 1044945627757707400) (lf 7822320301741961707564) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911015) (lf 882790748511567884) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 3162487) (lf 6051198666989325418510) (lf 95118293082253)) (node (lf 64325255864341) (lf 783713206245113886) (lf 9003056061838852423768) (lf 64325255864341)) (node (lf 64327403610133) (lf 117659421818926) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144046262788374702) (lf 891797948437413910) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12147925125) (lf 918841536836894748) (lf 738672805482364950) (lf 12147925125)) (node (lf 1548459) (lf 1080987065535823968) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 112163608428616) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 138004547862576) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6509813789) (lf 918841538044854318) (lf 8560181053094384680996) (lf 6509813789)) (node (lf 46734412161093) (lf 9371954881531346681884) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 9371954912317672259668) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293443) (lf 1130533264412213352) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 7969885227341442498568) (lf 2617368583)) (node (lf 846771849111306380) (lf 139651063988302) (lf 1108015258624950320) (lf 846771849111306380)) (node (lf 100344827939107644646129676) (lf 7896161321232462676012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 698140415144149006) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750407) (lf 3383707) (lf 7969741115451901263886) (lf 25840603750407)) (node (lf 9002857885867424759972) (lf 94567664304172) (lf 9076897093423981297774) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 109963242962996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8657969261) (lf 882795697320525860) (lf 8657969261) (lf 8657969261))) (node (node (lf 12282224791) (lf 1144021518205829148) (lf 1153003976569258006) (lf 12282224791)) (node (lf 4094074909) (lf 6715398554930970476572) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 139651399532616) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558125) (lf 1044936279022436408) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 810742502000967812) (lf 1080962877555081268) (lf 9003074047650059616292) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 8855247890182446678046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 9372081019704308629600) (lf 1925351) (lf 1925351)) (node (lf 3211535) (lf 1099009161364930670) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 7305586267904576503816) (lf 155659)) (node (lf 3288653833) (lf 109962102161480) (lf 8560172046994641551398) (lf 3288653833)) (node (lf 5973286983) (lf 1080950779504345118) (lf 5973286983) (lf 5973286983)) (node (lf 6778560549) (lf 1130511267736879112) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004103) (lf 3391835) (lf 9445831918823750402056) (lf 13490004103)) (node (lf 131404458746023) (lf 1135030259721961539) (lf 8781541999571487998020) (lf 131404458746023)) (node (lf 100949364644899552838074382) (lf 7896026214343152943150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 1071941932995690510) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724123619464) (lf 112159850332227) (lf 6051207677487115059220) (lf 79724123619464)) (node (lf 105015777091751) (lf 1008906381753581622) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 138550545711156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662515) (lf 1130504672680280102) (lf 16443662515) (lf 16443662515))) (node (node (lf 101165137297544) (lf 13087522846) (lf 8781397866791225835556) (lf 101165137297544)) (node (lf 8523341855) (lf 100066027552796) (lf 8523341855) (lf 8523341855)) (node (lf 9298167940976408625308) (lf 9371954907919625748556) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358887647) (lf 1098986071620747332) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 7305658325498614562824) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 954875284275494988) (lf 882806686598234160) (lf 3154485291)) (node (lf 119310502125765) (lf 7527082324569524437036) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986864231) (lf 1153059502443986952) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887652997285959254020) (lf 3195245) (lf 8560117989505461846028) (lf 9887652997285959254020)) (node (lf 7717969971) (lf 711654512695427100) (lf 8707836089169320017990) (lf 7717969971)) (node (lf 5839167571) (lf 9298077843139431333934) (lf 5839167571) (lf 5839167571)) (node (lf 69826438094895) (lf 1130531059751780372) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801187861) (lf 878288799225069596) (lf 1153002877057630228) (lf 46732801187861)) (node (lf 12416639157) (lf 1144026465202847820) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 8265105215404137693238) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 1153059504457252902) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 990878240020267148) (lf 963864889196724268) (lf 7969822192339821985828) (lf 990878240020267148)) (node (lf 17181425852) (lf 10469621788) (lf 17181425852) (lf 17181425852)) (node (lf 14967038111) (lf 1080987063388209230) (lf 14967038111) (lf 14967038111)) (node (lf 17249067233) (lf 1107994370387132486) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 7231952413996934955016) (lf 11074117765)) (node (lf 59926403915789) (lf 117653516173379) (lf 1153030364848504880) (lf 59926403915789)) (node (lf 1663051) (lf 918828887218683948) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 972862741059141644) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 3342711) (lf 6125057700878335901710) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 86871082909726) (lf 8781713156148537688168) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 9298167915131978907694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 1130531059885998102) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 954848888547205148) (lf 7969732112650693017622) (lf 117108525670533)) (node (lf 1564843) (lf 16107307120) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1080973869248528456) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365750) (lf 134150821412912) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 319523) (lf 11678277678) (lf 9076689887159191650340) (lf 319523)) (node (lf 97926681079912863791333380) (lf 6641602572536254922782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 9372081013107238862932) (lf 843877) (lf 843877)) (node (lf 3482023) (lf 1130537662458789992) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 9002902895471056437256) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 1080980471888609364) (lf 1108019656671526960) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 8855401020266358947884) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 1130494775464869902) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593105863866925062) (lf 3506559) (lf 1044913185855242254) (lf 9961593105863866925062)) (node (lf 9002857885867424645268) (lf 11543904300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 9298077846437966217268) (lf 1761367) (lf 1761367)) (node (lf 70926084153393) (lf 972867689868099620) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14429905047) (lf 878297595452440606) (lf 8560181045397803286550) (lf 14429905047)) (node (lf 8389107741) (lf 7895990175650529263644) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 1080976068271784012) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672121417788) (lf 1071957876786708536) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8412526040113556504708) (lf 13087703092) (lf 9076897052742051069988) (lf 8412526040113556504708)) (node (lf 98531217821735768226848834) (lf 7896026205547059920926) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990891) (lf 139654889193596) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 1153055655428358260) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 6789140484234552836104) (lf 1204357)) (node (lf 7046750217) (lf 963880282359513160) (lf 8560262118987189125158) (lf 7046750217)) (node (lf 48933166964745) (lf 116558836432926) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 1130522262853320712) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490069641) (lf 3514795) (lf 738667307924226060) (lf 13490069641)) (node (lf 1071952929991475342) (lf 16107724912) (lf 8560262135479863541828) (lf 1071952929991475342)) (node (lf 6510207049) (lf 7527172397661583638574) (lf 6510207049) (lf 6510207049)) (node (lf 9298240007368016167116) (lf 1130538755930636302) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731948680) (lf 13087408206) (lf 6789140490831622602772) (lf 9731948680)) (node (lf 135802102669463) (lf 109960827093064) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 109963377180726) (lf 53332287348821) (lf 53332287348821)) (node (lf 9224480056519836713138) (lf 1130512369261789222) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118759605043336) (lf 783720904101576748) (lf 828752495148138532) (lf 118759605043336)) (node (lf 2089151) (lf 8855337961075482624028) (lf 2089151) (lf 2089151)) (node (lf 8523620447) (lf 138552156323916) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099733975230) (lf 1153029267149291588) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483101701) (lf 3473719) (lf 9002758780282980319240) (lf 2483101701)) (node (lf 15772000427) (lf 1080976071694614604) (lf 1098979471933243440) (lf 15772000427)) (node (lf 119310502125705) (lf 8855247897879028072492) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 738675560435449868) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743115) (lf 3162479) (lf 8707754992490189996044) (lf 95117487743115)) (node (lf 12282388627) (lf 900805697045331996) (lf 9003056051943247773766) (lf 12282388627)) (node (lf 14295916691) (lf 1080959575597367342) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 1153006726691160084) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147925139) (lf 783712101566103580) (lf 8560172037099036901396) (lf 12147925139)) (node (lf 499755) (lf 1179726) (lf 499755) (lf 499755)) (node (lf 15101272277) (lf 123157516910646) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 138001863180336) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 1080971124496269356) (lf 9002839860469435924516) (lf 1302559)) (node (lf 581699) (lf 9298113862040845713436) (lf 581699) (lf 581699)) (node (lf 8657838169) (lf 1144046255204073550) (lf 8657838169) (lf 8657838169)) (node (lf 17248952545) (lf 1044953871208480856) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 7305793433487435923464) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 131954482479182) (lf 1108004263508508720) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 112161729380396) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1062934733606715404) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 7305649321597894688782) (lf 7526974222789667537028)) (node (lf 99517816152213) (lf 1080950781652107294) (lf 9076870068527682142312) (lf 99517816152213)) (node (lf 134705007239381) (lf 139649654702126) (lf 134705007239381) (lf 134705007239381)) (node (lf 70926084202601) (lf 1107970730551590934) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 47832447049751) (lf 1080971123422527516) (lf 9002749780780306956310) (lf 47832447049751)) (node (lf 1466523) (lf 17046831230) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 8855392028460266979400) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 140747891277872) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368227) (lf 819754099167117364) (lf 9002983975657512042532) (lf 1368227)) (node (lf 112713432342661) (lf 9297933719155262193694) (lf 112713432342661) (lf 112713432342661)) (node (lf 843811) (lf 138552827412566) (lf 843811) (lf 843811)) (node (lf 3227913) (lf 1071986464089030764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 8707836055084459556872) (lf 13355786375)) (node (lf 61026184060967) (lf 1135023662652096579) (lf 8707746009480191049784) (lf 61026184060967)) (node (lf 990904631520952460) (lf 123156845821996) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722712109) (lf 1130504671069667342) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 87420906365063) (lf 107212853870620) (lf 8781532962685419290638) (lf 87420906365063)) (node (lf 65424767508519) (lf 900815592649981998) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 12080234548) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 1062939682415673380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118208171532423) (lf 900827138461597726) (lf 9002983967960930648086) (lf 118208171532423)) (node (lf 2072765) (lf 6715425576528734748700) (lf 2072765) (lf 2072765)) (node (lf 6241755165) (lf 8265096220299510841420) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131196) (lf 1153059505665212472) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100617059360903) (lf 100060793167926) (lf 882796790993518630) (lf 100617059360903)) (node (lf 127008023060679) (lf 900806792127774750) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 1130481580922486792) (lf 1990819) (lf 1990819)) (node (lf 3211543) (lf 8559919828922833928200) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 8560027915313891016712) (lf 1204359)) (node (lf 3825508361) (lf 13422362691) (lf 8707908129171172032550) (lf 3825508361)) (node (lf 4899512329) (lf 131951999451166) (lf 4899512329) (lf 4899512329)) (node (lf 16443547845) (lf 1130533257969762312) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3342691) (lf 8560027917512914272268) (lf 9597722763)) (node (lf 3288719405) (lf 1144046257687216240) (lf 8781695121958818873412) (lf 3288719405)) (node (lf 7583932489) (lf 8265042160611307880494) (lf 7583932489) (lf 7583932489)) (node (lf 9298226494919463764140) (lf 1130494775867523092) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 1335440) (lf 8560027921910960783380) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 13422952520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565960) (lf 954863182198456374) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329300533) (lf 1130531060959739942) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1302683) (lf 900827139401121836) (lf 1044925280483147812) (lf 1302683)) (node (lf 12819226783) (lf 7896125283639350624284) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 1080980466318344270) (lf 6376054815) (lf 6376054815)) (node (lf 70927023841393) (lf 1044943975603830854) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 891787497708060680) (lf 4630618117)) (node (lf 1417261) (lf 13691805772) (lf 1044942872669356080) (lf 1417261)) (node (lf 128106595131529) (lf 8264961094718503436332) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 85221546786828) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 3457393) (lf 9076842996352382992396) (lf 112711552835723)) (node (lf 29140480991253) (lf 10470162460) (lf 9076870049835984470086) (lf 29140480991253)) (node (lf 1744981) (lf 8855392014166615818286) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 747682760361295894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283283) (lf 878300893853155356) (lf 9076861015148939018260) (lf 117110136283283)) (node (lf 417835) (lf 14228258900) (lf 417835) (lf 417835)) (node (lf 778333) (lf 139650191573046) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 138003205521456) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 999886538786652302) (lf 819750800632234030) (lf 8560172045895129923620) (lf 999886538786652302)) (node (lf 1630403) (lf 117658213859356) (lf 1630403) (lf 1630403)) (node (lf 141302345490649) (lf 8855401042256591503444) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195139) (lf 1130534362850115672) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 8781532959386884407304) (lf 1543577607)) (node (lf 130303739125901) (lf 138546787237955) (lf 1099005860212703280) (lf 130303739125901)) (node (lf 7315497029) (lf 1008900880974069804) (lf 7315497029) (lf 7315497029)) (node (lf 128108541542600) (lf 1130537656284774412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046286980976582788) (lf 3473789) (lf 9002749776382260445198) (lf 7527046286980976582788)) (node (lf 134702591025317) (lf 783720902826508332) (lf 9445840978799563292776) (lf 134702591025317)) (node (lf 134705007206597) (lf 9297978767246163886132) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926084202545) (lf 90170355744804) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671546515) (lf 1134996726765027356) (lf 9076545764274534137878) (lf 10671546515)) (node (lf 2056347) (lf 6420241642551826022428) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 8855446071655795523656) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 891813891691561016) (lf 2089211) (lf 2089211))) (node (node (lf 3557138469) (lf 954862087988478004) (lf 8781695104366632828964) (lf 3557138469)) (node (lf 117111747289221) (lf 95668115193886) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 9298240000213807661152) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 1108015258624950299) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 9003056017858387312648) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 14362001475) (lf 9002902921859335503928) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 9372026947921477763116) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722466349) (lf 891797947900542990) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 94567664214060) (lf 8707754993589701623822) (lf 96217938911367)) (node (lf 93694038668630720082395158) (lf 11678122030) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038389123694614) (lf 8265105214304626065460) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153054011731837160) (lf 1130537657895387172) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14563860629) (lf 107212987547678) (lf 9076870023447705403414) (lf 14563860629)) (node (lf 16980091053) (lf 7822230220953321111580) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 9371900864724097204300) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 972885282054144068) (lf 2089087) (lf 2089087))) (node (node (lf 1035923583015338118) (lf 12215148598) (lf 1071947978161651750) (lf 1035923583015338118)) (node (lf 1035937878814244998) (lf 109961766567966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 1130493675550572552) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 639585917098639368) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 7305577260705321746440) (lf 286725)) (node (lf 2617548809) (lf 918844280247222307) (lf 7305739406784581795878) (lf 2617548809)) (node (lf 48933166964805) (lf 9298077834343338311710) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 828747552714588168) (lf 7315693605) (lf 7315693605))) (node (node (lf 1188989884648439812) (lf 3277145) (lf 9076861008551869251592) (lf 1188989884648439812)) (node (lf 96218744414351) (lf 15033720928) (lf 7969885260326791331908) (lf 96218744414351)) (node (lf 5302181903) (lf 98967723868206) (lf 5302181903) (lf 5302181903)) (node (lf 132507057823917) (lf 1130531059349127182) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 783713206245908614) (lf 109960827043907) (lf 9076861011850404134926) (lf 783713206245908614)) (node (lf 101717107957927) (lf 1135006071808557108) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 9371954894725486215220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1990771) (lf 91269867372582) (lf 1990771) (lf 1990771))) (node (node (lf 14563844233) (lf 1080971123556745246) (lf 7969741127546529169444) (lf 14563844233)) (node (lf 8523341879) (lf 7822239228152575868956) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 8855446073854818779212) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186097745982) (lf 1130533261996294212) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1597579) (lf 3391797) (lf 747672308155727880) (lf 1597579)) (node (lf 7046832137) (lf 112155421147203) (lf 9445804913718660546598) (lf 7046832137)) (node (lf 5973286921) (lf 7895990184446622285868) (lf 5973286921) (lf 5973286921)) (node (lf 7986815079) (lf 1107970729612066824) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3309929) (lf 1044912086343614476) (lf 1155085)) (node (lf 1466419) (lf 17046683715) (lf 9076861041537218084932) (lf 1466419)) (node (lf 1513271052682756168) (lf 8265060175009817395246) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 62129856700463) (lf 1130512368053829652) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7748434236364146507923) (lf 138551552508028) (lf 891794094777827348) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1080976070419546188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 8855392018564662329398) (lf 123709622509781) (lf 123709622509781)) (node (lf 134706483601589) (lf 1130537658029604902) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 85837127663780156267462668) (lf 94563235029036) (lf 1153011673150652452) (lf 85837127663780156267462668)) (node (lf 12752224440) (lf 963856087936253980) (lf 12752224440) (lf 12752224440)) (node (lf 17114603743) (lf 14362001486) (lf 17114603743) (lf 17114603743)) (node (lf 17249067261) (lf 1130534361642156102) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 1098953083654111240) (lf 11074084997)) (node (lf 59926672416805) (lf 1144026463994478659) (lf 1044943972181000240) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 7896107278036934131756) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 1130511268005314572) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479126669) (lf 3211639) (lf 6051207674188580175886) (lf 112710479126669)) (node (lf 64324987297813) (lf 810734804009386014) (lf 9076843038133824847960) (lf 64324987297813)) (node (lf 64327135043605) (lf 9371909855430677545006) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788341934) (lf 1130512368188047382) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14295408773) (lf 89620667285532) (lf 6789140491931134230550) (lf 14295408773)) (node (lf 1548443) (lf 15033565280) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 9371864833728054919240) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 130849266073627) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 158336117096476) (lf 95668451000366) (lf 8707755005684329529380) (lf 158336117096476)) (node (lf 46734412128261) (lf 131951865233436) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589668572) (lf 131955623329876) (lf 140752589668572) (lf 140752589668572)) (node (lf 3318163) (lf 1071984265065775208) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 8560181037701221892104) (lf 4764852231)) (node (lf 1062952877763674276) (lf 963886881576763476) (lf 1153051255569743920) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 8855392013067104190508) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 1130485979371716622) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 3408255) (lf 8560036925811680657422) (lf 43433863667727)) (node (lf 9002857885867424759956) (lf 963864887921655852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 8265060178308352278580) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926084186161) (lf 1130511269615927332) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14429708439) (lf 774708756708950046) (lf 7305793441184017317910) (lf 14429708439)) (node (lf 8389107765) (lf 7379481341585722294300) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 9372081006510169096264) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672658419804) (lf 1130531062167699512) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1026919682631049378) (lf 1080971125033140276) (lf 9076861023945032040484) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 98966650126366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 138554572243056) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 1130537662861443182) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 8707538817509052563464) (lf 77978150488493595035746308)) (node (lf 7046832167) (lf 109956397858883) (lf 9002893904764476096550) (lf 7046832167)) (node (lf 7047028807) (lf 10603839518) (lf 7047028807) (lf 7047028807)) (node (lf 15906709733) (lf 891797947497889800) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731907717) (lf 3440987) (lf 6051171644292049518604) (lf 9731907717)) (node (lf 131403384938639) (lf 1144037459110920259) (lf 9002902928456405270596) (lf 131403384938639)) (node (lf 5302231113) (lf 8264961095818015064110) (lf 5302231113) (lf 5302231113)) (node (lf 139104127590605) (lf 1130534357884059662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79724123619464) (lf 112163273441356) (lf 9002686729286012026900) (lf 79724123619464)) (node (lf 135802505339063) (lf 12214992950) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 139650057355316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880275) (lf 882796796832153638) (lf 16577880275) (lf 16577880275))) (node (node (lf 118757323341960) (lf 1134996726899245086) (lf 9002758795676143108132) (lf 118757323341960)) (node (lf 1564855) (lf 7527172387765978988572) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 131955086458956) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 1130537660042870852) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1089541) (lf 3359031) (lf 7969741112153366380552) (lf 1089541)) (node (lf 7181033515) (lf 963882476215304259) (lf 972878680487821360) (lf 7181033515)) (node (lf 128106595147973) (lf 810742496161595436) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 698136016963354636) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797112474035109892) (lf 3244397) (lf 8707691942095406694412) (lf 9887797112474035109892)) (node (lf 12282405043) (lf 774704907478728732) (lf 8781623065464292442182) (lf 12282405043)) (node (lf 102158438002440724053245970) (lf 954858784151945262) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 110620845065368920025317422) (lf 1062934734143586324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182981046450943836164) (lf 774708756574732316) (lf 7305739396888977145876) (lf 10182981046450943836164)) (node (lf 12416639157) (lf 116557896908878) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 8855401025763917086774) (lf 15101272279) (lf 15101272279)) (node (lf 1135041812513849524) (lf 101165472088112) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 990895282651873428) (lf 1008900885470511148) (lf 8560118002699601379364) (lf 990895282651873428)) (node (lf 17181425848) (lf 1144000075715428380) (lf 17181425848) (lf 17181425848)) (node (lf 17114587295) (lf 15033172046) (lf 17114587295) (lf 17114587295)) (node (lf 141304224686305) (lf 1130538759688732742) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 7305739390291907379208) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 131948912164899) (lf 1044953867785797680) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 7896125292435443646508) (lf 5302231115) (lf 5302231115)) (node (lf 7584161865) (lf 1130522263121756172) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552835717) (lf 3449251) (lf 738668407435853838) (lf 112711552835717)) (node (lf 93091568025196665124454420) (lf 954849992085504030) (lf 9003074085033454960744) (lf 93091568025196665124454420)) (node (lf 119311307530437) (lf 9371954891426951331886) (lf 119311307530437) (lf 119311307530437)) (node (lf 70926084202605) (lf 1062934734277804054) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230220957683957892) (lf 954870333855924252) (lf 8560027923010472411158) (lf 7822230220957683957892)) (node (lf 1564827) (lf 1135039057157390448) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 13422411848) (lf 1827027) (lf 1827027)) (node (lf 1144050111280234678) (lf 138005084799024) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 352291) (lf 11677491246) (lf 9445624768634053771300) (lf 352291)) (node (lf 97926681115941660810297348) (lf 7527046288075924013086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 123159664394326) (lf 876645) (lf 876645)) (node (lf 3514795) (lf 1108013062084804712) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9076689871766028861448) (lf 9597689991)) (node (lf 1062952877763625100) (lf 14228414548) (lf 1153055653616320560) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 117659287601196) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 85221681004558) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593105864873598982) (lf 3539327) (lf 1071934784022118414) (lf 9961593105864873598982)) (node (lf 1499191) (lf 1135001673762045996) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 963869282075787316) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161841) (lf 1130522264732368932) (lf 7584161841) (lf 7584161841))) (node (node (lf 100615985488019) (lf 810737553727979550) (lf 8707754997987748134934) (lf 100615985488019)) (node (lf 1548469) (lf 8264925057125391384604) (lf 1548469) (lf 1548469)) (node (lf 8389369941) (lf 13690847308) (lf 8389369941) (lf 8389369941)) (node (lf 114852565098911132447113276) (lf 1130534360702631992) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368103) (lf 1135006073083625524) (lf 9445831934216913190948) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 8264961087021922041886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925315) (lf 698134917183275016) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 1153059509691744372) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 7231862342004387381256) (lf 1335429)) (node (lf 3825606693) (lf 963880284506996808) (lf 8781623047872106397734) (lf 3825606693)) (node (lf 57729259986953) (lf 117658348077086) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1044920334828765192) (lf 16443613413) (lf 16443613413))) (node (node (lf 900799099506311300) (lf 3162467) (lf 7231862344203410636812) (lf 900799099506311300)) (node (lf 1071961176664260750) (lf 1135039058432458864) (lf 8707836088069808390212) (lf 1071961176664260750)) (node (lf 7583948873) (lf 900815588220796974) (lf 7583948873) (lf 7583948873)) (node (lf 9298240007368016167084) (lf 738675560972320788) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731932296) (lf 117657408552995) (lf 7231862348601457147924) (lf 9731932296)) (node (lf 100617327796375) (lf 963880281084444744) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 7822338321638029361206) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007157) (lf 972868789379727398) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 810742501865848876) (lf 882795691481890852) (lf 237595)) (node (lf 12819292335) (lf 109961632350236) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 139651667968076) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099197104318) (lf 1153059506470518852) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 9445480638052814864392) (lf 4630585349)) (node (lf 11745452171) (lf 1080976073842098252) (lf 1153022668266995760) (lf 11745452171)) (node (lf 128106595147913) (lf 98967589650476) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 1130493675819008012) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787531) (lf 3244399) (lf 9076689873965052117004) (lf 112709673787531)) (node (lf 16308920467) (lf 918820095554846748) (lf 9076843028238220197958) (lf 16308920467)) (node (lf 14430134419) (lf 11677581358) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 1153059503249293332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408787) (lf 878297595318222876) (lf 8560181044298291658772) (lf 14295408787)) (node (lf 516147) (lf 138548129792078) (lf 516147) (lf 516147)) (node (lf 14564368585) (lf 9371954895824997842998) (lf 14564368585) (lf 14564368585)) (node (lf 69826975260727) (lf 108862053597232) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 2080563215) (lf 11544059948) (lf 9076626836764408348708) (lf 2080563215)) (node (lf 614467) (lf 9371900838335818137628) (lf 614467) (lf 614467)) (node (lf 794713) (lf 16912449614) (lf 794713) (lf 794713)) (node (lf 1157564759124345056) (lf 1130531064315183192) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7969876220142187741192) (lf 7231862348606289805445)) (node (lf 90673421238059478307602444) (lf 1335374) (lf 1153040260453302320) (lf 90673421238059478307602444)) (node (lf 1053954476615417994) (lf 9371864818334892130348) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110461640) (lf 1130533258238197772) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 7969732108252646506510) (lf 7527046280383705464964)) (node (lf 134702322573461) (lf 10604380190) (lf 9445804950002544263272) (lf 134702322573461)) (node (lf 134704738771141) (lf 819754093462863924) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211049) (lf 1153059503383511062) (lf 7584211049) (lf 7584211049))) (node (node (lf 10256632915856606773254) (lf 10940022812) (lf 9076536757075279380502) (lf 10256632915856606773254)) (node (lf 2056371) (lf 1144052853481914492) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 116561655005256) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 140754333728816) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 900827139937992756) (lf 9076770951952484466724) (lf 1400995)) (node (lf 125908377215173) (lf 9371720695450234617886) (lf 125908377215173) (lf 125908377215173)) (node (lf 942187) (lf 139652339056726) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 1130534364192292972) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 9445705818034183798792) (lf 10134610055)) (node (lf 61026184060943) (lf 1135023667417153620) (lf 7969885253729721565240) (lf 61026184060943)) (node (lf 1062962225558880396) (lf 9298167914032467279916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792478797) (lf 882790748645785614) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96216999387271) (lf 86871082557470) (lf 9076680867865308987406) (lf 96216999387271)) (node (lf 65424767508503) (lf 918829991159496750) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 1135006070466002996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419363565) (lf 1130533259848810532) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026205551422750854) (lf 918821190502998046) (lf 9076843001849941131286) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 7379508363183486566428) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 8855392030659290234956) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 891820488761327684) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005875364007) (lf 954863182198366262) (lf 972868784883105830) (lf 127005875364007)) (node (lf 118210990497927) (lf 7822320294045380313118) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 698139315229851656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277079) (lf 8707493781512778776584) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 8707601867903835865096) (lf 1335431)) (node (lf 7046897701) (lf 13423370312) (lf 9003056034351061729318) (lf 7046897701)) (node (lf 57730333745221) (lf 138549069316126) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 1071941932593037320) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3178857) (lf 9002749775282748817420) (lf 11476770955)) (node (lf 62125695688749) (lf 16912769148) (lf 9003056050843736145988) (lf 62125695688749)) (node (lf 7584096333) (lf 109962840309806) (lf 7584096333) (lf 7584096333)) (node (lf 9298240007367613317292) (lf 85222083657748) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 1179715) (lf 8781388850795878055956) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 112159850348620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 963870381587415094) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329169461) (lf 1062940781927301158) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 918828887084204067) (lf 1062939679261065252) (lf 1269907)) (node (lf 17114325167) (lf 8265060165114212745244) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 14227767374) (lf 8523604047) (lf 8523604047)) (node (lf 70927023841377) (lf 1130531063107223622) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 972852292208689160) (lf 4630683653)) (node (lf 26941055131661) (lf 1135019267223158860) (lf 1062957271447273520) (lf 26941055131661)) (node (lf 128107668906121) (lf 100067101294636) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 137998104920076) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720901) (lf 3482023) (lf 9076861010750892507148) (lf 86321394720901)) (node (lf 64324987412517) (lf 1134992877669023772) (lf 9076897071433748742214) (lf 64324987412517)) (node (lf 46734814781461) (lf 116559910174766) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144046262788374758) (lf 85222217875478) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10537312389) (lf 900805692213452828) (lf 9076870022348193775636) (lf 10537312389)) (node (lf 94905178124558540946620442) (lf 1008923973939626070) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 918844280381472840) (lf 761883) (lf 761883)) (node (lf 13798732086116386390102) (lf 127553751547952) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 999903581552459926) (lf 900815593925050414) (lf 8781532974780047196196) (lf 999903581552459926)) (node (lf 1663171) (lf 9298122869240100470812) (lf 1663171) (lf 1663171)) (node (lf 141302345474265) (lf 117661971955796) (lf 141302345474265) (lf 141302345474265)) (node (lf 3219847) (lf 1130537661385048152) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 9002893888271801679880) (lf 2617319431)) (node (lf 130304812884133) (lf 138551552344142) (lf 1153049056546455600) (lf 130304812884133)) (node (lf 5167947789) (lf 1080958476085739564) (lf 5167947789) (lf 5167947789)) (node (lf 131957033582792) (lf 1107970729880502284) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1171471) (lf 3506557) (lf 9076536752677232869390) (lf 1171471)) (node (lf 134702591025301) (lf 819749699845537836) (lf 9076870070726705397868) (lf 134702591025301)) (node (lf 134704470204565) (lf 7527172400960118521908) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584210993) (lf 90168208261156) (lf 7584210993) (lf 7584210993))) (node (node (lf 12282159251) (lf 1134992876326379548) (lf 891795194289455126) (lf 12282159251)) (node (lf 9224227824150015983770) (lf 7527046286976412385308) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 123158724870216) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 1130512370469748792) (lf 2056435) (lf 2056435))) (node (node (lf 6778363941) (lf 954870335466537012) (lf 9003056033251550101540) (lf 6778363941)) (node (lf 8412670172896167502018) (lf 7379508364282998194206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 9372026976508780085344) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 1108015261108060268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 9076842994153359736840) (lf 13355901063)) (node (lf 91277957880799342247591950) (lf 14362894422) (lf 8707908139066776682552) (lf 91277957880799342247591950)) (node (lf 5302214727) (lf 138550008840236) (lf 5302214727) (lf 5302214727)) (node (lf 68726792233005) (lf 1130512367651176462) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6420178585566483398790) (lf 107213927612460) (lf 8560262105793049591822) (lf 6420178585566483398790)) (node (lf 93696104730989123407855654) (lf 1135002773273673774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 117659824472116) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507124990184) (lf 1107975678689460260) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12416376969) (lf 954849988058832926) (lf 747687701318516772) (lf 12416376969)) (node (lf 16980091037) (lf 7896017197248293535772) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 8855401037858544992332) (lf 15101304989) (lf 15101304989)) (node (lf 70927023792239) (lf 1130522266879852612) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1035927981061849222) (lf 12214362166) (lf 1098969576328527910) (lf 1035927981061849222)) (node (lf 8486466154191170060422) (lf 918821190637289502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 747682759421771784) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 8559928836122088685576) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p37360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231646888c4a8a31f4c043544f8c7a10bca26c6130cb9512e9de8086a893216c35788931175511e13a86aea88b0c4c0ff5443876600dc1e754418cce1b0aa1fc6f50c721b0aa1ac3bb286950f637a86c2a77b4ef442441a98352053aa1dc037275550d60299434a8731b2c32c54378c7e4e2aa1ac43907c950ce1da863309de0fcaa18c3a10b5e06faa17c0110042187426b83e4a85b4d3442a542b8e9e1d443209394a84f216ca138650a853154423954279126229aa12d3a5113d508e34b85ed0e554eae1d9860909820f3a287c3bd08624eaa286c50d0a9e143aa10c0530319507e040936ca83b14aca0dc4b10a155066385861d0bed505e26183cea82b187426b93ac8d8b0eec3624159876a0fcc0ac87f710b1504e31984f507e50c96323807507fd0c8e191834b06491d4e021810b0ea5504603181b702b1503e308865ca81b0e5497b47e791921f9aa05c50107fd0fe61de83f88fef22e43fb42ed80f60ff2174c2ed06860ba2a04c579280f16942e14877810221daa02c1670b5a142aa01c1430b0a1392463c4ff07f11cfe2ec873f1132234c463540183a601340f253ff8e3e2eca399c5790e5f14cc2e1469f8e66177c397469b8d3e177434d53fd91ba206645f8818a7f708b414053f98c4207b246bc28111ae236440e53f7813a034a9fac70b0e594fce385861d0e590c2e187830b06bd08061cc839d04014fc61cb831ca7bf1774360530785021d649834815a7be20529f7c09d02054fb604e80fe8ea7027406b474f8e9e179c3a953a7867e4e9c46a53df91b2239a98bc19d262e158209dc13b27bd4fae1c89360a7d3040c119809d04d9172e1dd85790af60f9a2e4c5cb0a8a17229f3c8ef10830cfc4228840a7cb0c049f1c8e91067233c41953e18c821e2c3a653df8b0a4bba0d8c19b03614f762d485c2a7b7027406a53d98342066c06a53d790aa230646988c0a7ab027408053d38f161afa9e8c1d7046600b29e7c391074d4f3600f85f6a79718dc1f8c3b507e14f261da806d07e54f1e0ea86450bed4f1621e8656a787191403981fca78309cc57c53bf899e4eb29dec8d30fa520864648820a7774e9443353b990a623443e853b7803a008c08053b58852103c70853b384620a429d8c48716294ebe26488db10e7233c43953ad877610ec9d5c04907c94ea631c8658a74f239441b43cd87660f321f6c3b507d94e964688852a74715342af84748ed31d5c3b447678eae1d9a9d0c6390cad4e7e1d985ff08360f329cec6c304620d7a06ec5af07421e5a06cc0d90026037244bc399112d4e6e2c083d308e94e663ae85ab0e921e529cbc36b0cfe1db20dfc19d037d4e562d3875d0f5a4e4e1ca8796a7231e746f147798b0e1de29c7c75b0eee1de438586170bed0ec60e980470c3e0b740f543af87620d041d747bf80a60f823dec00f0f7e1ef2200c07f077a14143238400a71b184c1ef538b83aa0c440ff53898642142c15784b1029d137626984dd0ac14e1e3088658a70b1c2c18a8750a707160423c47998eba1e6299fc3bb03a6015401648c3885e4dea005c00b00024cfa3f6c8d30fd922d646888b48f8f1f1c4614e8d9d1e3a342b053818c4201541f1537f9126213a99fc131267e14829bec70b0ea14dee31e93748fe3047c1af47c9911204bc3e487f0a6f300b4052c1a101494dde45288879172221a1fdc3bd07f54dd61de83fca6e7190c3258292a6db0ef49b653718cce1afa9b7c75d040219143248798a6db192c1fe536b8c9207fa9b4c1d504014d9e1bd81ae829b053409d802ca6cb04dc0a3802ca6c717b4396536184620a5a0d7c585035d4d7e2c084e2a6bb0ef4200535b877a192c200534983364d229acc1d50c9608029abc37307591f7e46487dea6ab0dd41d6534783364d1a9a9c84d0fdf22e43f748af919222ba9a8c57b08e94cfe99f87eca69f1d6c3bc534d91a6212243bc64b03fd219647288768f9b1f34432534b91b2205243fc89510fd1f2e3e5887aa673066c99c53498b124d1e1b981b0a68b161c23d534386e24c729a0c849267f234c44152f58b124bd299cc58b26711e4e3ae8792a67b212446988a0a67706740d08100a6730dfc0d8533783ba467299ac6670d2d4cce41488cf11b54cc611882928cc3176c3a6465f8cbe176c330532f8bce17b435f532d8bb6177435f532b8f9e237a994c6410e9922f63e688bca6230da4988532791c62352992c7590b3e1a8c3c0532386e20e9a97bc33325ed4c86193835305354c7e0eb81d906bd4c76118826aa63711542b053198eb60df4349877aa6171d5c98547fd91b21ff298bc123037d209e46c8826a62b0efc1e0856089f712b427d53138cf6094a988c5770cf61db2987c2af04620ddc1af530d86f20504977530b8aee1daa984c1490329225e0ce8165037d1b1e30886568d8b18741f241078d8a17943634105820a006c08347bb8f76225c2ec5307a6061e1a982c281260723ac40fc8bf103d206e472881aa603047401641c1833a070297fc4b109c94bf646c88d6900b239440252fb91da202e44a880a91c7239447152f9874e0d0c18f52f786de0e9a97ac19b01a20dec0d847cf8f9e2002979caed01562ca20d7c19b028606ba978c5ed0bca06740df816702ca1d42977c19b035d4bb62298472a5d74ba46c784911b654ba624c849f1add4b9e33783590ac1) (ReplayFast.packedGroup 6 0x2e4603883fb030253cc8f08b910b92353c98994f4a9f7527c32f4b9187f62e44a7d8487219e435c2db8d59041613bc866936b21bd53ee19490d5091247241d793138df2197a5c8c3291a9616dc8cd820b230e18fc0fe884f072205941d38bf506e607145c851e1a3c253e424390cf044a43628f0cd4925ce4daca7c9313044a474427791e0a6274c4c8cd54f9a33208948e254f7a3a208948cd54f5a6de435424491c8a9e7233c46c946929db53b4a78c40d29df466c1059186a9db46641059184a94352848c290d5223242648e480650136069401c8279091253b2a50d4df081a4dbc86b91872236426c8e9809b034a00e4a5054ed81da02bc3ee87e4a9d702cc01654e9a65e1d2aa4fc7b5075d506647392fd1089505e2d481c0a8272c54a0b848721ae4314a09908ea82f470c84c9119282716dc0d28b19156a4e5e2bf81aca6df121c24290da919f233c8e1840f23a14c4e27791a4a623153c27252e7a5ce46741059188a5cf084c112917e91cb19140fe48d991b2470c20291ba91b3106420691b891a7466437791c491a31fbc00748cf884a10348e248cb8c960ffa464c63d07fd22fe037937482b301ac0ac4201833a080245cc1d526dd22763b092e691370dac98948958da6527a449c3bb283122461da9412911f1d5c9cb476f8eae1dba0d3c197034d0f261d983c887970ecc1e543d187660f420dcc199037107ce0e681f287e70ed41f947838eb21e0a3c4c7590f111e163ac87848f031d643c048458eae4c423b5c7570ed50fbe1da83ee8edb1d5c3b647878eb21e1a421c41f282d200e4228802907b225441e48239086208a3f5c8430fd51f6642187d8895f224c25747c591261f1242dc89310b5218645f88609053233c414483b91b220ea3e1c8d90f8521b6472886c905f2394417488d9172232a407c8b9101d21ae464886a901b232440647dd91a61f723dcc8d10f71176644e85d89117226c2ec4543911e150a436c88b0a8520f64488542907722342a144af90da12ba19fc83b067d20e641e833e8f8720e419f400f8f86003a3e0c7c1001d1ee63dc800e8f8b1f1400754238ee2185ca1154e78bda1a5aa72c63700da121c1f85477833651daa71c64307f1522e033948aa813149ca044325877a0c92a2ac41528a90bb61de82eca7f3074c9fc53c383aa4f0a9e5c06d27951de63ad87788f7f0eec3df54e187224c8a9c9c75d27254e361dd938c824f067c09347158ebe1c5211dc1d704751e463ae87908f2b1d743ca47978eba1e5a0fec1d503f907ee0ea81fa88af0efc22b41ab833606aa0d6c19b035906ce0cd81b283db074c0f641eb83a607aa0f3c1d303cd07a60e981e883f307540fc43e187760f821f3c3bb07cd19be3b0866e8eef1d6c3bb47758eb61dd23b9c75b0ee50ffe1de83fe8573076415c44bb878212ea0f2c1d303c906f60ce81bc838706740e141bb833a06ea3bdc75b0ef54c2e1b6930a87c70eec1f143df87760f7a9b5c07d26d552a632394a8a86f01f4a1b539987364e6206ec75d01b94d660409358a7030eec9c053198b0e4c62a6fc06700da4332a6ec1a51579536e01685e903f953660ae802ca9af1f8c42354d58b9e1aba137c2ef290909a6134834504dd534e0948190a9a310c49ba54cf80ea4d72a66c6cd0ca1532e131835ea82f00fca0b54c980ea531e3219374a98b01d49b654c3886a0ef427f8324a8b3199c34a530f8c32516241fc397261d2006400833f112a20faa60c1b701d507fe03981d527861914144828d03fd52fe03994449023210c40854bd8f161d3a0ffc1ff29770c1c1af54b9834a02ba3fcc70909ea0bec3fc54b38c8252ca466c8570fce03ba3fcc15b0e8223343fc536b83aa0c6c9b5420183aa08040dd54b783aa0c4c32481faa88b0754a2248c78c8e231a438c8d910e1505e1d985ff282d52c61da94b0a96b02049ad43cf87660f3aa59c78b0e9552b60ea94aca96313c41f954afa83e0c8a43bc1d5062621da43dc54310f6233c44754ad862221daa55c07b26b951163249444a7a7199c9e9540b80fe502aa54c3bd00fe14141ff54a78b021392a52c63d07fb0ef403a83fc915b234c45654a38c12131c39254a1815e09e43ed80ed0fc723443f148b7919222daa4fc24b0c0a118ca32549d80460422a1ac6132869526e3d494998b4e171a006c00d02ad50d626c9434a92f18fc32e483791ca20dc19f5495872a1eac1d654938e161d2aa48c60f0cce1bd434c548f858a131c098548d85de055aa45c62f09160fc2a44c5ed0d85214e42988d111021482a43c3bd0c7a10dc1fe548583aa21da275cd5709cf139c2a384eaa9070dc413254818236130c0ad85210ff2210c444547f8c221be49d4547d807a046c26181a5025d0f961dd83e4a8f70fc4a3cc0ed0fce215aa3bc585035951d632c94738bba1b0aa38c63b0cb11ad632c85f704721ad414b546f836e2b5aa36c345052151ae1c7831d06860e9aa34c63f289b10f4a265467807e130c08d83cf02b6211c3f9c8d10fe551661dd804f28b1136e16f84db0e61212642484c311a6220c29254658cca1a0aa31c71106bd51863098442a8bf046c0ad540b8c7a0ef4219940aa8bb17a42f5802ca8b70c241af545988de0f8aa2bc46d08d21582a2ac0612865233642188cc9133234c44c85d8a8a71a9c6f4484f83aa07fa3e3c7c7109d)) (q (ReplayFast.packedGroup 6 0x2c0ca8490d5081a435c0c3818b282a51a486290d121ba0ba486682c505e653c49b78a0c960701d446488cb2a0243648668ab58316084c86848cf9962055464547e980e6025a3edc63b2925071e05783bb008655040e38187030a233ca9b861307ca0f8c09b87db011202dca7681d500591f6e5c89535036e233ca9c81bb037a55342d783990e9e1f6a192c0730c7e08020e3d541015e010c5c881c703165054192861307ca4efc29a87e8941b335c19187f98c7651323f4c6130fd251a402183e307761fe404480b70cba17ac0168979824e0d0c1a583a68ff306dc031953d037606f42d783990e9e1f6c8d59115236e46048da811b0c661fe23f4c2e9229655442438cf4864b071c0c5941505d25504a858325011201cca92840f090e2c0c88e4325838e50545c8954103160ba4a85952b036e0c940dd839d073207e497347db966a12542438b0d05ee4732192d531081e44648e582c517cd071eaa080af0776010c5c888cf2a6a06dc30983e507c6071ca789544838f16044678325038e02243dccacd0ba30e4c0dd41c78b02233c0218097016e071c01643258bd625e4a0793110379071e25a812709ca0d0c1a582b70562197c39687b1075903ae97391af2302083c8ca40af972242741928187038e02bc84790d3218a117c0d2811316262ad42c481ac815f2e4484e8325030e071caa087e9015e42642438a0c815f2e4484e8325030e071caa080eb07661fa4031809b007a117c50684872232552c08d80af0fb61f7c3dc884b0ba20f32506ca0d162a2844047808926f2282e0db8bf4901f131c6a040eb8fd2018c84b91172372026c08d8039036e0ed424380eb0fca282c3de47e9a122452c8a49549013600f422f848700ce02bc3ed87df274a212ca8a47e18b9a0f320e3c1c72a0e54cca8d41c7aa82234c03187e1080a121c84b9117013600e40d281b701d61f943f487dd101e02bc24d81c68fc3018c8dc90992a9600f422f809b036e02bc3ed87e10fc6203c0758495038d234e8a5840522910c9684e8b9111b2234c84790d3218e435c19290d500d613c48d990d911b22c5a8d9c03d0c5253f4a1683f29633155c23a48d391a654cc84e88d917222c648e1914d090e06dc6a48bf509ea06ec0de85af23ae0e643a74b1991a654cc84e88d9172246ccaae9547036e51f4aa28b1926261722a3ecd4b2a9a2fd28d9d091229645242db848708be352c69f911b8af611d484dc5510b85234eaa0909d11b22e44a6b80632136011446984872aba46ca469d1b9238a4264aa394f3007a53f4425886b11a612aa84dcb91213a2364aa094d700c651f48e191bb23a2426c88d83b5090e00f4a7e809b0236282ca8c547daaba46e48e29099223200f4a7e935328f9557624384f11a91556e03191b9213244648c283b3007a026c08d947d039a2342aacc4f109e64732a6bd091229a453c8a591490b6e121c22f803d29fa1294a60c86b109546ce8dd91d12136530401e94d729f92fee0db85b717f5236646c8075119246cc8dd841b23a12c5e86b8b91218e54cc86a84f102262c5aaabd0d500d613c4314955587e6216444395538b6e148a192d0c7064a437c2798d5aa6f306f42a79378aaa344348a382c522a95526aa49090aa9f0f8c1f0861d09c953dea7b91acaa9b16a40de554ba132069488c4b1982262c62aa4c1a52219530684d914d0136530284ed09d02262c7258ccb192762551e2db91c2aa8b122424391c8aa87137c362554180ea0feaa50cd5b02aa345284ec049213a184c1f294a1211e54cc86a840d21ae061c0c59415218a51dc17490d121ba06941628b82aa6701d446454a1aa66022403a8073294254fe0c5953f2a395286a99807300ea012484e861307c61164a5094f18c725132a50d4a1030a53c2a9fc48716694de60dd81bd06960d342a8812726f154f6566849515a553c6a9b94f12a3954ee2d781c2aa732b3424b84950912121c56a8ad323921be42e45537a35610348d65535a29a10348a5509d972254cc03a8073213a5422a99c0490226025aa98d1c523be447424382c517c154be22a80a4aa5b3ba47758560aa57453c207914aa13b233c0c5950b030e54941da840f00ce453c84e9189223a0bcc08d81b7013600e40e681570fee003a990c397264154a65f8832b17cd549e0db914e9607477c1628b02aa4b4714a85952384264612a90c1b7228d547e22f83ccaa2b0f34a09c5cd07e12e46a8f80712a2a23245c880450086504aa8fc0712a2a23245c8804903022362a8ed1852356082c8cc551ba1aa101486955198f72211aa7cd4f92355545e8e29185041e4662a8ad517172201240219515008a504e0c0808f282554560389514aa2f01c41fd551587f653d6a7a91c5083646e28d9c425083246f25c8c07117220feca8a818102fe46b486891ab0b6e10342438d4b0b924c4c8d9948b2a1f197c42b86cb2a1d545603883fb172206040bf8179119e46b486891af235644542db80670c52121c1f8885510ae4d344358843095212948d486e308b247848d85513aa064f2aa88c62907e1543e43584a8aa1b190c1ff550ba35e103c8d55509a1b2103c86a5507a1b2106c86955058c521bbc1f89503a77612a2a80d0d7084a43628eec6ef0dbe4772a7fc60f0cad53f622f939ea9eb103c20291bca9e7116422f84612372471c8f0c61907c5) (q (ReplayFast.packedGroup 6 0x1cc42781fd072e10f48dc809500e6100c18b914b040251ba18bceeb1dd205e418b9119098600fc2929311110a116422f845d101a42648e381c90346036412e94ca9ab302bc032864d11060254a7c94bf02fe47346ac914aa22b55648a540ef80c603ba888d111238a10fc8e15111886a10dc8e8451f8a3e0192869c45b10d942764218ab5a67a1942441c06500e64d6a28fc07326b64662032c065219a02bc28f90d7087e2ad486c47c9872a0eb2291c3930759147e03285b7015e433429190d529be433c28f820b21a11ee632094e88a47433c21b820f21b10566a608bde82af4cb49d440998c72183c37a865880cb02bc04a8065090e02640ab80eb02fe1ee48a14157890e10fc21e9187230616dc973409980ca019c24380af012a100ca72885710b21f9c43587f7110e02640c5817f030a055c21e81592336453413980ef836e03ba0acc4870806445c3dc852282af06140bf818b0c6e0fa40578403088245240ab8158813302bc075843f0132466c10591ac813302bc201806501d610f404c94e510ae1f9c03384870f9209cc10580ef2a4216dc0bc91d322291f260578095080616dc59891d309e2444c0bc91448133465c10591a880cb02bc04c8065087e10d40c594f88133100c8c2911d086e10c42db918923062124888818501d501960578093012a100c0e6806521a605fc0c2909d086e10f4aa391c3229644648dc955b0236130c01f83b30f924c4429281a308b2220c06a80990f7942768a49517223e42728a4d19b21bb083c8e850d381d610dca8e451f8c6e100c049817f030a431c86284f107e6215c42c886b0fee221ca2f851f05de0bec25e84c3098a437c86990dd087a18749be90d907ce190422c90db26de1b5c2515117a292445c278811b2821453e22e939ea23b461421a91869a97447421a8d4aa23b470c21891ba82b3453ca93911d09e2046c0ac452189861482988c52526820f2a252d3cb27761292973c067080602548e9911102f246dc8a151d3807e130c292888311024d349d29413079d473e26183caa2a300fc04d845f2971148e2db84a50a4612a422e8bfb0d96454431d91bf8c1e19628dbc4f1166146d624f8b4ca2b317e49d4515587360d7a46cd43309de23623b9c57d0ee544362fd86e3284d2e461a281b082af019428980af080602540bf81851722121caa29547229644640db81572ab22d0a0abc11b0c8244342928881110e1fcc452815705de52f49be91cf23961bac8a9c5fd0ca1443625e84c5239618749be870b065e1cc25c8c4030f72144c8a5910d29ca16dc42b885910d6221c25485230a4a1b5c3758bfb098a454c8ac8b9122a946ce2fd86e30ca1455e30c83e6a28f12249ae864323a5447e0578075080602540bf8185223e451c3dc914ea23f0194244935d0c8e190c88f915323d60bec2799480a28f100c2db87b9109244323dcc1b70f711f263e48524a13b02bc2188075012a05fc8a481b726ba1ee43218489237d21264248842a12f190c9ae50918af2138a6acc4f31685352e21d91b899c716dc2544ce187422fe62d781c097ef15ec2394bdf807a53f25c8c70b29652dde30483ce9153466c27991a48fd71fac4544b0d8092283630983e2941715442e343258c5618dc8e2430f8c761972057cb91015e0c3c0c3818b064a43148688a0b0112283458b8b0321b218fca0781fd109e0ba486e8397058a2f7ca7d83a719c60dcc0e28b769607434411290ce941b4344867820b2199282e0578b1c864b0c3c0c581872a8202bc5c88a0d161a121c581863f064a503c50582e92aa23382581c487160606dc2e88bf4961b452c88c91ab036e547431f8325281e0ba48e582c517bd28360c594f9090e2c340398a0d14162c5e0dd8399073a07e2586c18b01d5234e1b992ee861f550418790d51722431c86b84f111a602bc2db8d590b923524989936e919b00fc9d5430f91a655040578b91119a0c945868185297e0c3c2438b172aba475c0db84f517f12c5e5fd8d48961b2c342438a0b229a16dca7d8d4a961b452ca7d8b0c919b2e44057954111a642440c2830f090e019c58b955d230e466c0db94e504e6233258bc487229a450c2db950f29c90c3e8a59119162e06dc31d940f289a197427391cb2372177c263875117ee0c3c0dd5091a12253bc8d65091aa3a5574581d1472286082c8a248d3aa8202bc5c888d3218e4364aab90d691a7234caa080af17222c0ca5f8b17090e35245fd955d211f13d48eb4bfba29a13bc8ab4b17a296470caa39559036e3564aa68bf8961b2fec8e14b03941a53e4aae94f6941b451c8a782252289234eaa080af1722234c86390d9219a435c86a862b00da13c4aaa48d990b2221c29148d3aa8202bc5c8951711a655740e348d3a286453c1079144838f47448c3820f233502be0578b91038e23640c3818b2a8253d4a8d88d300c606dc58b8a0d00e618fc192884f281e0bbc6078487237244648e5811b007e0b14263815702621fb43fa4a0d91b2062c0c39541162e234ca8d81b729ea010c5818089161a2834469951b036e303c0de954d0a9e1514274853a961b503c2f485eb0c7218ecaa28323181e06f4aa6854f16192c5e8d5840523512c3660781bb06960d0409382e3005a02dc6b7849b19e20cac6904b03aa3654fc46c4a0d890e5472179c6f90cad071e5c881c7218e) (ReplayFast.packedGroup 6 0xddc41f447da5924aec46892d1082618a400691e724ca188430f92a725c611f401e93ab108e4e94057817f22f120fe275931d04d62344968800d23ce011c932883f069a0d4c03981f903fa0cbc19085e902be4f42468d2bb259210347ef8fe3001a479c4669223008e18540f5800f24ca2344883810b122e082c9424917a17e13ac1bb8063257600348f392c905b605fc89e81ab22f214340d284f1172523467ef8fe3001a479c46692230c2a018c95d92c924ca121c2db95130d961b7c32d863925bd233602380730fe91f0630a81e889d7018c95d800d23ce011c964926503ca07a431086150c3e4a9c9718407098211f416d84ea80c70254007400da4ca0034031843d1199018e964800f00c6003408581db04d2499485f8245122e1f04468491780de10c4a63937b24ca4b7c36f92d10dfe10946244063a4ca018c468c8d122f1018e883800d2592018c2db891715a64b445708b23081a4312591c5b7036e0544a3e4ae1890e4312569c00d220e018c96485b7122e06dc0a89265084a23f495d807528fa12248634917a4ca100c218843d25764b4447ec4872a091f060a892c925761434278840d188d00363e0917925924a9c9328203244601cc10d92d10c7e213c17781fd04e2085c94280410c1a076c0078419001a441c08590bf04d211dc122845f012a310a006d2c9083206dc006884711ee061489e400d80c61f8c3f9800c91f3153c2e147c191a24992007c7c1001d23de26183ce8f8301c49328fe31fbe23448f3804702fe4a14112820b0f81234610d8203042e4b4491194372509233610d92d088fb4a14179c22525a100e60388096801f003c85f804305e64aec03a803925a210dc04b403985e64aec03a803909da11f45fd4039a4ca00e441fc20f244500e617992bb00ea45e401c910700c6003c85f8043259223342018431254e0ecc2ff948505de519c41f913c919b0bcca6292ba85e700e496491791682441a01cc00f217e010c8bc92c924ca01bc04b840305e6488c03488d1257613c431b83f310aa216c9a688a704164a140c2913d040600e48f392d1076210f497188cd254d23469328437041e4b42179c06f001e42fc0218097013a4b2493281d511064b7c17992bb077a10c421b864b290a00b495392d10dfe07f41cb82b50db20c840c2913d024e130c25a8b3a85e701bc44192df001e42fc0218097080602748bc92c91fc63f7c03584f10c5e0fcc42a885b269a229c01c92d1087a1fd431f92a723ce07f43068041079a0a1c22c80d727b60dec13340ad8c720bca007d2c9001e441c056806f014e499404b8049008e4a9c8f38269048a106457040ad801e441c03780a724ca02b495d8431086e4a9c96884770dde117c59386ff041e220c91140ada59245e4007910708060fa403584f10a1a02b49688629007250941f940ad814e10f4953847708be2c8a01cc06f24ca0894107821b250a488c8f3888307624b7c97186d922a5003e00780df0ba1003e05691792592024c046883f227a046c01c800e907f49947f18fdf030a4a1410b82250416479c3e0d2d10fea488a007c08d0136018c05387c1227a06dc0d288f711f22ab4007939728ee1fdc5698acf0a2a50423fac63f0c2a213c0fe81eb107e07a23e0c06324ca061494281b711ee23e4112820b0f7a4b4491187f50c7e5234427412f8c4207aa056c0df014e02b489e8045030a4a142e883af0f3604bc178c371074e09261a6826a825f49948bc81b70f82479c06f8fdd1fc204bc124823f05e24bdc0f242f187020e441c78395158a2b2456d827705e24f9c3c147c181be029c0ed824504d204be2e88ac2815b499404d917900c6029c08d803929a6069409791e704d2072c12288fd015a1f7c3e0412fa2f2046c96480470762025c9718075098a4aec286812f076a13c448b88d0a1af18840f4509d8bfe427286ac04703c9431ea6392dea18b529495d508f80ea521a5fdd35b24452d060a8851307d2121c278850d16612cfe0a083790b124bba23ec20f24c911de23b854908f92c0e01f91ce95cf1a3437f48e5851e19149b44883851e23923f5cbfb09e2423a074c5ff156a2f7a057c06b2961019605780e900ca435c21f818b16064362032c0e90fd6431c05780951106435403280730806144c2db84f116622cfc9b785c90c8a07f442790cf051a0bbc86290d90df22d041518ae706e2434619883a6a18b13c40358629044a0fcc8688859030a1fdca2f90c48fd703a4057809511064354032818126d6435c86f84ef168519a612e86690fd5356601e845f1811352e12a881910713026253886910ce4d349d29514914b019ca45827728f1223637786d72341221632481fc8d6319443a0888d114908e611c85f681df03bc25345cf824e00b228fc1b709ea302226fd42707e10c5e26f83e681d302bc0748487012a2cd2100c5e50d2903be312886710d622d445186af0b9e1942074c0af0402352c888851f062e1bbc2ff806500e6100c44294bf239a189c328889f0fc61fcc45a80ef0c8a4f0c427827105de0c448a58063036e003600680e881df55148e482770d6203bc8a583111b4e1cf469248858c9a53e23f5c09f04750c5e0328073015e10d48a3864b086a1bbc2ff8073080608948d694ad297e45340fe91d704e2189c07787eb0ca108060328d59015e16dc44191c50c7e)))) (q (q (ReplayFast.packedGroup 6 0xa4ca87c079052d542e44c8854a5bf0dec96f5509896a049aa83c20723f152763d7949caa0b1a8c3c352df8afe4b7a5cac371163a2e541ca942d074e0eb497b83310f361e9c68a8d5f2a0a53bca7bc0c529ed54161158ce5070a0aa46b181990eae15a41b3883711aa1dac38f94ef035e355aa80c2fd036e09eaa7bc1ab04d6099409f94f6a9fb0994a7bc61b03d553c61b8942c972b2e546b254e9872a0dc4a59c7a7075952260a082e6972b0dc4a599489172a1b2c3be83af29e21edaa59d48929ee52cc199833106e20eb41a694e8a9f30dc4a0854f786e253c2a79c4b10a112e56a448371172a47241d683af069a0ccca7494f1963a53bc2c592dea9d353a46b142ffa7c60bfaa74d4e90f3e357aa74d4e929dd2e56a448b95296752241b894b329de2c7406281ab030a045a5cac7b1163635740e28b9529db031499c54b38f36358ca5994ed29df357c0e28b96a9db0dc41d3838f069a53a60d78d5f1a2a2c746728d570ad2031415483670e3e06ac132876b0252076c46d8829059d52ce1b88d5f163a07145cb81412965532e0f882fea96703140d55489a966532ca4494e906e247241d683af069a0ccc2e483290a6a2e5c68a8d6319ca355c166c577059953a61b8857d269e1a2c6b0548986e2532c8e4877d075e3454a088c9f0542172429781830e9e356ca509488a9cb169429785c4a99752cca6554d781120422a69d09b08f1532e3da87b30f36168c1c683711ac22e5c6b1836d0aee2c74a6583a729c20d3464f86a529a5532e58e87b31ac615dc1b687b51ac21e6c2d1838d06e20ca419883331a2a339415494cb193e08c46a786a329a71e1c47392fd0eda19c433c826b01923512a65c5a3071a1a9415081f10f0e23a44758833103e0bf40db8282a98b01e401654bd86be0ae4953c5df254d52ce8f380c5163952c60378108a93b1a2c9a7548d8d1a522e064826aa9131cf48b154878b52225aa40d3fd049d504e3ac873d0552504aa3ec37528214cf61ce933ca8f3191c1fc482d8f66379a166c2a906ce1c7c09682cd105a20a43e788db034e1dbc053867104d551be3568786a2fb1cf46e84b778d5a039c8be8b77221151a699982cca8cf0bac1a98266a85b0e543d683ac907b20f4476542590e61322a09d3e70f1150461c883aca7870e4414b44d189a215829dfc57f11a54ee639e8784a73f153c27053118b4a4c429c5c3630ada02ac9bcc12d034d4cf607c9416a6271eb41ca9356a623149c2e2530181f20a5a43fc87f11d94b9e32383fca5c7187c0f350ffa1fe06dc8b952df818a06c2968c265046a1a52964c05323c14aee30b872d254f17b434a528580a20792932c38d03721e140a887350641488e30a81e6a3cf15fc9a351d798be35b40558baaa3a715fc0d851cf80fe0fea8e4c38f06620eaa8ddd3b907e546b630a91a9808e07a28c1c4372a6545e603b9300a2a7027408b5087823e0ae2472c07911c92dde03b949d02ed2b86140881f10711fd603d94c68513131c5bb400d85121fd4441800d2445220e03c8882801b00345709086a29b20dc41282cc8353012c0d4814f263e53aa8a5c5ed0e6145261b983a6a28f179ca4451438066108447b511f809a07a25c9c621223d0a269328289244600341069086851b0144863428997264b44144800d210e49943fa828d0c2a4ea289ec01103d5441e38682b88353012c0d450df80fa4e2a170c0510c3e0b840f54fe390f213da7efc04f07c11fb6310805507cd0c1e1c792f685131b2c0069087220e49948a192d1228e4a143f68289051b08648f342899fc63f7c3fa8645109e0c1c0fe828d05120d7c30a82d906e2079a3f6d147250a50dc8bc90df001a421c02d801101024aec20884870432479c30a90c703d6021c89e82bb05ba1f4c3ea811b25c61fb44358131094e12f4263845907ce4a9a8a3c00d0446421a8a1c00d044e421a336c66d0475447e02a83e4a23b13643df511780a6550a888c15b09da4d7286fc00d210e00bc01a803323ce44f4863c615218b0b6c0f550bf80fe4dea7f0c60d07993f76306951e98930abc1904b238c262c0e21c865c907f18f4217940e8feb4b7c00690870fea2e4c968883f160642fc0268b2296072e4c968802f002200348439265041a088c10c9223250a479ca1b805500a245e4953913d00ba021c3e9934d001a421c5a08b032575311e31e84330cb92c0e9bd843308be2c0c964483f907e479c30a8403001a421c932820d292e488a41fc00d107e421a5c9c00d1726421a5fdc64b03f92e4e1139264968318bc0308031090a2cee17983f08feb003484387f51647479c41fc21924c91fd60069087107e4a143fa922315c30834932483f801a421c11192648feb4b7c932800d210e3f8c7ef822725a218543fa81eb00b2020403c82db2576441c89e84110066522c179d3b9010d003600682f303164a12179d26505e6082c91142f3a4ca20fc17948d190e6150a466c61f03d520fe9328fe31fbe233410b91e680c718fca07400d80c60032007c5450a1500360078075001a479c023883f03d6176c9ba483fa4ca003c41f88d125a12b4e32186fe922f0ddc98e48d1844a083c9429223065e521241fd08f001d13ae064847688fb0584093400f88fa4b2495d88d125a2104c00792650216441c03385b711f911f6275800d23ce011c85f847d03d6) (ReplayFast.packedGroup 6 0x3132ae2ce0b041a3c3c0fe863f044e3e02ae1c4ff0641536e0ea94daab5f570cad78e54ab8709141258ef4ab83570413b82731e4557062af85550a9a156c73595bf84ea3a32adbc1a1033a0422ad8c34706b209ac2af854d2b623d0c71e95b708f23b741268461134156de1a3835904d656d60cf81a12b6d56c6ada834706b209ac0cf81a12b62091c12595b71c6956c6ada834706b209ac2af854d2b6211ecad989a0ab6f07a40e985e1005926860cf81a11342268c01655b1868e0d6413595b1033e068499f95b72b7b56e421e95bbab76080c10c8dfeab773b641068dfaab7356e410d820f1db156e677882031e3556de0d0819f077600b42f1855f0a9a56e24d7c1c5135d56d61a3835904d656c40cf81a11e3e56d401681d32b6d56e623c83e2ab6b0d1c1ac826b2b623c7cada95b784063bd2adac5e103d156c62af819f0a9a06840ea802d0776178423d95b11caa56d40f48ef4ab6b0eec7c2824508be268aad8c54d0abe0eec23d95b10a9a157c1dd847b048e268cad9c46108ba3912ad8c5e12b62092c23089a2ab6307a471a55af848e38d2429c4ef10a650caad6c2dd03cd56ae1e083bd0a1156a630c861709c1569e0eb81d5052105d699c804b111d05c60b88175005956962ca8759032e15ac41d55a3896214a427155a1846e0a5aacfc3bb077e11caacdc5e70bb61cc2accc44b088618f49ae5597873205940dd487d8b5a059c0de47cd8f9a21f219ac5ad02ce06fa12bc39902e606ea128c257066a0942a50c52b2941564e20e841b21014a8e83184292545563e1bf8776a5f70e3497d554b8b16552a447c58b111d359e80f91db042a462a168d33305a10b3e2c58d6685330cf4167429585320d3414a5579828651da406c3791019094e14e822d04a555d63448472aa031ea4a16c6bb285953be3a49578a943050c271542d873e1e5a982c57f2619443e47487849acf05044474b95818e4ce250cc57d0b4e1e942e3488f86fe4bba3e2c0e70d5a0a02355c71f1aad09ee06381ac8393169429785c281cb2ff45ca81c901ca09ec1b9837506de35843da86ab066233946b18b970b9214d4297818903061a7c6ab94a1221d1aae5ca8bfd0392564c072427b972a2ff40e480e504f60cccac946a9872a1eb4ac042ab8afa55d213dcb9517fa072413d82aa855b1ab4982878885570394a1690d1172e35846258d6519ca34541b487b528221d6419582a92a02327a13dcb9517fa0724072857f25de564c0c48d6103bf1ed42e440e5ab1e53bc62590d12b2e03941d78329066635946af8d6319ca1e7cacc40e59ace43440cc879b2b360e041c88d5f038a35945cb8b1d143228746b18d15193e555c1b58569045a0a740f88d45111e19fc46a88dd11c6206c41b88192aee09ec15582ad049e094c35486ab01c2039401d81df0f89567632481faab3743441d392f7065233946af959986c607145cb8d631a2a06bc2b482a903ba355ca9a871f2ac5565ea4a8d60a9df312c6b094ef0f620ebc1998375282243442c5933925de561c05381290ce2339464f8d15102f0a7440b559591ca0452ac9d49f1ac1564625b8126ab1f0dcca774b1589322c52ac6c37321a1562e1ba87b3239156260c485c88393072458e558786ea4d3aac2c3750f660eb2ac1c5a50a5e142c2a385c2aadf168c1c6873d2add56061b78333075555fe03c81f8aafb08b40f8827caa7f54fc46d557b8d4a55daabcc16d064155de1c685a30f0d553641482caa9670e543d383aaa66f0cc49e752a58b564e4a842c2a3266d07265fe81c929de555c842514b872a52ca842cd5f16ef127c6a2480d828206aa0e4cbfd172a072440683750f66504464f880d06ea1ecca08857d23921b2cab685c9020e14bca508d5b0e9e34546a78d650e7a2dda406cc4b172e358c4068d450af655b46b2879d2aee2112406c4931a9d1efe1c892f6878f0da49c5871f10062384aa641c98b621b2c0d18373035e555c2bf91e703924bbc05980bf101a04cc0a087bf0faa35148428c4b0cfa1a6c1e350858f661ddc9a78a1b8c2e452c34c43c7943e286c6ab8d450d3e33946b1802d0e3e016404492a5210a0f1c043557791aa238ca958d4eaaeb1ecc9a755738ae61db2ab8c711210d55be0aa878925f74bec0dc556d8f5a5262ab5c2a927cd55a641b8813049d559e03e81f8902f0d8c154832b03ba0b2440b8256aacb186c0f3510f8e3e443aa80c22d053a07c441c4d678eb21d5c6b34839870a066419f88391066207ca8042bd857a069aab1d3330595526e2bd949aa62315e4988556185460774127833d0595557e1b983aa8de70824379555b83ce556630f861b0ef5555e0639348aaab08b414f8252aaa30aa40ee82caaa9b19fc2b9876eaa970dfc9a7554991c65412aa3c573111d55161bf81ae902f20a440b54698e3e51a2aa1c6710ef554fe43984cca7e307d49f847c58f8a222aa9ec6872a731a142fb5537811e045aa82c59f2a0943461c790d0aa6b0d9c38f876a972b2e545fe553386f603140d58133027e02249e894f6a93b0df4a4e55318af6170aa92c0c12a4954ae2d0838d2a09549e3528786aa4b02d401655218aa211e222dc86d10e6116c264551f8c320f92a8ec0c9022d546e154946986ce51a43b5480990662022a4ec57d2939546630e83e2aa2f19140fd510f825a443aa8ac6bb073e)) (q (ReplayFast.packedGroup 6 0xeec1de8f331e6e11d422f8405141216d479d843f022e243a2dac3bb1e6617bc307854d0ab6144c2da86fb0d2a1dc47a684e1098228b22dac5130aaa15347aa85c10b6a28ca01dc03b1e760d1c1ac81d304ca17c40ea866f00c6183c71e855f0aaa0d3c2a6865b1e6611d422f86990df61bd47a482930f2e270c52286ad1449196e0e98edd068e066c1aa943508723a7c1f284d71e9a0bac16381a5127100ee3378c6500c6183c1a3834f1942380c01d8f37086e196c6a3c6fb075900ee2068ca11c0638f40e98edd007619bc6a3884726b63f74799535b98ca51326a3c1d51e0e01b431b81d31dba067c0ce93a5015e50cc1f98ebf1ea213b40bb8315040a3cba650c1d31dba07541038f0698cb067c0d0945c8e0f09e4783466f8cde3ccc63280631c7a4e8c22f87070c1e196479d85550a9a1bec7aa85c1104716d46c4470798ca208c337863d11663cdc221870698cb208c701866f1e6638f40318359069e4e8c22f841d18ca10cc79b80611a8e18e431f88b31e923c1c1498e6f090a09e46504d478c1e351c04c8f489a8f1214a1c8d5898cb208c701866f1e66018c20e8e3d08be4e8c3078b13022222cc32e4c318efe351a459c359069e06840ce86390c7e0a4c084482380c619bc4118f3b087e3ccc307819d188e3cdc20280e490473ccc0228e9f1c7a15342ad85130986138c9d1845f083235040488b208cdf018c30780550092014c76e8e030cde3a7a383ce03082239bc08893b08cdf15542ad821d040e3cbc7839445286e18fc4278f511d7e0bbc02e8b031e76142c279945f0fee2164a2a8f37085e2322031c359068e09acad8866f1e8638f43838f3300aa012476e8e0300c608841038f3f1e0e184c21c949680c7012470180531d3e3cec02a8edd049a066c2aa855b0442087410380631e7e3cbc7839445286e18fc7a8850b1d7e213c2798b6118ca04b41978c3080c7012470180551dba014c2a6855b07b2139411082071e7e018c78347078cde38f47a195b10c0a118c411824d1dba014474f80471c0600bc45984030846102c3838f3e91670f3442588510fbe1f6404380092971208e2a6855f078611ec3378e3d1e86118c1a3835904d63152383d37b1e6d19bead8834706b209ac2af854d0e0e3954459847b1f0a19bc70d80472b5e208c5af8fa108be10146214c4f833a0392411c707068e0d6413595b111663e143378e1b008e56bc2a6855f08f6395441194c716bf02444cfc45f15c5208e38395b10cde386c0238ef506b20d3c101821b1e3e3f0c31f81fd086e22fc14b466f8e0e0d1c1ac826b2b62005c00c866f0d6b089c7e1466f84323bd430a855f06b20d3c10682231e3e3da431f81fd104617dc33788830d6922ce02a80491dea227610c8e1a907f026c0584707868e0d6413595b10e0e20fc125855f0a9a2274458c47908c2267a44ec83f0496066c0248045113a3a8c0d2808f155d22762a6855f009211ec12588b2907f157c2a68def0092011c23d95af11611c1e5af87071846089c72886391ca256c400b8019068e0d64135834f041a08641118e391c6a20fc0fe86151139308e0d0819d02120a3c1068e3896bf11842af854d08f2092c042834706b209ac4cfc11715c522ce2318c54916356cc62a489d8bda1ad2411c3550ab65114ae24707ab62005c00c834706b209ac2af8555069e15341aa855b113a308c14988b30432089c111883f0e0e3be47e388231ed920fe1aa855b1c6a394472088238c2a18fca2295c88e0f15342af95b10aaa156c44e8359069e308c14988b30432089c111883f08f600bc00b8019068e09ac1258707116215542ad88231dca3d647bb8615295a51149ad8c470a15208e12586d3104522c60cd8ef11f0201442318b5f1d551c1e3838f810c0a2254231840b115722c49bf83cc8e0f18bc1da824b0cca18fc6278ee31eb21854302889508c617dc455899f0e0e1eea627c63f06aa156ca1b9445189e1854ae4c5f72b8b56b438a4c4f8aaa0fa42ad85111dca3ae477f846309ea313a41fc01700320d542ad80551c6a3bc4771863f0c2651142fb8715281e20fc2018b411dd122ce1ac834f18460a4c2a685550abe156c44e95b1002e00641a3826b06aa5724ae58def049622cc1e195c50436085c70b8e070c7e184ca1b94450bee37e47138715281e20fc21c8e0f0a1213d42428c5a9167572c6f7824b068e0d6413595b1184657243698e0b10472254459882304e20a92ae5d5b1011e06840ce8359069e308c0808296ab93157c0cd854d1cb2387c1258049008a11ec7c48eb308c62d7aae2d5c500aa01246fd55c59c16011c7724c23ab8a308cae48dfb2b76089c0fe863f1de1572661195c52b76086410d81fd0c7e385aae3c05d28bd308eae28c231c6a086c1018e512b9238e2611c54d0abe56c4024847b068e0d6413595c52b9656bc02495cf1dca118c61182752b8e3b62ae7c0490436080cae784631f02572478755cf811e2b8aae5cef90436080cae555cd82123a32ae2d5b1068e0d64135855f033e066c2a681a1267e014423d95c51f123964759846304962d7e0d28b5eab973c8c7e395c98c7e07f2ae2c54d0abe06840cf933f08f656c4023834706b209acae28def041a38e40fe863f044e3942ae2c1a1033a092cae284631846571c08495c0ab8f308c2aa834f03fa19243cc8c570d5a) (q (ReplayFast.packedGroup 6 0x4ae095803b00c60b8401780a90c1e1734018820d04463c4c7ae863f03fa50dc8dd82711d8a1b2c15245cd8062018417985cc8fc33e243f08e768b9b04ac01d82e1005e02a403182230b991f864418f0e8b9b01840d0819f267e00c42e68823171e328c9e583f10fc23c3a651c485090e02642af83590aaa0d3c2a6855b0342067414995cc971f01840d0819f267e00c4307863f03fa50dc8dd82710d961bd45038d59090a0a947684a0796823e22411c0612895173603081a1033e4cfc0188f59041a3c2c2e6945090431b7c24284a68b9b4d343ee83cd107e173473983f1110612147b6412b806200ec03182e1005e02a4307855f033e15340d0823d048a20843e987d10faa4d349d2886b1046230c99f8475292206840cf933f2b6a014409586df094e12147ae8f771d4a56b41448fa882573e240958f6d051256b47f248c38abe15542a6855b2a5a3b8c03095bb286e511475c88911dfd208e111803a904300ec170802f01520f2c030805f00ba3c4c76294370b83088c7ae43cb8062021a095cef91eda0a3475940a98abe067c0cd854d0342394470b8f9d006210441da80610b8220841228ef103a64cfc23a84451f022e3c5038a09015200b40288eab28a24d343de812b079520867288e171f3a170403084110062157c0cf819b0a9a068410c8ef103a64cfc23a84451f022e3c6218a09005a01440f08eab19be04b404393bd079517060cf81a108be20847c0402f85c200ec0cf81a10b82385c0178821a67e09be10c8ef0805f00ec17085c11c2e06840cf83bd19460754016802f0c963e0420e82191de2014475588211d9609bc02e811b010e1f443f99110904352b47b242a580ba021c3ea882105491706031809900c6183c65185550ab6230c2e094ad188e5114285959911911706461803b00c64dec219936d28721bec720855f0a9a11d4111854d0aaa17047ac8f731ec2117c4114e4184463902a1ccca30c9646fc03153b184463db29b6c55f0a9a230c23a8063007637bc70f8e0b0dbe117c6c78347069e0ea637d83a89d370c3c2854ca39d3637fc6f7936d00c6183c01d855f06b2067c1a7854d0ab6068410595bb1c0e4cfc1468c4708ea382c6fb84e31c26117c26180990526387c13a8ca29d37018c9b6860f0076157c0cf854d0ab6068410682232b7638e4785933f051a311c23a8f0f09c63a6c78b845f0986045c59053ab9e1e3b6422f824518854db6170803b1c2e083478d4f6584463d929b1c2932b6d4d0601880371c8946ee31f86589fbb4d8c34b4e9f8432088c7714035806a00c471a4e238c721afa650ca8b148b256c516c1c51319254670784091c150b86170819f0342254499f84290836382a4a8c03b044e196a170c03b044e0b8249cc44501c914862f6869c85c30b8470f803b0db214847058def17be117c425886b094e12246f981172675229604d884389162292170c5210076018c17086f7041e37fc4418def1c16157c2a6847502221bbc22f8b2685c337bc2908e0b05c2384c01d8e2b0dda17fc5ef934d1142194431186270c52389c70784ff26b9148601d819f0342210a170c03b033e068417085211c16210e99f865b843637ea290c22700750b8601d8227044a17fc6f78e07007a086c1078dfb1bfe148442193ab1bee0b847114521a88a389c31385130aaa156c423934d274a228432886d91c3e191486f8df90a1602bc9ae8e0e807700ec79f85211e5e196c1148e028cb700ec79f85211e5e196c0e9821f1db9196e01d8f3f0cb6148471e895112723cba4a8c03b1e7e196c2128c4e9273144c0cf819b0a9a156c0d08093005a0eec2f08f33043e3b740f589391d3e138c0d284c3129d24e61de8f3707763ccc289855502f20b840a48ebf2b563d3427884c114cd148632d803b1e7e38f40cf819b034214842128a2d1ea2291475f8fdd127252fc0c28f071d3e0694650802d077a25442788f36927300ec79f865b0a4210940ce80e50a26067c0d0893922870eec1de84469fbb38f401d8f3f0cb614842128a2d1ea22914289819f0aaa0684ad58939805a00ec49c8f3e9943074c1048edc948b067c0ce817f062a380c0bb803109da141479b862900c246ec0434a2d8a263cfc0cf85550ab606840ce8735148a32840bb8507077a28b2650c17f1c060c4410a8f06948b1cd42898f3f033e15542ad81a11d7e142c2798a45145a144c1dd83bd1e663cdc223806b10a606142618e9e948b067c0d08a15142e00b2290c65b0a2600ec79f85550ab6328478394451ea23f7475f850b0a42100c20988cb1e6d1486279819d0a42380c04980e48a4329140cf81a104423b7499f80511e663a7c8a193410a413f76289819f0aaa156c0ce831102ee52b42834ca18412085476e80471c05196e01d8f3f1e76196c7ee8f3726da380c0238edd043e32829b6c02f0452105c10a80611e5e3c1ca228f5103063afc17988909fbb196c017803b1e7e38f49b68fdd1c054db632d8f3b00763cfc02384351dba08249b68f069fbb067c0d0822104523b74797933f14663ccc211944b17bd32860c58f2e948b17fc3008f3300aa3b72519c06100be017479b8f07295a3afa32dc03b1e7e067c0d0865b145b00b449cc1d303aa19be76e82091e0d196e71e855f0a9a0eec79984750b6b117c51e403b9c7a018c2af819f0a9a0684337803b005a) (ReplayFast.packedGroup 6 0x212c3ef821b1cd2454474b4821808e208a3d7c0630152157c2a6802f03aa251423a80b10132220c01d82f306b2067c1a381a11f02117c3d783bd005a011c1328ef1048a31523d7ce85128a3e040cf81a11f3a10142438a291a7e2c7c048802c85e702c403182f301323942179c03b015202c44418e2f005e07540cf81a105e6011c01683bd1c92121c089891485e7086c71a40b1805e02a403180b10c36011c0acc1eb18ca0c1c42740b1807600bc05480b102b2157c2a681d5128a11d40318359068e09943d782f30c962084411899f01224dd2179c55f0a9a11d41798c4d1046117c41048239f02086c77242f385e6208c22f899f0122310c202841b1f39208e7bb84851f111ebe0cf81a1005a26842f085ef0d3a1a644d4870309221ebc4d84159847a056402395b482b307544a2882302b2106c72882451de105660ea85550ab60564459864b1042091477882251dc652b4a22935d26ea10d42854159928a208c0ac88219c6a086c7284159848a117c7788ef902b22082411c8231c89229604a865c81630d641a780a90c7e00bc0fe82970342067408080950161002622f800885c31bec32c40b1815218fc031860f0cb902a605888a5007602a417095b89167157c2aa854d0ab63924122952c85c322cc058c359015200ec031834f052202c4ae095b90cce50fa058c03b05c20d3c1ac829101620d1c0548265005e066c45a85eb132a24cc12280ab1dd2270ca6893a2916b00ec05880a9005e251446184032b72157c2aa854d0ab64dec45a4945833e06841dd80490059230e01d82e106b202c41a380a904ca00bc2af85550a9a156c23a95b9118610dc45ac8b51e25230eadc855f0aaa15342ad937b275622d6101952c85c302a4170803a816302a401d82e1069e0d6446182910abe02c41a380a904ca00bc01d80630a9a22d44df8475128a117c4e289c7048a2d7c62149c79db2537c7348637090e026c139947a938b067c0d0802d1342271451249bf869e0d6414888b5033e06840248c65005a17c44df95c1287a56e24e2c245090e39a24dfd5bd137d22d60cf81a1080a25140248c65005a17c445a943d2b8226544e3824526dd25167728e771e1e091424382731849230e058834706b202a4132802f0076018c17088a511662514461840f132f10147c04945833e0684024802d116a230e6278095267522d61a383550806103c206951f1de23ed426b84d9048a3f2c75582eb058e265a459c063068e0d640548265005e183c45994910dea4f149d148a586b20d3c9b142e19c72080c71a40b185c20d1c1ac80a904ca018c2af854d077611d401d834f2b6e02c41494823848a3b92170c34706b202a413280630abe15341dd847500760d3c14882e110465704058d4912b7102a6017803b00c6157c1ac819f069e15340d081d3267e011c23a8c65005a02a4058829105c2208cae094410d961bd44528f1b1cd63c3c207848700ce3562452c273041e3a12411c9c51392117c2438e7685c338e4717812b890e09cc4e440b18342067c99f855f0a9a11d40e9802f008e00b4054803b00c606740588e45080a4cec04a80e4816306840cf81d3008e00b4632933f0c3602c47878047033615342ad812b07623e340f582db1d4613a40d2894f041e13147c08f7d054b10fc32e412b84163d62058c45f080a243c04a8a0881530ef4017834703360d3c7248f7708be25140d28ea5030a0e9a01ac1d3008e00b2017c12b006a02c401d82e1005e02a403188a5104622d422f8e49054a0bca45acf77090a121c7c48e770cce1bd431c86c3051e08347874823816204ac01a88a500761164170802f0152018c2af8359033e0d1c2aa854d0ab6068499f82652922208c24288b485e70bcc7244035833e068401a933f26812296095802f114a3924208803b0162116403182e10152183c1a3854d1186188c31786370c66396471c8e5f0cce1bd461181d527a61a540888915271d230e0308b3a914b00ec170802f015202c422f88a5118604ac7bb841100c62e3c37a8a06971f018c01d82e1005e02a43078b33022222cc32c48c380c600ec36f80991f112296095803b01621164170802f0152018c1ac819f068e066c0d0933f04ca524445291d70dbe22d610c8ef8914b1164a48834f0aaa1bec3cb81a1033e4cfc0cd8c61048a02ac77c8f03175e1dfcadd8e9f288a3bfa095c0b108b200ec170802f0152018c1ac819f068e15541a781a1033a37bc707845f1c164cfc1328dfb2922091470f86df090a317c57286fb022238ac3cb810918c60a4c3bf8e27042e511470340b180c600ec170802f0152067c0d0812b1bde230c6fd933f1c1602644524009880a00f42538d5910d200243ee80b0914b383c202803d0342067470f86df090a18bc45288211be621a44338109269a22d413894d50799230e01d812b1bde00bc70782e10152018c1ac83470aaa156c0ed824504ca085cadd8e07286e51146fc85111c4e13d404c8c5b090a387a2e6c60f0b9904ae01d802f0abe067c2aa854d0ab606840958411083a3ddc99f8823843254b22e6c6f5274104ae01d806305c200bc054860f033e06840958e4900c2083410c8e391c6a4cfc8dd93411c8a1b2c37a8c0905e7121472c42a5890e308c717412b80760864018803b05c200bc054855f0aaa15342ad812b2a5a018411182f31185))))) (q (q (q (ReplayFast.packedGroup 6 0x22cca8f83b109c92d7e0ce8f1b1e263c5c20980e48a3f15542ad850906b20d3c1aa819d0c1e0264187829b064e1f8459d8f291cd63c4c791848b0a3d2cee59d8e7d1f5a3e947cc827905f613cc6464b3b869e15543cc855f0a9a156c0ce8b3b1fd23a3417d84f5036e2fb259dc19d119e3a0474984f105f6323468f86ad1a65233e13c848b119e2f623f0c55506b20d3c14d855b0a123b247328ebd1d8a3b4476a84ef04f21f824cbc9971f392c7e21b843f0a0d2b460088a25808600ba459ca25033a2b44459828d1e252b4674282091cd528962aa855f0a9a156c0ce952d116639a24eccfb504123c5a4d2c65927b21a34069494789ea32c2337d5b90cde3cfa485c6410d85227620380e4851b3e741048ee882b30d641a3819b0342035406c804d04cd04ae20583f080c7056444e812b1dea06747a1806301ca10f410d8fc280c70a3474480631f42121c0ac889d02563bd41a38355033a103c2068fc31f725054a1a8fd905d63abc1638be113b206dc4a280711d9d018e44e80631caa013c0ac843100ea2e3a0acc28d0256018c72a8359068e099c08a8158913b04ac77a80631caa157c2a684731e8622741ac834703360684021826701b50a367a1812b1dea018c72a8359068e099c0ac810b113905662af819b0a9a068406c80d3009e11ca095c0631caa157c0cf854d034201340ac8f1f051a4cfc23993d91e8604ac08589a48257018c72a81a1009a067c1468f4303a600b41de8fa102b23c7c1ac834f1d120a44095428d851a3b3c5128f42851b242c7d0828d02b23c7c1ac834f02a22b4474484871e860a444a393c095a33d0c0378e1b02b2083478f4a2582b23c7c03889a5841a386a4a3c359069e037c243827301060a440458c96921701d470d815918990a361468e1b082210a42138fa11f863ee430a8c46851b0a3420180631caa01341a3835500ea3e842078405081a3f0c7c28fb90c2a50d4a1781eb0d6b062c173428d80c6395402681d3033e068499f802d077a3e142028fa082b3018c72a804d02b201e4039808100fa3a2470d8fa1090e3d0c35a861503d618fc485828d04463da2146c6151d9e3e842aa854d0ab60a3416e8b031d5e3f642728fb90a1213c42628d9a9217018c72a855f009a1534239811527b11ad635a8e1a82b3018c72a81a1009a067c0e9802d0bc20562031c0a700c63a244a3890b1846386a4b6c5370891251e78f8079005d242e0318e89014e2b4201ac19f034200d2031c55f0a9a029c23c819f03422d7c70d80631e3e251c24484871faa3e841de864300ea25b49ba8f85086e117c7e189a5005a2ebc48549a5808e2cea4b6c0750092251421885e307c5251e5af8e1b0abe1534053847906b20d1c0cd85550ab6251c03a80711f423b3c4d28f85144a25b41369381087614248db8fb8944b01d47d0819d01160394586840f1f85269622f8405163e022c69f494796be386c2af854d014e11e40cf819b0342251c7c2845f144a328a4a3c0a706b2067c1a3819b0342251499f8947144a09b405589a480c72d7c70d80a700e6018a651ca29173200b402281a51d5d2d7e06f855f0a9a029c23c8359068e066c0428c4d005e09ac088808116be3e82631d4370c7e15542ad8081288a4dd49ae84330a15313e03e831103f131366118f1e984b0b6c2724c23841a3d0a5fdc5390a5e0fe25d7c08f012a2e3e632937496bf121c4b64b3b84123bd2568c06f00c52b360088108940f53041e649c780f204224e2c57706da1db2458c9c3041a22c24e1c4851e6d26fe7a4820d1e4526c608b810493433cfc20b8f36933f02045fd4995a88a142a4b6cab915ca02ac58f4937a5e62af247ec40f11f9243e4878f07044e3c6a487c20d042a3cfa458c4851e25208e1118f0a9043380c1a38359104209ac6f78e1b0496157c2a688b09043380c41088230dbe387a411c099121d2086487802f104237cc03d807900ee183c6ff8e0f1c0600441ac8555069e56ec0f480991c3e0a4c13a88230c760c3c32c84030df61a2c7158797090a32eca89879f197124ce07b86c2921f00bc4108df300f2230e6ff8e03041e385a411cdf91bfe383c2aa834f06aa156c71383270a2213d417d8c8c904300bc4108e0f00fe37e470180811bfe09cc1a780df06b20a4441148b592a2385a410c02f104201f46fc80df033a0444459c487036e2b32411c0df033a04340db8ac49043208470983e901be380c0178359069e37fc148808304e637bc0cd810d156206940be8df69043037c6f78e03005e00441ac819b069e0434410807d1bfe0a441398ab12b76083c10581a51c2e381c8638df69043144c1f485550ab606746fc8509036e13c456847e1891632c23d7c937038a25b2179c0e500770bcc01d8409083e3e62179cf771f02104c7be403b80763e72054c4c114e500ee2038fb4805f00bc05481d5128a1ebc411803b0163103c20d8f768077208c3d780a9016219140fe827105e61a8401781d5128a07bc01d8f770fc218a4033809b090e51ea01dc1a1033e02a40ea803b005a02c444182f30abe1534017894508ea117c089890e8077208c01d87af0dde018c054802f03aa2514058809911060bcc023882108be2f7c425886b094e086c73484871dd1208e01d87af00c602a401781d5128a02c404c888305e6067c0d083bd005a011c022882117be) (ReplayFast.packedGroup 6 0xeec1de84409c4f177c2ed87509c070ddc7014e1f837e070403b81029c37013c1f34e178e1e17da709c44b299e1102707c07303f1382e1e984728477028411d4e0787a614dc2734e0384ce37fe169835e9bf716bc1d087989bf3155c2394df78cf255ca6f7cbd903d2011c22547198e3222626acc9bf2a65337e2028d5896bf2cec5af4849883e21224cbc38b2a4d13ee2c884fa8fbb18943ee40b18162265a3f0c0790fc104ae030812a99770e6ca77495189625282383c70712a10de61bc9488968310445a048f7807e23da257c3b9095d28962d18a2493870e1c4e14ca380823f82631c61f2b5931362b7953498470dd4a594bed884250ea144c03f0511231e1de88c6912301ac44846af8726505a245c48b0da618bc13b86650d5d0cde1b981ae85af186c19b411f85ae047a18bc61d062d2f6602a90d685570dd41554baf8b16563a586c43d1619232e04088ca971f01549fc4b5f8b5e037442e88970c821d4259dc39306692c0e2d485350b892a0e9c0930f04c928ce0d8817501ad28961c687849387166c9dc49bf818a20324d8c7ab272526967278e4d0ac126861a6834104cd251e3d89354916316a43da85c689f7145427d485d8b5e0e843ca482382ca0e6418e4821838203923f3c293052e0274a6247e58d1a09aa235c39f0d761e4a233c3a12a750cde026826103d90c16233846b0ac10c0e18283370605047e08f9106862f014c18b47dd8bf653323eac43d29491ef63de87d5044e085487147d5a1da083487347bd9ff63ff41078ffe8e7f3fec1018ff88e2b433c87182071ff909be0cf81a104dd1c1e20b84231eed020e9a680828cc700449ba465b80ee05da305c0770211175606486948b831a3406a43cb80424f321d4c6fb284509be0e9804d00590446008933a810717fc1e6403580c600c60418035121e026c179802f0102020c01a809b05e600bc088890f00f201f41ac8555069e156c13782271f3a3b2c74283a90062198c14b8fc70a223f3c13b89468753121c7ce426f810600d4487809b05e600bc03c8f371cde121c1d4409b81363cfc1108edc8137089c1374035810600d44108e031c2e0bcc32d40318cce020c1aa855b121e191408890df0752089c10c8f9d1d0a3b2c77883b500c2186c179802f1ca20084008803101364f1c0f581e905b60b7411e8eab0e2a046ca5b827101da1f943f387dd0f7a215c3ea883f0baa04ac04384591f02100c9c043a9810604444d08f371e7e28cc11086291dba0fc4179885d1c7a1f641e54111822208a41138f2e82233d9479f40838132182c17980351042020c08893b11e91044601a860b05e62084041802f104602042e080790752122c08845c18b823cda1d4ce73044639ba088c60b05e600bc01a88210106208c03c81111669020e041863b0752183c30582f3005e00440f58059006a20842aa834f0ab60264a38830f05c2198c4df86cb08061e5c196874f07ee14244588b030e0e083471e8f371ab23cca383ce391e263564787408381060ea601a860b05e62084017807d00fe01dc04c89bf0e0e0ea479b820d1e251c1e737820d1cd50ea60178077069e01f41ac829109160ea4ae087068753043457c40838c160bcc017803506b20d3c0ce83a90c7a18fc31c8083052626c21d4c60b05e600bc00887c10c1e07ac01081d306aa156c39f83a8904726944118f06934b08341088f2e87530d3c30783470752196239fc2dd0e2a54e432c42f3809a0bca305c60f006a15541a7855b13b218fc3058e031bf6085c703943705c237e471580991c3e198c3cb8e270efe26946238e0f0a221cfa4d2ce271bf215542ad850b134a384a305c03513b2182c76e8e9f0c7e0b8478194371d72183c2aa834f0ab602643318ef90f2e3bfc3bf89c3188e142c4d28eec93873bfc77c8eb90abe15542a6855b0a2254b439fc4f5090a36aa170c60f05c1182e31f860f043a086479780990cc60b84305466386b20d3ca5b950f2889182e1a7855501321e5c7aa8f49286e3afc0e5863f03aa183c1aa855b1ea2318c4e1862d0efe3cdc2888f4d0e2a0ed427a87090c161cfc54186630bed270e7a894371d7e18fc30785550ab61964a0786f51e921dfc4e184331e76142c4d2c4f31349270e7a48f511d7e15542ad8f370a22270c27a8daa93b356ec7838edd040e380a4d2c77f1bad22ce27784851b4d2276459889d1c2d1f1e3e394a2916722cc78d82071de122ce10a82211db122766ff82091bf519be7ce840b1f01147e0b6819085e7186c13081e8806b0d3c01a828d868e0e9a01ac5550ab606740c5817f0a3e00d40ea9445128a142c337828d11960bca146c09318ca0a32337c63f051b0cc4427403582fe062c2aa855b051a00d430784371d36460a01ac51f051a0ef401a866e851b147c14687e1a676042c017428d8a3e0a343f0809501263194307819b0342269401747e18c1e05fc2aa855b031614241ac834f06aa067418783271166023c632935b29fe1bd414887e116763c4c78b889d1e1d22ce5128096851b147c0bf818b051a02542aa855b0a12067c0d08441267e01944598ebd04123b2a146c17f0aaa156c0c585090a3e067c0d0819d16be039401d933f00ca0a3420689d88a3f05fc0c5819d011a01d4072851f1d921034762451f831605fc046806f00e601d428f8089002206142a6855b0076)) (q (ReplayFast.packedGroup 6 0x37fe0238e9e85b30b646ff50158eba0abc8aa4f61a35e460480a820904423d828c0d1af0452084c7b05015a02a08548c051afa35e5534102821d1ec15536904820720a146be8d7918904224072aa4d5492a9a0824110902eaa9b406c10a9186aa9347448398207242940e681c91f323f208a48135039aa9241041099038aa9308541089230aa7718541874e45a63e39141af553980ea045290bc27704e6485a928c27924a154d62f385db0e55532e1c194caaa6715a42b385651af53e26173870b02973e240a5552f8b2213daa93c5f30bd21d42a90c01d0022053aa89c59d02aa06e2898c5f30bc21cc240ad555102a265a856d0ad034a44c213ec29d04f9543e15186a52af909f6116827caa0f069485054ef83ba0a8c88954df8cf655a2a6ccbd92aca500423b53dfa75218e49ef54d5932e4c9c6fb54cfa64e1db2a66c2a91b1552e6a0092850355254630f872c8cb716144a840ff81fe196a18cc31929713e860098fa0a98b05fc0df54c18026004408040ff8046007407f4e17a62a385c2b054b982421c4638882b89f970e1c39e8fcb27c6532a9bcc3650ae24de2a5bc1f91c1e01f40c64b59832e06645ac4e4d8b1204fc72654b386620eba77cc1551df1528e154832b0b460e2c39e81552996202640481b882e316b40b854a1842a480aa4bd2e32aca50045c7928521c5524697195650ee9393606681ac97f315445fc4ddf8bb6377a6eec385071a34da6c5c22d06c61f0a3b4c3670edd0afe97e876926961f0c15f824e9b0f14fc3b6452386e6148a639cc731b1631dc33e8ddc98e731cc33c8e4c98e7361c63954898c361a52a3dc3dd00ad51ce1ca93f08e1b1c34396546f8e2612dc15c545d86fa1a4c8db9318a8a30aa4165543f866a1d3a15bc75f056e0d7aa1ec5eb0be21afa6d1c59b0b3e368aa1dc7b729f13f2e2cd8fcaa8730d9c6fb532ba65631326efc5dd0d9136b66d68ddf199d36b66d68cc9285f1a8c6594dad8d4a36b2a0bc04301a9500e15a8320a7f30e4c9f8c37107590cfeaa6833ea7df1c2c3a653e58c7a17da6efcee51bbd4f661c98946a7a720a419f53cd83de037c14853c58f560eba336c4b509660ae2145c28b0cd94f061a283a6a77b0594a354fdd81ba2174978890a9df30e1c39e93e51385185e30b8fdc9047565c0b28ef910450a0e30d8282a63b08c498e93b984ce4ec602693ab8c2a07aa141c04703d509fe141833904fd4e8e30886590bce1cb29d0c61504d14dbe31f8e34a6db15dc0969468a6c7176c396535b82ba0ae29a0c3872a0904be02a812e8fff1ffc41482c8a677184439652f3883648128ebc22b106d46de135826722a30134466511f9a6a378c39e8dcea2230e444a35107852e0a4c03c93d481af006c00880d6a1db009c00c80d2a1c7160423d855709d1435e7ea804705c5328e2018ca29f1b05047c6880ca18f0dbc9e74d878cfe361a825c3f5089140ae11b80bb2a5d3ff62f685e50ea114a629484b11fd30f4c9af4fe58c2e1a5a7f0c1d703aa0a4a0fac1f527e201dc14a4fd990120bf27eac2e31f1207a27e7d3fd04a93f2e39e87889f8f12c42948fc38b020f4c2704fb98c1e19647dac5e50d2d05ce0b9816f00593eb67d4807d05210ace3af82b29f530a5c1488fa58c8a213a7d0c01102053d667ac8bae8cdb02843364f9d8e1619843954f99896e15827c6cf89223e0b8a7c4c2e30c3e0b9a7c2d3fd0edd0ab62cf82ac9f030e543d595809efb1174651428187161a941404f77872607027b9c58108e53db61c992f69ed3087c8fc4ef99df20c827b2c3890716306a7b0d0292022087c8184f5d8a8a138a781c6391e053d6616f888e9e933d248ce950720813d267a48215044245fa7aac8af11453d46037807305213d3613081b29e2f412c9018207234d0b4e1bb82d31e2d3d268098209204d3d0e1f387ed009e099279dc5e90bde1afa79bc39307553ba631d8ee90e993cce2a880b901493cbe1118227041a4822794c20b20553c8e3db83ae9e3f0e1caa44f1ba06e412c10790809e2f096c1af45c18b820992789c1bf00ee0702787c8d511c6270a704cf0b1c12089470c4f0b9c0a3cc41148f409e0f4ea432c8f038c761e6277fc35304c93be6324807903f93bd631d874c9de301bc9f74eed8c761d44774c5df0cb136b63568dac9dcb1a9c6d84ee3aa2e56743c94ed9852e0a443228ed580e6213a768c59b132d3b3eace935903f201f428648b98b5e0e8445c4ecb856204741714ec988061942762c68d04d11de634487789d7f167ca374ebd809e138a75cc06f00ee063a759c183037d3abe0b583f70a193aae0ec8e4486f30d2c1bc4ea58a8a5482751c16329b13a7e03780969d3719ec116824e9d2f0574a844039832a00e40c84e938a5612c4a014e518a62064a07ec0fd1ca13a363cd95469d13076c1714e8183c24f6a144c709051139f60e0809d1c3d39de03e81fc9ce716bc44b4e6b8b1a1582734c0a11c3d052e39582e6827304e40a5802c9ccb16047054e5f87a611da0b8c171037d3966333826697f3115470f48b9917201e45fc4e558bb651ca11cc353068a0d6411c4e5181f600b23e3c13500590a263e382889c9b19ec6284e498ae615dc5cf4e45856200b2720c58107a637e42704e3d852638d414b4239a63e08e41af4e39809a1f0271ac079109d0ace159835e9c5f) (q (ReplayFast.packedGroup 6 0x233c0e195c308060d6c1a4855306a230945ec95e90c7e18e432f87e5291a0a4c73e81051d06323478a4e8386b60d4414984111c4238147008df504ea57ba646ce11041a3ce2612c55d0a9611d417984728fcb15742a587e517b211d23f2c35b06921f92467c8cf0386570cafe8e18919f070cae193b48bb357ec70884091c19070eae1804703864eac09785d92be23e7a2ecc1c3025e011c9d595c32be2581a0e1d5c32bf2100c1a483571726052461281c3081a3cf40c58c8c8387176403983c308061884af48c25119e2e4c03780712bee070a467c40d1e32062c7b741c388060d441ad82910aa6070c1ab8e67081a103c741960903160c3c2958639063a233aafbcc250bb202241a8835b00de01cc14882732bdf121c57c4c25ab861764af4808906a20d6c0378073052239fc78a8c251e7209cc7cf8af90c7212247d34c258bb2570c0398f1504263d7c0c58c249edf0d241ab8f191e22061c646d41505cd3096ae184030a961564af795f717260ec461248cf919e39b41058e74919f233c7868f2b1e4a13d417b82771919233e467820b1edd58267a083331e3a082c7b35607880a3e0a2ecc34906ae581cb0485d9025d581eae195f9ac0e57e2b04c403008e025cae1835b069257e45ec9381291a197cb048425081a3e7ab04cf9b081e3edaafcd5f9083210147cd55f99ef610347bf55c388065824b08960d2c2e0d441ab961b2bf206040c595c31eb6084c788561b88065824b08960d2c2e0d241ab81d30c4204bc38c85d9084a586c78c45d9a82a1762b0dc213041e3cc4212961983163cf2b0bd18127ca0d6c1a4835103a63e0c5ec8621025e57a42879381137e1c6432181490192523478e8fc91d5a394c7a0829304ea1b7c0d28b70ac2358249f296111f0658569f281d30c421c64b09cf1d041a3d02b08d6090806089c10a9611283e3c42b08c1d30c42583e38c8f088d9b19943668682ac1b074cb048e0d0c42204638c8e0127ca204470c560988365822b05ce011023083c70245d9830e1ad20f9c1cd0e120bec2ec881103e558269f2841d1c3210647db9607831657b29f2c1d30c2a4f92ae1d4852b86232aae4c037229d1c663b0875f077a5722340c8ad0e321a0233bc677000e2262b02c6ef0dae3d2ab00c75f0eba5802b01c2d7022d580632384ff0e95510e2ff8423288525463af875b12a157fe7a987091e9d254616e8950abfb10447cf52fb8b464bea9f2c7610ebe0ef49f255fb882e108c7bd4ef58ebe1d7477a55f9884a106c7bf55f79ec6104c7af55f58a5e5502af9c501239d57c6207841b1ef557beaf7840908263dfaaf7cf9b083e3deaaf6c34906a20e9aaf5c5db0e9557a63b0875f03a60eec31085f6abcf180c260845d079157967cf8f8308163862af1c5ff0bfa3e3a503c45d0c0a281c25555d186ea57428aac07322a95786af08b4f0cfe2c9aaf0c67d0cf62caaaefc37303550b5616a9086abbb101422e860507e200041e64b198b022c6427455db837e0392aecc5a927930e4c0df515185ba4542455c2052405225631b93c888c7118c01e88ab1129414eaec901f20a6081481955d9abb20874108918aabb346c4103920aabaf160427055d5819209a2ae9c3750ee905c61c98170aba31ecc3bb52ff8af2149c97f55c186664bdc1d783950f6d56d61b890d0aac30e742d78ce1037e057407e553f86ea1ec43bc5513873e1e4a394c63d07f11a3e34787290ef54f9e3ac822d27ce265aa7bcc4d0e3e54faa09c38d03714ef6ae08423082e48e289ec1fb03f2176c89e4f4d83ca079c00885db109d0b4e0cd82d30a963d32932c331277923f603388fca4a30e14a894da38b2a368a79bc3731e6d3a5e09b8e969c9315a47244ebf87163afa581c5791605485e1ac80350ce20d1c1354fe18b4649923f3cfe10fcd48161c39412a22f0d8cab0502986f653da604c40518110ade0cf82b6a037406c81450eba0ae106c83950e585ca445c1714a17942e4394880827521d5285e90b925123ed284e1a083208a37146c50b85151425299e00d801101b5146e28c851b14cd11f609a847ca09b184cada4f299e524814106904c9e53088c794522da07647d4108922cab9f18741f355cd82520632ae5c01b0022034aae4c64b0bed386e2378e1aab8b4dac28355c1a47a102c9234f4d86ee0b6c7a655b1a45e415cad89072ab7b410481d8409207956ee2ed83feab6f0d2c1a082e4ab67074cad94e8186ee099c740826aa07f162c3bd4f0b9e920b647a08e051c13085478442b19c123c2a09ec015056204f47ea5039a03640fa704ce090446089c7b34f2f9e5e40e2adac04f07c948be917929508164aaaad9c1d704cd56c62049064a45f105c2119286a07f48bc81f821d233556be30d869cab5b2e4c23b447d896e11f2ad5c6110c2a0b92acec61307c9563e2b585670aca2e6a828cdd70a2a372a814d19b23ee081c81f4f2f9e5e4144107822520514146797903104164142817c58708e514862ef8520a037563c81782032035563e10c820d230d55f62c48472aae70f8c00b85f6aaab030c01651a98bc617c434e44d58c3646a223ec2b108f9134626a84d0a95337ec1d094a9037d1c9e39384e4976b15a42b5856517691f1e02587c6aa9b0a747a4546786ee519a8d7c61907bd386e30c8e1a8b9f06140bf85cea30301d48aac047012d) (ReplayFast.packedGroup 6 0x74c38c81e91e6a1bfc998845d1b2632a43568d6c8d9b011c0f4823d0bf6070c4298e4708c21f747aa86cc90a7011c0f4823d0c4a17ec0e1845d0d9a22b43f1c8a12365174e36886711f0611742e98f408eff13842608d788ba73e0c3508c250386152c2ac86ff1a8610d47db85d30c3e3f34341c4e1098235da2e9c1c3184a350c350835103a61c646f78f1d266209d465441cd8c4618e431d863f1f4e3ebc78a86650e1207343dd44df844e3ce2255c2271c11129e9a68e828537011c35081c306b60d448aa8e9f1e2a39fc14d827915e903b61388275133e3802074c7610eb656ba02cc6790cf63152004c4c714e5000e02c8c250ec21d7c0e980090006185431c85f700321f040f5806706b60d2413580e908ba28f2074c0190a963d1407488831e4208343bf8e1c81d33a2c2438a5a80cf1d843ad86f50d29000e02c800308ba117c0338fc505e6394a033c00900b2000c22e845f00ce1d843af875b0eba22ec07482f30c361bdc71f88b71c624f1c73188fd090e297c3cf8a6481d3002402c800308be22ec314845d00ce1b2c0e18891090e137a033cc2505123f1445d80668007002461283e90386000c14480e91f8a019c7a088830dd23c746a1820b088211140c58f6681d33094001828900120fa40e1835b06921d7403388bb014e09ac0748047265a07a2074c853088a1b8c6a140678ec20d6c1a8875d0d7e041c32282908007002402c81c30d9603a400182f31ca6229c45d8e30800703a4365800900b20fa40e184ab1f8a3d0472980031d0e220c78e820d041638647b3810b2bee37fa001c60500ce121c2538c0910d2219c00188ad269a4e943f195dd01da174c14e86828957002407486cb00b2070c31485ff117612ac448c62903863a2c2458e710c8a089c1128df51cea52fc86f8e951cce443444848bb87d2220c45b804d14963c2411382251c0222ec7864a4b809a0fa410a820f0426381479888bb80de042cafc48b79c7e083c71d48a78bfe18a4255d4272b8503a602c84ab0d96070c0748f40895712ac02c86cb184a070c053835b069209ac0748fc504963152255c0590d96229c01e80090386186c37b80e91e823f4c2558e8711063c72255c059184a070c2a5875b0eba1564106820b1c323d9c1d887e528863f342748ead079a131c4258d7d1af621ac3cf84aa914f019c2438cde89173a1c738820f1cd9002602c8c2503861d843ad81d30012122c36588a71fae0bcc30d869d1cb6117c45b8fc901d318a407448b78ebe28f4a9e86531a89229e00480590386181422e88a71c42018401b944b0799229e02c845d0ce2122c0048c250dfe011c36581c30ec20d6c3af834903a618548d693ab10ae121c747826b10b7011c2a5877f82164c349ed448b8012016461282891fae11747a586e91b1d0026612805907d2122c24280090386216c1448fc50dae353422284411e8a08940c58f6a85131d843ad94888013309402c83e9091612140e187610ebe152c3ad855903a61b2c3bf82f30c361a7411e8009051254f45088a29088a117c71f82251c861f941d884e91c6639742638a4a8513016424282f3184a1d843ad861b0d3a08f400481c3114e117c71f8225044e083c7218df11c761f941d880470c9238cc72e81eb1cc20aec14448a7890a309430d83e9038634fc2228047114e07aa004c0091ca5229e1a892f68eff309402c86ff091712143b0875f03a6185445b8615090a1d843ad863f09161a5442d835b06a20a4c3bf485b88ba1b446b6477f9e423d1436f82751969122e0e186531a9d016661281c30ec21d7c3ad875d03a6229c7c1861500b23e1c34a86f50df63e2c7cb848514b617dc31d86531f261dfc6a84059914e3e0c3b0875d00b21b2c3688e231f1501667408f8b090a3a047c5862f0916229c7c18615184a070c3b0875f03a6215c73d84611176391c42d809d27960fc4788805900c201ac31f8e351c1a3b0c085816502013a062458671114e3e0c30a876106b61d7c1a481d30c7217dc00c81e904d6229c7c1861503a61d7c3b086390bee00640f581e911063c44612835b0a963cd41068e0d02164c347404e7b914e3e0c30a81d31e6a39ec31186390c7e3e2c7888665288d39ee3b0875f116f296c2fb48579ada34fc51486530bed122e4538f830c2a070c0e98e7b090e22dc42b848b1e6922de033875f0eba0fc41f786230c6613b43a58f928917121c3b0875f0eb61d7443588b70952122c7c586390d7e17dc37c8a5f14ca1e7c7cb48a7838618a4af88e7b2b86216c4538f350386089411386ef1eb638341d895e30ca157c6af8862903863cd41128227041e1bbc7ad8e0d1e2201bc1d894452bc63e4c328889f274a0fb444884ef1d8606047bf55f9812e57de0c58440abe312142438f8b1cf6220c86255c380ce121ca8849a59f760bcc4d247db8eba3f143ed800ca88717fc3048fcc9c67117422f8eb105e638ca429ce1d044e3d12005c4ef0016214a9dad3b51e1a089478453b58426083c79850c59e22083c79a48c189de3caa391c75f0eba1924189874c8cef17fc384865111424d344609443079e0f2439186771c393dbe2a983512bb53a0e45087dc919f1d6c3ae87b689bf3a2c7c380670bfe137a3f2c0512189070e20181c30fca4e044678c8d8822101470648cf8386100c3f293812b86384420e8f7a8fcb)))) (q (q (ReplayFast.packedGroup 6 0x10f40338b0c8563121c2428e8e817b38447028e211c021994242827528924f2a003c671000e0ac400195e9017a4f9456940bd800657a40e180bd0c7218fc3298d4f0bae12141aecf39041a3c5205ec00317b20d6c1a4826b010a57a40e1855306a2112437f93810d72019e06480bd00cd0ac600380850ce2000caf4835d2c2a14042fd8449056117ee2a985590c7218ec31f85070bae17ec1068f3d1e723d4c24284ef1b4917ee2a985590a0e3c5478c8485118236922ebcf4b041a3c92280c6e90da23d0431c8f4a86bb001c04286710c9a0d74158c0030c4215742a5855927022e4c23c82b122a21f94a53435d8c9a001c0428003025e18840e984490e32073216dc7e509c90736042835b06ba0d4415882271e15001e00195e905b619140038439039912ae37186d11f910b6e0018007085a10e404286712bd2188c5ec81c306b60d2413586ff05b61ba4113820d1e3a192415891511f3e3f347e48fd1076a018430184850cca1c241f88a4f2a150b6e0018007087219c437f8bd906b60d24135842d010a57a4311812f03860d741a88f391e963d041da8061090a199436885fb07e2293c1588f0b10aa454432495ff1131019e70f80e4800f000c2ae867127022f642a584790192070c58e400383a6000c16d87190bf20204325806727ca001c04281c309563e0c01b845d079a21443ec941f26ba112c2808ecd00ba021a255c1d300060b6c38c85f9290a019c9f28007010a070c37184ab2b924d34450822705620c4c7a986270ca112ae00382271e690b6e003800327ca0736255961281d3083478e406780ce000c9f2800703a63d047a282150c36583a033c00327ca0ef40038c250ebe074c113820d1f8a3c7414480e90c9654f2001c00300ce3e7c26f800680cf001c0018f7b006e30940e181d30c2a019c7d1860508ba0f3442588af039a08f416d85d71f4d0b6e3689464839b000c7bd80671f4611740038037038618141e688470c2a0ecc3b0875f03a6488c3e080190bee18fc0e68f151f56084416e8f5e800f309400181c30ec20d6c3af834903a6001c30a93e51ef6384402391ad27560b6c0338fa304d611742eb8fa710ae216c1e445d78ec21d7c31c8a3d0bed019e00193e51ef6185461281c30ec21d7c3ae81d305e60a240338e4b0df63e9c22f8fb3147a17dc31d865318623eba16dc003000e4f9479c8c250d961ba41448fa2800f000c0038e1100063e7c79c82db01d90f262448e7e85b7000c7cf8f3905b608947af42db80063dec16d8fa303862544a5f8fab1f5e189c1e4818b1f350b6e0018f7b0bfe30940e182f3051203a47258f390d9608f401e845f17be212c9a687df114220fc73f80ed11063e9c312865081db083c78a400783a6001c07682db1c3a186c38c960a894f083c70042db80ea187c2eb82db1fae190c7a2820f1e4208947b584a71c26543216dc3bd0ec21d7c0e9861b0e3217dc32182da8c3f074c30f8f870c361c64862461f8c4a1b5c0e185ff0bae1944450934d17be187c2ae85530a9615644d2461f8386189436b85ff0ca222849a68bdf114621ac03a8047077a30940e9861f05e6186c38c88b68c3f0d242a58e5710a63a2c2448ce28baf070c2a98351086a118e0c095da81db001c1de8c2503861d841ad875f06a2074c7e28f831c320bcc30d8e530e3217dc7a0845f1e3a190c7e4829304ea325404a8af6800f0ef461281c30ec21d7c2a5855903a603b400384631f063f2422e86430bee187c7e685d71f6e13842608fb70aa6152c2e185b71ae9175e2a983510ced118e0e1855306a2118c7c585d70cef10d43fa88208baf43140e9875f0ec20ef432185f70c3e3dfc7c786e30bf601d40e1948505de175ca5694451d863e4c313870909e61ac22ebcf35044a3d6a231c35106ae118ca4285d7298606040c583208baf074c23187190c3e11742eb8f4f1fce220c0e987190c3e3a447df8c250aa60d442a585c3038216dc6008225036e3dc4a568ed28baf074c23187190c3e15642a584e108ba30946bc84c709823aa40c285d39e7a08947b144a78aa61564a56899488c711741de8c2503861d843af854b0ab2074c16d86430bee187c2318f27094e1dfc78c44a79e4e152c2ac8435030e3a74274880e88c718ac10782131e9e3cc4b0c83c98fc6579a16dcf25041e3d2a003c0ed077a070c3b0875f03a638647108e0d0bf61b8c32183b308ba17dc30f8e2505b646cc450889f269a23148a795e70792001c70a86810bae582c321948501020bbc9ae84ed09fe1d0471442db9c3218ac3138e011c520204a2282b081db129c70284a71c1a11741d98e190c4a17ec36886a10ce20ef461281c306b60d443ad83570ab203b423186ff195237c46c8886705260134158807b295a51143f38951024e38a471282db0cee1c7c67444a78da21a8433883bd184a070c1a4854b03a6011c03a85d30bf61a0c37f87dd08ba118c6a1843510ce214c3668e4f0c3e129c72e48678d420d6c1a88297133e32a413b848a8fbb01d436886a1077a0d6c1a483510a961f744298297133e083c7884853821602749ed802d02664bba3eec67106b60d241358e4708c2092c6294683984a070c3ee861f0d05129e25395e68fc74d343f146838da21a84338854b0ab23cd437f8f4f08ba350c21a86831e791f7602386d10d4219c461283510eba) (q (ReplayFast.packedGroup 6 0x16f498a44df89be28a424f8a5489bf124424c8a3689b328f42488a5a89571d742d39314894f3ca491643cb8796040a1e8c4c707a1129692a84f522c1122e5ef841b15690f3e313841f21390c3618694ba86bb176c2f2869885eb12c47ae94f285b70dcca0842d3a77a56f214dc36b0cf615a43b64289a90e50fa109c10b02fe0254039821284e3138ca8c84e484272c5c07241cd8936128424a8d6c8387193c60e40ef81de070c212916d036e43ea0e1d16b036e43e2077c40d081e43fa076c5790b8503a61d783a706ea1eda033cddb0c9e357a005c041079d001e2be95d08007000c097834906ae019c003800b282a136435a400b8016000caf4821301d219249da40e981d2001c001800b042657a40e185530a9615649da864b0a0e356c6d383d31b0212442e18dce81d3084c00580032bd20a2407482130016000c31081d301d903a613884ed01de03a2076c0ed1e961c640e642898c8619140e680bc84e3002c2e98213800e019c00186210a9615641d882da81df019c00184312a8103a607485530a96170c2db8dae81d31a8400580ef00cd001e2a980030c42019c28793ad0ab257a400386490a0e002c3f6876107761d7c9e3960517b2193457380e91ba203be05e822501da12147af8f9b1f5e13cc0bf8ec681d3154c001862100ce143c9d685592bd2001c324850717b2002c32687ed0ec20eec3af93c715ce58146d280e901db3e9c7f584ef1f7903a600580030c42019c3f680070ec20eec3af93c72c0a116409781c301d209c407740e9860e383a05ecf391ea613bc79e400780061fb43108067275a143c005864d17b2001cb028ae7017a3ce47848f4b1e7a084c2428f311b3a0ec43f28f4f098a3a8205ec00317b2002c32687ed000e2b9cb02862100ce143c9d6820f039a3c5478c8f2507621f942428f270bf63a72003c0030c42019c9d6800b000e3cf41078f18800f000c310800b000e03a407687e52769001e2a980030c42019c28793ad0ab257a432085070fda002c0038623025e0aec5ec81c30ebe1d6c39580bc81d3000c310800b0ebe1d6c262872b01d1073610782251e1903b6750820f1d3903a67a7820f1e4d02f60748fdb1e9e1a3405e40e98bfa03a437780bd0ca21a3444f8fa31e4200349d2806d286503a679c8f091ea601b4384943327ae1c9205ec6ef1b7a083c4608f148017019c00380032bd204bc3108bd90776154c1a8854b0ab202f4005843d08763f147cf8fb705e6394c07483b10fca0b4c7e684e51d5a1fb4262868d01da07343208fd10a0e13bc0d28bb0839b3c747a0835b06a20a4c7e486df04ea32f2076cfb71f3e1d843af85530ab24f1c3248fc91fa2141c24284ef1b3503a60338003001610f47a0843b1f6e02f47cf95e90c420eec3b0875f0aa615647b3820b1e3a4f1c3248fc91fa2141c459400b80ce02f400380032bd204bc5ec81c306a20d5c9c08b9301d2002c7d18f9f1e723d7c34686390c7618fc7d38faf063e3c5436f82f51a25002e0a484bd05760d242a983570ab20b9ca0a80ed0c76197c283868d0fb63ac40058fba81db3d9c7a08ead1f6e082c78e864900163f42074c00317264e0403386210ab20ec43f2818b294d02f600183c30862585a033c003017a03a40339615000657a47cf863f06b9019e07480bd09be074c00186210e32193403340e9800602f431081d31022384205ec0030c4203b43b083bb0ebe02f49e395e90c7e001c14481cd1e8a03a47a54289800e3f147e482f31682394a0e6c22701db1d8400183bb0ebe188405e93c7000e387471080e985e6121408b8b34817b000caf480bd01d2381437786df1c3218e471040e9817a03b437786df0bae000c07495e881db02f43658007000657a409781c31e8a0a2422c80ed039a3d02076cf090d961d6c3ae86391e961b6c2428f57094a16c43db40bd800e000caf481c3017a03b414d8f451e820bcc31c8e3f16823d2a14dc1c3000657a405e80ed053603a631c80e88537001c1068f211e4a0bcc5a08e3a81db0d6c1a88e051c02386431c82931c42121413a8c970ca632d205ec64d0006019e09781cd2c15001e001862103a6001c03380bd053603b4708429b9c0a386438c84a681db001c03380bd1c3238142538067000e02f470c86e3000619c431083bb0ec21d7c9e386ff1c4212146d940bd80ce000c5ec867106b60d2413595e90a0202f4322829b1f3e03b479c429b817a000c5ec867106b60d24135829b2bd2191403384ab090e122a255c0032bd202f4320864517b219c41ad834904d614040e1829b0956032404a938089570d441ad82910692154c3ae83570ab2208421d850709560c9c5858af916722cc40f8873d1e5512ae0bf83a6817b000c5ec867106b60d24135806709561bfc05e829b05622ccc0e180951a990a6e001812f00aa0eec1ab855903a60a6a05ec00317b219c41ad834904d6140405e8fa68a03000c5ec8431230203249c040bd80ce19c437f84ab00062f641ad834904d618842a58559017a10c421d8f9f1e723e6c28082251ebe0ec43f28fab1d4e13942fdc4c51b39140600180bd086204bc02a83bb06ae15640e984891cfe0a6e037810b013a4f5499f8ea30f8e049a05ec00317b24e0406491810535019e0018bd90ce20d6c1a4826b000e57a431181c30aa60d4432693e50c7218fc2808293017a) (ReplayFast.packedGroup 6 0x16ce5008aa90e7a29fa152c3bb13ad03462f785e901a216cc54582a50f8e1ed435444aba64e551a004c0090fc50a9606882a50b662a2c2eb868d0032178437b83bb077e15ec23a90ed0bd217bc338803509561b24a08836f03da0ebc4b086f50fb60ef401085392966062c42780e529ea2594169489f8e5a227a152c0d10b662a2c3da85ef0bd20a94a7c94730d91259610c8203043640c2152c9650bde178400c802701b61a7449080d10b662a2c3da87db0bd2178408b82a50e09259606885b315161ed42f785e906ea5044a4a86c892c316cc54585ef0bd24cf43644955804200bc98a834906b6000c1324951947a296c2478a1e929f14e43ed4941a3e60824918493d88be42ea493c18b02120452482c6f9075907fe1b881fe91ff0cc4a7048f591ea28a424d8a1091eb124424a8a088b6716cc26c48bb86964bda456d1a723c6083c8c947dd94421e7c51146a985b61b222d9c0d108d61a842f785e9077e0eec3ee85b308e63dccabe84770a8a1aa449088ad129e25944b086c90bf624b4abb87bf11ce1f7c49e48ad924203442358545038a029c2f785e9115a1b222fdc0f90bf522b61c887bf0e0e264c4c0897126564de2383c0f903811aa635480d08b6703443ee846b0b661c1c456886712ca1e7c4b048ad8e0e03443ee88ad0f3e249a456c0d108d624aa383c7070b66034434686710fba11ac35088ad10ce24ac49388bb11ce4bf42b4876d06d623fa45dc6a12aee23ea456c96512c224c4496856906d6228ea6795768e0f16cc06886f50dee11ac2f785e9077a0eec38388670d92252c07c839d092a250422288a303751c1e2d980d10dee148c47a45b381a21bdc33887dd08d61a8451686a90e0e27142d988d511c622b44958787075e0e1c1988904915b034437b8a2d08d617bc2f486c901f20e740dd8115114705fc1d7478f868a0c44148470781a211ac2f785e90042249c1c983af06620eb4364834501f23ea2354c7dd08d60746554879f1545034679d875d03a203442d386a9033a140445646a9914612ac2bc875d0a0228643c785d70b4e1f1c2f9853901ca0e5435487950e0e0dc445d8955153626d451b8a6d078e279a45dc49d1479228e2f485e1077a0eec29c8657016203923c7c5ef0bc219c434a857b006a12aa068cf3b12ea3cec545875d01a21e343c788a309bd1e3e3c78a8b1176261c4ca89511489261e26f8a8a91772a2c26f83bb09d624823c7cf3b01a21e3c0e885ef0bc21a5c34a8371151622ec06483a70316045a068ca8b0bde17844c389b90d2e034434a49879e762a2c2f485e1077a0eec4c389511166128432c8811902203924c3c987151526e61df83bb2afa137a3e4c3750f911b6e36d8a9b137219f45214a338062561a4c3c5f316be261a4f8c18909d1254679d85ef0bd22542383c52f239250aa337c7070cdd277e001826693af564c95141ff8d0207fca70466f8cde22d22ecc5d92bc92696001835b0692099a068c3bf077616240688474932b17bc2f083bf077643b423a84770b0e1a5a4c3c8f5038a23ea4bac3950f4e4d524a8c6c3118b03e467048c1877e0eec23984de8a3755248a1851a917711ac48d8499122922de1578fd49167261c0e28954915f077403248ad90ba214644b8850914f025408a446b92421eac01085f3004e52cc45383af16be1aec08481150316188c23548a78f560e544d887930b56549a451c19b0b124c52450c7ab2965227e1dd83c111331604274439b873616bc0df885d062a0eba235ca1f0f5600842f980270ba6025408a853116be549c235810891231ec45d787172a961a2ca9f858b06fe17842f98027111e0b6c5198129128e0ebc291949507020e3c1948f5909b6188c2e9899d1382288c4f889d712ea0d8c1168759055206648a6486b818a044a3bac37d0d161dd23eec5870fb9219e1df83bb0b12031c23a485b85423d2242bc5e10be61cb4398858310ab1ec4345958690a74f4c16441b386fe06ca428c5e90be6212e3a8874d107f0e8419a4811812a111213dc58904f517f68d1918f041a40821d5c3bf07761a4c064934486ab0ccc1d740a9812a0652004c7db01524c541a3834f00120d540c483aa86ab0d1c1aa833305cd0026054931507763e541e085fd1d6a13a400445fd87763e541de8fb103360d3c0158019030e05f40a78e2b0a6e102caed40a986ae0d2400180a9101e20440018f0507763e5c1e08eb709d217f2408c0031e0a06247ba82c313d9203e175818905c902a61dd8f97078213840548fc08fc70efc1e08fed1fde15823efd2fd18991f761df83bb2ae91f6e49086b10ba70ef41dd85d28f8f066c2bf84aa8eff4bd434b41d183a21d062f085e90cb11c962d285068e331e7455446db8db628dc33f89b48db719e433d89a283a3188c0e846cd8436080c90a44a5894a491235ac5a50a111ac63118a1e8d0749248cc824d21491a061c893b28c4f56d49b446238c4e188c20c83bd0776103421292888ca315149774627880617a42f083bd0c4e194432e92aa8cef042c1344651877a189c1dd841b250d189e20185e90bc21974313464b86e25252313c3bb081e101494a46238806187e2f485e10cb918169178415085610849444603880e104c82c45fd898e0b1c4ef45fb873a07022ebc57b2b3d07467178a1e839f073c0e887c28ba7025422145018b7e))) (q (ReplayFast.packedGroup 6 0xc2808f048a3700240ea87610ebe104c2038fd31f2e18fc30985f689bf000c78284df1eea140610b8f5689bf3d5c0018f0504320614716448b8962149c270446b83ba09421ddc009016e55521d5c009017e53aa137c00904de00ba0e6c1cd16ee350a186c459093612445bb8d4c83a303e4acb40d189ea3fc2015c39d2601009e2d685fa804317fc24540199e960864710400980420744010802b12420dc41ca83a700122a2c1dd830d0bd2178400c846b0a364bdc3d788b303d619641508f49012a062c358402187760024545851b061a0eac45989d10a02034401080270212137c15090ee89bf1a943538a64875700ac490830d00122a2c9fc87b70756137a280c009151627442d981b5038a140428dc921061a00ac2f785e10a3516ce06f85b3131916d61b681a68b6700ac1b88921072617441d3817f0229146e062955729da1a5401585e100320bc4134833303d5136e2d784d8877b0e3c1de44718b2a265a235c02b01a217a42358391046223fc71e446b805617a4010862687830e44998430d861a24821ddc02b06e203442f4802107224cc4868884e861b00ac1b880d10bd243441868391046238f2186c009151611ac2f485f300560dc4868874d09b61784010801907760f049b4830d07262cec1d392f70b6607ac42b851b0a8a16d423889f109c116d691491ed040649b228dc5e90bc20eec0df94c51d6605ec2e984e70cba146a186c02b0042009c186810910d5140649680e71295136e01580d10d161ec438044d98f4e4e4a1e5c79f2a8d0ef61968c4881d703ac158c2b1042e086c1019208856325041028f6883a303446fd85af10a104061c593e681630e543c9402b8bd217841de802b004200642f983bb004e040405889212aae025422185310a6e0ac4a9f846b0e561d2c0f483bf061a0744a6d92650b660f2c238caa313da1c7c53943cba4da47b410c908a877f0dbc45d880e861b002465042b181620eec1de8921012a1d0422241d1872603442f480f9052e174414a83450a0102c650f80b100122a2c24a84a114a902c60808009151654fc23581d101a202c430f86fe81630ac41868a1f0c46002454581012a7e12541df80b114bd0efe0048a8b077e0eec23a85451296071408b897d03024f22058c30d0ce2002454585690796237c3e78a1f092a00d408080b1014e11c498a8009151615a41868a1f0c460404a9f85e10be626a44a5836b034e0714094897d072616b497b889f0a750f2e3b689c506d624c2158c2b1143d0c360808a1f10ce0ac60048a8b092a2452143c2870619040600484d9151502c60048a8b09b2002454580b10202188c1a4855306a2152c3ad875d077e0eec2398671056226745108a230fba28441b585690eda23544718ebf13820f2c38380e48797002454580b10202188c1a883490a960eec1df847312120ac66a38e2e8163152c3ad85ef0bc21a5cacf80b0854b1edc1d6415980063bbc77384c11df904063ad85ef0bc2152c1dd83bf02b211cc34b80d106b60d242a9835100122a2c2f480210be6009c26d8495054a0ac408083cb037e0a4c280d0df074d0ac61dd83bf0a96140423942a581a20ac4152450186920d441de83bb074e0eb437d88110aa60d4475944db82b20d242a9835100122a2c48a886712960e9c0e28eb312f905660048a8b016217bc3ad85e10d3a03441de815909b612444d18501048e3ce42428f4a8a03000c2a9854b01a20ef41df83c11df61214a9644db94be28a433f89a882b3034437f80031dee3d1447a843f04323872058c5ef0eb6178434e854b1181002606885ef0bc20ef43ed80090f6a1ecc2df85bd01621a5c2eb86db00c64c547d18fd7090a295436f8f44816302c41b887db001216f42df87b502b219c401a931506a257b475987db129e062c2f485e1077a0eec32b85d901c905664aa85d702b20f2498a40b186e21f6c00485bd0b7e1ecc3da85ef0bc225540648695079214040ce834f01620e9a1e4c35b13bd02c600483a30f6a1ecc2f785e10fb616fc2de895501921a5406883bd07760f244d2933127d614048dd87e1016224e21e4c7db0042009c49340098fb600840138921001253e49fc8109075e062c08a4009801215f42f080d10afe15ec9ca85ef00320eec013869d01b61c0426d86db218216d495440098012001c3ed83550a6a44c2081c40f08524152004ca5b0b8e16942c7800902061f6c28980d1272a17a42f985350a721d2c4ad84810b660f2455444818662527a1e4c759032e03441de848114ee2a045108571079112063ac819701a20ef42bb8a73143e29fc1e4c3eb095a4af427b848110f50a9606883bd07923e9a004c0d1272a1f6c2f485e1004200641df85f3077614d429c872b0cae136c00485a90e3203941528951012e1d56064847489b7136c54a471981a24e542f485f30fb614bc3a585ef0bc21a5c2eb86db001a52cc2d946a983120eba26dc7191545040e2f785e106e64bbc354810309b61dfc34a44db8fb617842f9800709b60eba081c37328221d543e386a9123603449ca892b0042009c08186af0fc6245447d8891120523ee06886e52215224607388fa8fc71a9435189c88f8f1aa4aab92df0bde178434c82ab0db61d560cd80d1272a17a42f9935706a20e3c98a85a50eaa16cc00646a981a217bc2f0889112424b7c433869d0e01) (q (ReplayFast.packedGroup 6 0x3b8200cc01900823d040348041000602f677082091e1101a60208019017a154c1a88f4102b201a4410842903163812034c55306a21fd447280690622576a0acc64503e63cf421285530ab239c40ac90df1e723b04284955c817b006402080bd1e9609d479c84851a9d09d605e81598aa60d44a5695da817b507c034cf41081e3ce2020c75f06a2152c3ad855900820bac02480690c32547c0c2818b09ca4bdc396406985d601a42a98351298901a603480e480d7086c03540698032010417583cf00d20d6c1a880bd00e601d40378275052202240ac827315ba091caf78fa282b30d5c74340bd8032010417580bd02b10d5e2078e7e84eb3c742078f1482b30124034855d0aa60d442a583570ab205fc0c28097024e062ca62815908f20eec08595a701de25ac14e896682b3152c2ac954e817b0f3c034835b0ebe0d242a983510eba15640bf818b04ea118c28080bd05220564a86850b21a24ca2280c4251e31118e2a98559297e142c46542758692434410194851e39056637f960502b230ac65a8511048e122474541598aba154c2a5855904e656fa05ec35b06a21fd437f829302b2581405e41598aa60d440858158817b15742a58479017a314c61582751fae118472d43cf80063bcc1e7842503163bba1e7c55306a205fcaed42eb80320f3c175821b079f000c77982271bf907ce3b0875d0c8a0a3c36440bd800607cc05e8ef683e7091c1228e5680d3000c1ad834904ca4c3c1e440418032000c0348ef3008207cc175c2191c3107ce1ad83490006099477981f300d7080c78e4041803201a47c18041083a106470c818b1f6d010600c800300d23bcc020806b043238640c580031de6086470c82031e3a0614756807303aa3e0c1ad83510a9615647db84e3098631141518245053a0bac7298c990dee118c14b42eb9f6e1d842a5875b0ab21a5c7f295a91f9a13046aa406980d20f3c17544638012010c1ab8559013a173a1e7c41b0dde000c10d820f1db60614a5f8e991e020f3c777855306a2118a175c2270006086c6fe42138006083c10d8eda83e7002402183570ab207540c280730fd205fc093952482b353149f64041803201047c180698006086c7734041803201042a5855d08e601a4001835b0692099c00c85b31de501a62a5855d08e6000c1ad834904ce106c001821b08ba310c1258e37044e083c6fe8b1304263b6a020c0031dee086c7e24019801201ac001876106b61d7c1a4855306a200640ea863f286e1c8c2fb865f05c2503c2fc86130df2099c03480412bb6152c2ae847303e63e1c175875302b2118472342eb991a507c7bd41f38a9615742398405083a07cc70e88bf1f4507ce22e8159283e38420acc0030ea6315412380bd849638da020c0031dc23d2c7a28f351e9e3d4c0e580410cca11741d9862d0e12222c9bf8f7d07a2107475081851c0901a600c863f00d6197c1ad86f906a20a5c0fd834921a10066035876106b60d443ae80bd003218f43fa86f905221b0200cc63d0aba152c2ac8069289e0b84a0784e108e6006479e8f451e6a3d3c22e84190982350200cd44f294a0d6c1a882930a0200640ac8419083a38520acc2eb0ab2152c27080031db6056413a8c988033000c00c8efa80d35804a05863d00060d6c1a4944f05c2503c32e82670bf2146c2e98efb1db63bdc7808ebb1dce3bf413a86310cca01a41d981f28ba7152c2ae847304063c8478885b3848e117462a451b8a961574239835706a20c9c7848f451ea63cd4760845d05f6346a280cf11041a383205ec0bd0316000c06882eb1db608346fe42eb8406086470040d180063c2477082071c0902f603580d1017a0baa26fc4df0a02330c3518cc68a031ab43538dd289bf36ac65886a51b4902f62ac85530a0e000c1ad834906a2197c37c86fb0526099c05e84df1e323cac792840d090a13bc6a440bd8ab2154c2838f3d017a3d2c20684851a91137e28084de8a23000c77d82471fad14060018203053a3bbc78084ef081a326a26fc00304063bbc77d8f0109de09d461342eb9e2a000c1758eea81a3000c2a985591dea175c18a850901a23bac78a82eb84063ce2068cef5062a18ec7b78b2301a20bac10184051e210bae00184051dcd03462028f3480d7000c78282eb1f6616cc7e984df1d6e01ac7cb860d0a363f0420388f7108e4e940688f2d00da2254a1984ed0bae3fc2068c50105d63ecc2d98fd30a363f0426f8eb700063c140358f970c1a101c47b8847274a174c71684c30ab2152c27194370a2252fc76b80d11aa5174e0018f05040e515479687231fe1146e0018f050ba638b410c8f5680d716cc7e980031e0a01ac591863f0bb101ae00482eb1f6616cc7e985010c260c3c7f8863309be3adc0018f050ec21d7c2a985591f82141c277851b00d6285442c85f70fee18fc796820700da38b40bf8ed705f6517a28dcfc105d63ecc0018f050a36176679682031ead175e3af875d0c761d2a288c5530ab21442035c89507e63cb403594371dad1446a1b87230a21174e0c585008b67000c782821b1ead0bae0018f0505d63f4c10485b285d7137c75b80031e0a0d242a583570ab218f4a078fef05d60b1c2e98f9709d2131c67c45d380123adc0018f051fde0b1c1ab834905d61d843af854b0ab2184c59185f71f82139426289dc8b67507c79645019eea) (ReplayFast.packedGroup 6 0xe541c78391153e262428c8a8713fa09d455245198be217ac3da86c90e0111ce267945684eb0e54109836b072206644f489cd045a09363ab8381055221044778ebf14ad0566543898901a307144ab4025804a1d6c1a483ad0be2034413a80bc81a300943ad80d10bc617d439689b706920eb40ac824d038e2a1c3cd80190aba152c7058a390922295a126c75b0be2074c77e8f4f048e3f6c13a821b1f99084e3cf8aa482b300941a483ad136e03442f185f5004a1d6c396855d0a9617c43cd87b500321a5c109889502b22a5c23983d30dd2071c7a742138bc617d43ad872d0aa6152c7ed872f038d056633d8a9081a300941a483a702b217ac2f1865d0cb200942a9875d0ab207542fa832d0e9a084c4db8aa513fa1cf453d824d163e0342126c34903aa075c14e89cd120a0a4a109c1d503a63d4c78082031e55056601280bd83aa074c03580bd1e8101ae0ea81d3042601ac779402582b20dd40128333074d00960ac8811002e009400f81d703b20dd41af802f01b654fc2a680350ce21dec2af85eb0bc617d4398824d0d8e0f4c817424d82b2204400b8025003e075c0ec837506be00bc06d80350ce20aac448819d049a24bc4d78966849b07540e989d903a600d41ba83a70a9a19c43bd85e30bea1cc400f802f0abe15540ce85eb021640bc1e9941510424dd40bf94f301de01940ee896e82b321ac44f88b306e60dbc0c283a5136e05642f885eb0bc617d40c5872d049a071c27385190ec21912126c5e30bea1cb433885eb002e074c012824d01a6025432e8705117e19ec42b89e4917f27bc42bc1dd11811466459836f113e0e944358373136e05642f585d90bd651342f1818b0ce2005c38285c90a3216041f28761812a247228cc5e30bea1cb4198818b02fe0614338851908f22a44543855110ae19ec0e294c5131d14662f5944d0bc6005c2fa81d3004a034c08580950ba20f94272854f09621d4403282470ec2129441080ef0a32260a459c89f10d6056433885e3002e075c00f85f503b200941af855b0a9a066c2af802f1122036c2398333030a1cb40c58095294e0f9244fc9b710d60e9c1b98159153e19fc0e981d501d617aca2685e30cba19c400b8025012a034c23b8a38912b225454b867d147d225633f867b1469093644a824d0496468a44ad09f048e42a2435c15910d622541b7889f0bc607542fa81d30e5a17f244fc1d503a626dc44f8f17048e40941069192913f1d9454f4895875a21ae0eb81d910d60d7c0e981d513b121ae1d2836f03aa17d40e980eb2676074c0ea85fd01d617ac2f1865d0cb2527c54385b710d614dc0e3c1c7153d21ae0ea81d32071071e44a89e882b300d498f81c710d60e942f885e303aa074c075815920a521ae1b789e9075e0cc44db85f10bc607540eb81d303ba27f4435919f1e9245fc34b86f503e2227a435c1d503ae074c151829d15222734149886b203e404437a820f203921ae0ea81d3041a089c8c486f5231517f62fe886b23fe081c82348a581f20a420e3c5eb0bc624744528035263e22cc1d288bf038e26da2dcd1252256083c89d41c7831607540e981dd115a172454385b9038d236686e9186918307540e988bb234522b60ea81d3115922fe1b789e89177477c107918e916724740ea81d301d617ac2f188a4913f0a4c4e648958e3e29ba448c017003e00940cd80d3005d00c60eb81d906e256cc018835e90f70e4c1ba931e90d7086410190348b830dc400b81d703a600942e095b290cf15eca6948598be2178c97a837b0d2a56ca42bc95d0cf624ba428c851082210748994851a00e101480247eb8fd644548e1481183361d6c1bf931e901f165c2d185a11b611fde52b86a315211fa61a0831c8fcf18f4a5547e38fc62c5458d47e38942125459947e1abc22b8c575867915dd1f7634987b68c0b52141e0460392da0f9a1e4c6052b621064301905481ab000c1ad83c904ca1bdc313401b8036004406a47db872656123c0c01b00221e023e3c7570ade20ea3d7c5a90d611e4e1ce80f903751e062d4862d01ea06f22f9c5f30f291d161b9857f23a61e4c97747438e8a1d0c2f7447f8eb211fc242883b11ce1e023c9d5d90e821aba3c8c5a70f5a0e543ca425f8b561e4212dc25b04be0d7a3bfc5a7020d1d864d681dd13c11d7e049808d00591d4e20784a3277654423a0c09d00960022395c1c10ccf0d040d8460d97b2135423b45f38c824d3c33385f280171834261800a8e4701ec1fd47198cce190c2f74707871a1e74a8246db895a164427c46b18af6171a0b4c15f02d20eea34ec751202a1d2a332c04f1c360f9c30e877a801300248bc4657801255820b8c00902e1191600495728c67002475546318012391209cc009027105ce00481728c5b002475140fd801203f211cc0090471189e00487e68c4700249b2414d801205320d4c0090351187e00495248bff00246ac45f780124f422f9c009271d17be00485f6805b002401645e98eca131c6bd45e1881e540cae145d980ea53422ebd33d01c9174e25685cf8ade53da2d9c04907c1146e442832103f1144646a850191c63afa231d32714490f3e973850886af1a7c9f984e285d70bac1ab8c2d0cf230d21abc67f0cf633a2175cced187219f46854019803257b213ac60f02b107ce31f8ed482b31bec34b406980c2105446c40418006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2532497ca6b0286254a496ca931bee28ea495c38d125320f4a8247c78f3606641dc83b714e229643da87ad0b422a4c55387c711ce54aa47ac455029923662bb8573128523262d085a30f5a298a456c7ad0b89224ea1285428d9b1b3446c485984b20b623fbc3b7077220ea3c0c07b11911d7e1d58b9101491d1609983aa8e87340c6e1871f1bc11d060b29597031a03c407a814c8e7f1a349a140d5872a0dd42c380d48e33083410c91908caf15bc195862d855251a2311d4ed172a0d74aa5400b801623d206ac00b01a9136600584d88c3f002c3a045f180161e022f7c00b0ebd05a600581688bd7002c38c45e380161d0a2e0c00b0e890eae00583aa8777002c1dd4009801600221a4c00b0cad05c6005817083af002c70b4139801604e20b9c00b02e50756005862c81fb002c07e41d3801625120a6c00b0c4502f6005814c8063002c30f402d8016224a014c00b0bdd007e016800b83aa074c05e80eb001617c42f185c10062007c0eb95b3019200a437d869480630d041a480308b8317040ea81d3017a03ac005801f06e2216437d95b28b8302f400f81d503a603ac2f585e30b82196205ec00b0bd6007c1b880bd0e7d1f268d191ff0412497239fc00b074600c2360c64f23391a6673285571fd117d62a281be84eb15fc2e1400b84ea1b04005427580161fdc00f4213843240da0e3c20d2049002e2f181d50bea074c00f83712b6619c401a88ad00160ebc19982130e5a005c2fe8275038d02be39f820d0432433200bc18b0b91002e00f823d03aa074c00b86991e2e061489681d503a63c5c34c87c92406469c2f585e30cba5134201843f086e490c92b924d001618dc42393a5015e05fc8b2492787164c1a491c0c7022d24862bf81c881db14d407641d783ae074ca41801e923b359c48e921d040e41e248ec221041240ca48dc3c901c90a061168280922b486c8ec820720ed244615487c28a1712c4293850a9213039c59a490597b201442734903a90a57123bdc5870ef5240629694068c67078431948fb80fe4d72328c651037d13362b8812d099923de1bf903e8ccf0cc43a741bd837a06ec2a2866685bb0b7446648f5833e187c90b48f1825e11da460c9bf2051216601488588db7145436d425b8006096a45fc30d03990f4601f83d08be70a7c2f944718f4211c2245c579091522ce20795c28d1f161c34748ab8c224fd2448c5a3282508e61a6823885371e8c14d487b8b3648123cac3832a1d17ce1b58e9a855b0e2c15645d58b5e52a216cc00305b108e61ad823889b316ac3a1879481ab1e9c2f984d880d70df4349948a802f26dc00b80298fee1b0200bc06b136e17541b8801700522734a08839101aa21ea2eac06b136e0dc42ea890110b222aa035c06b136d1fde1be889083b30324762406b86e256cc3388035116622fc37d81d503ae07640e9806b0fee0d7a45fc371123a0eb41c789fd0bd6178c0ea81d303e21f248c9865d0432025481b48b386e256cc3388035115a1b042ea8859124623c44e288d511c624a475f8910915b075c0ec875d072a0d7a455c1d5078221ec2e0875d2879227e1cf835e8bab17c42f181d703a609942ea95b2912b0aa477c486b8a7217223e4c1d5115a1f24901820924bd1f26101821b24411b062f585e303aa074c36086590f921fde1d180ea8f931d6c018c031003d1b061ba83ad0fee51f42f885eb072a1b041c787c903aa21ac4e98a0503e2489c3538a6090d70e541c785f10bd61b044fe81d5139a1a940f892268fef51f42f885eb072a1b041c789cb153a27ec0f887c903aa489c3568a508f932a443fb879b0f421f2455247f7950e1fdc43589888fef286444a857d0f3653943fb48958afa1e6c51947f78f361d6c5528a5714f60dd4a3e87f7263e27341c780e72ade27f2448c68b2b6521ee1c8803090d706743ad887a90af05fc0c5850a817b56cc17080bc90231e7c4e14801845a1a9c46b88448bc3121c2f047618af214d49ee474d8b4e5402397c2030436487a2afc52d0b9114660768579273d08762ca8786836737ec37c885c804b162c0d9401f803e0ccc2fa8025072a0e3c2f5874d0abe007c1c8834103b2074c171851903aa074c4e681f122fe48048f982f7043a456c0bc90268a3300941c885191399084e54f8213150d157e2af80248d3307540e991a7115648da2afc38f13f9093637a91a0803f00941c8838f0bc617d40e9801f049a1d8c396855f133227544de8645853a07748d1455f849a009400f8391139a178c2fa87630e5a07540f891ff0a330a744db43518f3a265a126c025049a0e4c4c4424d849a24721a7c6ad01ce55ba126c025068209342fa85e3153e001c3d9873104eb14d42e4424d950e07142f185f5153e255c2c583370e6209343bd4273855204020acc22d274d0346400938a803f1c5c00f8007004a0e4c1a080d10ef6162c0ac40d18e2e007c003802507262624543891d01a209362f885e3175e555c3d88698803f00944db827523522a7c13a8395071e0e441c98989033227f41b58757038e17d42f5874d0e2e0e040ea801f005227a455289cd055208b46c5824d100e084c543834f02ee29ec0aa873d24a245741399162869f16041a8834f0962122c2d2830484eb0e541c78391072609d45488a9f06d626244fe819913d22a944e682a90f3a168c08042758726) (ReplayFast.packedGroup 6 0x144c534897f125224ac67089f711b229e439e833a9127577c05f80b31316217e0ea85f4877b21cc1de885f1542232449683b307724ce444787f702521d14265889310dd217e43988c9125a0ef41d983b714ea208499c888f0fee029c3a2889310be119424f8671125e1ec4aa548938b3a06641dc83b5076e2194436889309f124b62b285671455224e1d983b5112523261de859d0332144c1d983b9076a0edc5468a6914624ce444787f70ada1d1409484cb10de219443684f911273de40db807b1cf10ef62ce819907720edc3ab8893261a26fc2b1886d119224b446a873502a205541de835513e63a344cd48938ec61d5c2ce8199126a54cc4968155127e224c4f5493fab1a27da49ac51314d2224c4f14873aaae247a395c1b1068224a40dd872b02c621cc0ea492981ea24a2495d59704ae24a6078801e924b0e7407e81ba923315bc4a748938eae0ecc1dc83b70ade1c7c449491387660ee41db85651251241e0ea943084af03d412b433b8b220ee41da952f11921f2c19d910e91b329d43cf8a7890f319fc23240bd817a51da439c5510ebd1fde1bf858b0cca0094029831707ce186447b450f80ea56ec28745f5872617d446947c7892225ea3bcc513151115d60f883028abf50c499c888f0c3e3382289c7c70a2615bc2af87b31541157e3e385130ade15c42b6855f12be29048f380c71249157e28987c70ae215b42af8575127e2364a9f89428aeb0dd428987c70ada157c51d8b950ef2241c48c89128a27144c3d68aa70f6a1ecc3cd857514fa1f1c2ba855f0fee250450e47f78b361d643e3855f143a2a84549894f093a125c4f5891f1476555c3fb894b119220f40a88735077a27fa289c55f143a21e4ab68aa710f2171c2d4858f0b92144c3e383b307720edc3ac896b125625640cb8543119224b443987350e7a054426589ff025a25ba495c7c707660ee41da88d306e604a48e484cb10de219449a84f703321cf44b948798b92144c43c857f0af6254c2be85c90a2624ac4a48599091e291c52087910eae1cd446449498af6289c2bf857d0f8e12744a48a6314ba294c1ca864b075a269c1b783c713b524ae2ba8a2f091e293243cc57f0af6254c2ba88790b3624aa43cc96702a225643e383b907660edc3ac854310e6132c096896b11921cd43e384bd0aea21e44b7c3bd13d525ae2ba8a7c92cf15d44a58a7c92a7065c4a1848f0fed24d61dc83b70eb2166c43647c78f8e29c455387ad0af25262464c3b9076a24d23e3c7c7066e29c23e3c9590f8e29c44c58535071a17240cb879b0f661ed45508a930aee232452c47c78aea5764a43815114e229f44ff8b030b361f1c3cd87cb11d2270a4a5c7590b3624b246cc953092e25222bac52f0ae9208619b8a2a8aeb169413a857512aa2a9a2bac5750b921ed454945758b4a258c2ba89630abe289c24e8a0e8b8b15f43d985c48fef065c4a445758aea20842af894b0fed15d62b185750b8920860cb849312851fde351859f0eb20ed41db87f71192218c1c0848d01be125c41045758f6623644af85751481258e2d29530925b0ee41da892c8bab33843fa85d48f9b1f342464919892e2462285c5a50a1525860a6801f07ba138a4aec04f0d89256e1fc83fb0bb600441f1495787c6122a4a8c5090c8e0bb249dc75907720edc49d494f87660ee4626894d8e3e4eba4a0c51714f924d63fb8fe29263223c550487994e229f42cd877d0eb2157c1d983b9076a0edc3a789ff0e7a13dc43c88711076132c0cb8f91025225647ef93969257167c526492991a2132a41ec75907720edc2cd883d138523263ac83b9076e167c4944573855e0cbc65d455f9256253c2b988c90fb616a4495855f0a2654c42e4879b0f6a25441b68733126a25022afc92b119216a4aec81510fb615cc498852d0abe54c43da894d12a329745208493153125362b988c90fb657640a8892b126225344a7c59f14b125362b9836d0abe1ed43cd88c90b5214b4a9887db0e6624d449589418eb2068c0cb83b9076e21b44a888d5128124ee75f859f107924d62bb857114e924c63ac819707720ed45508a5914fa15dc2cf892d8fee21e427c492b92ae2a9a486c8dd10c21192479c7b527e115ce2b9898b0b822562464c98b0ae715cc3d9886a8f8f0ee41da873d09f915ce29c81df1542253c29c85730b9254c42a8858f0b4e232447993bf02861f1a479c75703320ee41db8a9311e624342bb886d11aa24aa479c7570332239c3fb857711e5232655085730a7254c42c785510a9e253c3ab819907720edcaab88c910da20ec46a88e7152614e4a9885a70aa21724486892b938a19c473287c6921b258c3838948919311642bb856f126225347f48e652736052406486168ae7253c48688c912ae24d42a2875703320ee41db8573125615dc1b6892c8ae74d1c96f80a714761d5c1d983b9076e15cc436885f11aa1194aa38679136524ae3ab819907720edc4a1895312c625242b9892a926b253c46489570eae14e40cc83b9076e170c39985630afe21b441d895111aa239c4a0836706da24ec4a989630f7e265c49a4941928237dc53549578a7225563d685c8919314e446485c892a328ac4a1836d12812436489890d092624624a7c53912971e6c2e44945812a045a4a0c75707720edc2b7892d90da23544964939812a063a498c9431f86)) (q (ReplayFast.packedGroup 6 0xb62400c29f100111fe2cf847e9383269470149bd81be249a4ddc8f515c526de3ac89b6937308cc11a8456936f08b4068c369032e0aa406849b598fa19e464149b396662be43528b38804b07b4028804d0049264e11889931c7926be5808adb01ce2ce24cac9950d9124264848ad693570e1c4d5490992122bf24d6d2572436080c8ec49ab87162bca449cb0105422d42388c711112526a659a849916991b0e4ca86c2934f4e0454182669347089c1069220933b521431f844487b716041ed84e2933736cc66886ad1bd126661fa8658932b08d472c499383d61bdc133493f802a24fa4acc23106e225623eec68d0fb90b6616c82649323183c9d043f587ea18ec286498f8a8a50a24c6cddf03d5262e1a981270bed262622484430c264ea2330c5df0cc1261e19993b0930b191c9f7498380920114271407180e201d4a794981a83e4b9c191497f879e003a4acd34312b2099a366c6cd233647dc104924e92fb4ee4135497b8092573a2adc23106e253f49a142018bb608022acc55b0ab118163fa86048fe3067c3f84977a5a209a24b9cff5041e3fca30dc26b0c3609922acc55928de0d7a4b8c52b29e51da6ab1876892df151c6fc496b8962141c03f941a92d331345e44967966a125458e495f8aca2eca489c913183d25460b385ad12a250124acc04d27b5254e1ec8446929f01248f046ab99ca1aac6b1494b833e3e624a4c04900a6063a4a1c4490886184c1f3489f8eba08c444f49418bb6177c2ee82b9273919ae33580a308ad24fe15c85e7109d24ee5908491165d003e2a3800e926b2cf45a9871f160924c69d5892f825e111a496c12f119a1382495d41f0fea4cc2485c16b1215247e2988eae921b2b5c0e28abc91eb24340e288f51579246678182e09227305438f8be6921b2cec56b490b82c2007a482cb530f462d3247bcb550f3e2d4a47ad2f511b32ca42488b3491a34bd444dd1b5165114462888c4c912717dc1af488b91162d5c3d18b5091171e7c3d08b4e8427084c8c94879820e489a354c6a90b9114ce1e9853308851a6672f8e650d32572c47a470f8d4e4fea25dc70f024612ea43ac7b905250dee6e9917d1a5d07061ce823106f6032c328892501fa075479981c08ca30574099865090e73ff4485486f8bbe539a432c07102ed217e75983ae90ab4aec8db483d8a7254c2410cebf1b4d1eee3dd8cfe87ab0f5423b47cda7fa226a05dc0bb26911f1e9938c4c817302e442f47bb8e3e36fa3bcc7ab28591dde5b681f1171117b62f385ed0d8637ea065c13f0196577a395c127003d1b6e5e08ebf174d148e29183e4827304e4445469d82721eea32dc39106e208c4a2d94e0888311043238e128bc703f481545938552532a159c2b30d3916163cf8dd68adb164c6d5456398b6077467742a586e60e44152455f8f3e375226dc3a10eb606741ba84db0f4e2d7c145946310b914feabf81f900fa174229ec58b10a9148e00a84ba8a2715ec45845018f56148a27ec1e525c62412233c7b505b50ee61ee90e2876f0f54acc43b38c8e0eda09cc1390ef207144c5891f167629f452c83b9154e50c4670815101be0ecc3d5849915250ee61dc81390ef215ac0cb883d127627fc0e889ce87970d344a343b98b761de21dbd35d08020ed603d8466876716641dc83b5076e217406e87350d421f3427e431786ea1e9c3bb41398a2604e4544427b8a9e12d40a380fd038106f60de865884bf0fdc22140cd8bc6136412f839f0c861b0a05dc0bb019a007a0dec6110c1e23da0b8c1af2af20d0c1a080bf01660cea063c27b018e162472681330e5504e62db81bd12b214f43bc856d14fa247c0b88373027215a41db83b90b2a1d640cc886d11aa09ec0d580c514760f2c24889a682e304a42b485950eb20ee41db9557027206d40cc886d0abe235441083cb02e2196c2b14171aaae0c5c0298e932aae0f9c3f689ab0c32031413441398ad20ecc1db95570272577c05380c5017e05c209cd5570ad20ecc1db8139014e012c0628171816605c44bb89690cfe24341e541398252555c3cf93470a8a161429f897714560e4c43e80270a023c4c07881388a7f4d1c3e385850a8a04a43cf839310fa009c78980f1027214042488a488a03246429f89db13761404437456d92b224c40de8a7d0a7a1d643bc8595025225640a18b3b0ac729c44c581991225157e1dc83b70ade234429fc3b3077215bc265453d92b22a9c3bc891f077a555c549849f14750ef61ca87ab26ad06f64ac891f066e06f219dce97125207540dd41bd90e60ef40de9339111e05d40598133067614f429f86db12fd14fe447812907660ee41da84cb10de2194a97853f0f8e25da29fc88f026605d42af892b0a7e1cf44f9849113e914fe5318491148d14f64478133025205d428983b307720ed453489850996157c495886f151e27e4432859b0e7a13da19dc513125a29a42b68a30837b144c0de85630a7a14fca99930d126a2a320dec51307660ee41da8893025204fc09981bd13222a3453a89291256132c6708a0310de2aac432873d2a5d06f64498133027e04a41d983b9076e1d5c19d84cb10de21d44328861037a029c06288c912ee21e44b448c981661b6e49481d50ba106f60a08133027e144c36d898513c606f448c817b0f363cda36dc133027e0ed436d8151131606f649481bc8677) (q (ReplayFast.packedGroup 6 0x1cf44e1887f09f523c6064868d11e2076253bc75d072606741848315074a0d7c1458dfa94e7555c538869b233d0af62bb875706c602ac539954711aa237c41b87cf057925862c0896094eb05a412983ba92e725cc1068227214529ce33f80ab1f9e551a538c37329711bf60f38ddf0df90e7e3d586bb2a260e7c1d79495068a5454a2282928e57023c0c2872a8dfb559491186fc849f3e141274a6fa802293a536c22d124d0b46626871f025a0b42535c365045a21140ee867b290129a6a2085db2669299610a90cc857f0d9c3ab82be94c7206446e884494c305547ec925094bf057ca014a5d81ce1c3a4a5c94b2042477c10a918e94b741ac83d840920b9295e43d90ea94a311144b6915694970d0c0934015802a00440bb4a338bb6079a4a5c94b0412088481a494ba43e081c83e487b8832109421390588123004c566408b8122022c00f406b80d60d341be83a6863b55fc707810e85f3146c18e40d181a20a1417c48538112097e298825e905709a413581e1069a08cc0ea81bf0376153c07a813513150be617c80d10d260324134931905e21e261d881168d170aa43c493e329950f2e2ed932d1c790be66ed8d89092636ba142c7b1075e0f2c3454251871a1d6411686ad01ce1f0c17c828481a3034412888278f620d523ffd0d703191fa698189e085970d8c116887a81a331d468180d10b065514128836327b21ec41ba83af2a7e251ca0889752b0e43445ac955b06520e043388bc30fd21d6416582a91996362411680ab03ba352a165c7b10b06561c33893d906c62fbc647822d03ba0a74127881310360b2c69047e986c634dc60d8ccf14ae0aa411681dd053a3b7c41c47c594ce036c0a68ebc8ef703ccad042b586861fa2129c2b5026e5422068c25104a61ec41ba83af2a7e251ca08897521a20ca41c08d0317861dec6658759045a34d46e180d11b111dee1b18d371b8a363415481dd0ffd0dfe4a583ba84a709442c5837f111e4ce409480a70f620ebcac3941121a20ca43388d0319960d8c69a82a9149620ac40c8252847f08fc42940e38776038a1ccc39904ae29740dd42cb87161f12128cddb18ea1deca3e879b06ea4f3c19490d10f7e0a8c5288d031a6a0d8c0ee82a91b5e4d04473934b104e0b2c16487170252223c5e18a33034a160caa1825094a325d46f14815a8024354086477b98ea332c3bd8333075e1e6c1ba83a707260c1c6118de31a6a30643ca93032af51dee63a8ccb12ea0dd4681877b2922041c5288a3e8ef71e6c52d833112ea0dd40838a51147e009497195650ef6205252dc375184643441d383af07261e6c63a8ccb045a378c3528d0306c6296a52ec16f0776044a52dc759183234d40cc9577071a55aa40ac29f1e8e296c40a8a5d268236ba52ec8e713a6339c2498cf0902b33645c58d191a420d8c055867d1029296e6c684931b6129664e988e6902b167c40a4a3f854628fa528ca511dca333a52bcccf03e234da52ac4db19c1294e29b8e4094a31a94a174a4f971e559423d4a4d8a6e0f4cacc40e388ee11e41ee8455003d021e201808681c3038c0708cb294970774164402586fe162caac802494930254728495192a221f24c6c98d0dfd1ffe9c5812d0ffd21ee356887a948f05340c74a45ab9a069a521c39910450ace0ce8ce10742217406e823b056526f611888c08b1f225cacb858f13792906295818e940b08c450245ff827e06b2062c0c50bfe045a51fc1dd234126664cc865e947b566c9c34a3b84560a4a502c1d1073a281251cc089003d28de053880c946b16bc1d08fdc826b04d40a2801e9437162c98695452a96286c5d74a339a0604b46e14641822e299c04e810887374cf49ca87910f5a19048a3839b0ea1249e2d1892694633c3caa34a2f86da166c49f4a2d8d4a228a493c6ad01ce249a17cc2f9112109de15494a304ee3f2a515c0df022928a63da93f8943f287c1fc4a27a35e4e343824a23a6ea0bb4a9c4a1f8e46287a510d295254213cc8b44a1f8c86507c14a4a1d889618f422141ff83fe4faa488c3671221286633d829b27fa11aa4f1c237003d277e4ef8bca88b7235422d88da8b0b08dc4f1455f8b0a157c6ec4a098b5e0e847348ce08c471244504430b877a0dcc1ca819b0eba1e9caa5888f267251f46118623288219a4058835f061655c250ac21923b1011e02381169423179471e4a0f90ba21ce43980dc9413127c6d242b38c820aca235c2a308d527f647189fc940b03e47d687929403270c5008b64940712445b54a019d7e2eb24ffc7930bf6154c07c839d033a1a049b0865b00fa1ae442749fd93862fc24fdcebf1a4915b62c8856c93f32f743568c0e93ef12645cc49f583ba0a8c33d919e93e71e846c749f183ba093a4f7c2a303ba467a4f2c49113c927b607980f7003d27ae6869547186d27a62488c0e93cf07745e9413b86e655e409d83aa93cb127c60649e38226045402180da93c30e0c0f8827c93bf1e845e349dd8f6e4fe23bac1f103ba464a345c7b106ea1dd4345826b22a2099a4edc49b01c9275e33f8dea93ab124424f8baa93a70e2c3ac94cc93a34dfc09c49cf980612645ff49cd8f564e624e5cb572a8e2bc24e4c6790cfa2f5249fc79d29a91c56008893e8c1300fca4740af815e1c52140c29f0501143e218850e87a318241e842d9a9c208c41c8921706e2) (ReplayFast.packedGroup 6 0x15b46628c9109b632da4b4c393155225a42d78ce128623c4c078815d03aa0eeca9b4969821e075c59d8ab710461b6c5d94823821e0e4c19890d10686208a36dcbcb0db6239c97e8968956f54fc5594ab586ea4342559cbad09322f1a557c1dd03e24632554c10f16e5174e28a85d289b7136c4e149f783ba2d72087c58f0f2603e40b1815d021d27564fb89d4821f0eec08749f981f2163c08a49bf893612545ff4145812a045408b80f701e6285406d804d0f3d024e0a2809303291fa622b8e6a8f3f16dc80d470f814a26fa035cf6d05761efc387836f00d61e7c7c090d117a630845f889f90fd11e7e035879f18392a9e5728adf15e24d04575406ba81a01aa3ffc0a5155603dc1dd9537003d01ae359836f038a06d415d83330f7e1c3c03592f721a20d2c55387ff15522e1a3ffc2bb00d613b40a487ff002a3f52554c1c5176e0d3c5d24aa7857601ac0e28a7f97962e3427dc15509f526d64da8c5694bb04d41714a3798de14546344a15a90a213c31f8448937752144dd884e93c714c4a5584448b1f1e4c0b1815d03a203e41ce808f0b1d277e0c094308c130f449a98608939749bc846820d245508568ff9047042a4972121c2431389029611b80f308aa02dc05249bf8116045408b80f7077526ee324850c9347126469c4927a5da1afa34bce270d2d15b62ca856c91ef4dcca55482788224aaa406c39d1f5a06ea3e6c7cd24ad0a4678d89a32942497a11cc295052218e411c47cd942a41da2c7c9e31f511636a5a829505224cbc99686430471157e03f83b2859f304c14d8bd080d71e240eb836f00d60b3c2af92f716860d344df948d182e07145ce8491174d157e7c088270d660c1c2af8c17038a2d845df8bc117120dac1288ba6859f01ac3c481d7182e07145a182cf137e2ef2167c2cf0b625702167cc17038a0ccc1678c2316c22eec4ef8bc1045a0a7c4938ba680d71e240eb806b06661f344dd858d15520714445458d9f02272c47b81c509222ae44e58141101a029c1b783331f02071447a858f09221d641c48199166e1634572458f871206645608af10282203411680a70b1d272e0e282cf157926ee0eb89e8920b075c56b47cd93ca07143e683331552222e2488bac8f9b27940e2838903320ccc1b788f5120a26ec1678141101a222c05387cd16a22d3c57587590b1926ee24f8aba920b2af41998c23120a23d41c4819906de050440680a70f9a2d3c57587570b1b08b42c647cd91ea26ec3e68aec9377124c59b458d8b1a551a2c7cb5713961d5c2c6c36b0cfe2a7a035c78903ae2a9c0e2806b0b1a2e8c1998aa9165116362c78b3f038a0ccc4dd858d01ca27ce24a8bac937754fc59f8f8106de23d45608aaf157e0dac55c825121a22aca035c1c500d61e6cac0839513e62cfc4ef406b838a50340358ba306660b3c55489ba80d70ccc2d88f23146e2cfc0e2833314ba01ac5b14a5d967e07145e58a7f11d6207c5e38b3f07120a7c52e8bac946f2cfc0e288f515762b04557829f045a249c55c49bb964e2cac55b89bb146e1f324f9c9f31b2d2aae08a811301120eea554c47d0282203405980bf0756242c044818c954f075c56b83330b1a2a960728aa3892a303a3f4c38b0fd208723d0c7a1183928e60478a388b1b14c42c68095128a0454550c61f03251f36116829f0f9a0a6a54fc8d511ba20dc40c82a71d120952128c1991d7e239c47588ed103e202c1284a9d81ce2cda53ec0c9128a29f254dc6c90c721c1254bc1132962045a4eac9d517412a56047801e9507239c75f4a2d8cf60dac51647a1893212845fa479f8932303a3c4cc870e1f075c5ee81c516e62bf44df86b3a5ee0d2c199836f1f19163e3cd83548b1b14c4054451ba1a249941a1851a89b723a439e87cb1505075e0eb8f6d190d075e7b681d71a12126467a4281853e1c3a0ebca97050250c467080f103aa023c73988b9107e16bc3ae8f6d033a16c453c864b09b60ef43d589b110ba2d7c1d786b70d6619ac713870b030605ec0f381d70b1a139c1ec830f2a9a30da238c5e726c50a067b68d0f1eda2a747b6879f152a2a5c1c985b105024fe41b880c9074e1edc3ee93190f125752140cf6d152e1e7c2388ebf11d6207c6848c37072616c414080df0ba205740b183bb01d205fc086447199e630bc3d086a508e20a7c11688eb0b1e207c3ca8cd68f3f3db454d93d90f3d2a6e54b8f6d153623c454eccf5092233aa54dcf6d1536343c9ec8cf51d7e239c97e89eb93d633aa255c4ab1d7d2a6e7b68d0f1eda30dc7b68a972aae2e0c67a8ebf11ce065c1c58759072608b41b487c3054e2a6c198882295373afc475881f0d5a278466d4a99811203d408a4a979eda2c12389c71305712a5668787a11a111e7e687879f1a192a4e1b58c36952304a49af4a8f9de21742546c0eb21aa3cba1d9c3b3212e37ea11dcce10b5e0e8411d828b25e237ea545c3a125ed2a262d783a11dda37ec7819474950f36743ca8c5884fb09f45b04a838ad6065c256851509ef11fc27b4a7f9d7e29fa3bbc73d171909f63bb827c95031cf45874a7f88e22eaa53ec0c90d1a56b40ec49f793aa27da53dc031022d0f5607a892907760f5253cd43119c203c40ea808f02ba0e842d78f1314030eec08b46db94021b6a4afd4531b7120ae06483770d1a20aa43fc56b12bd0ace7fe82b289f7)))) (q (q (ReplayFast.packedGroup 6 0x12446d3417182c61d5c087803d02e227e40eb82a906ce09cc1c389c311ce4bf413e81970f861404aa3851a8a0332ac1168c5484e7058c4fc81d7021e33541398d9719020e0c27bc22d057b065c15e427d9746551c5b1416382c6043c01e823b1a3634ec24f93d91a71095e69e823bab2e095c0b2833101e2094c54a874082c7043c01e816702c6360401e816709ee37520b3c87d01ea03c40a681670a5624e411d4163821e09f40b189f91386239c2808c550a371244630450183ae065c4e984cb996e1244655416384fa00f40b889f9179200f40b881d705de13b43a7806b0b060dd49ec81070a7e556c2c7816284fb27e46f681d705de00f4035858306ea4f640838cd50a7e556c2654273807a05c45e5410f807a01ac063810f03ae09f42808273198a375c6988bbd1b4e31bc0cb851a84e700f4035827d04e6043c0eb80c70b9e178c1c585fb171a27ec61f819700d600f408781d706ce15a43ab858111ce4bf46c5876d054e19c474b8a9901c517ee1b385691386239c97e876d0ed619c438b8a530bf6274c6308495189517ee0cb8bad092a2e5a2f1c03d018e01ac08781d704fa09cc2e78d3d06ce15a43ab82a907062f2c6408db9032e08b442088e10eda1dac338871714a612546b245cf99aa32441b38569138632dc47392fd0eda1dac338871714a6125464f45ad86563f2a13ec581112e565c12b81650aa203c453a825314de007c0a6808f28f509ce01e827304fa3754280c5ad02ce14ac2588509280a08ec4c28fc684fb00f4035810f04e6334c0eb80c71bda2f2469d819707161d6415489c311ce362c63f427384e64f64035803d021e075c06385010b9e0e2c59d84df043a239c475881f04fa065c69889d318dd173e087810716760dd426f8d3318e21a3c29f81e7155d1406035803d021e041c0eb80c709da1d3c28083750d1e14fc0f3858f1a721a9451f8c3e8b1f270c47385cf032e274c2c78c7a8b9f2f1c2c7c73d0d4a07c4912450180d600f4087810703ae0dd4347853f03ce34f4265cc8112be2aba139d3d904e50eae1a18e9684e701ac01e810f19a2126465b416396d62dc43bb89f70d4647aa087c5810bf61e4c2c780a5021e15440b1815d03aa05f41dd83dd149e015a11dc4b112a1043e2fd8793014a153c0b1815d12c100f601e810f1ce609cc11d83ab28620e842d7875d033a01ac73e83730a02577c1af9087063217b21d5c03d021e0e842d78f13286205741d58ce12a6e24a2139c03d021e09cc46288d884e750c40ae83a10b5e3c4c05d410f84e6043c59e427384e6043c46c4273899600f425581d704e6043c288cb3515fa14445a9456d93661ab43518afa8997043ca9f89a889573934255815d0bc60752255c39d124a06fc099865108a3153c525427396aa043e01e80c7021e11442b68cbf04e635e46348dc90956367a228c56d007a1144265806b0d3e043c0eb80c70b9e124408781d700d631846db871f06e652e432245cf9ade3afc47392fd189a36522b6c03d018e365c2488db88997043c2658491196d132e08780c71955114601e8273911e05d499c81331191043e2fd879301f215142a8816302ba0eac3af85ff003d00f601e810f11b100f6087803d1af212446cf403d807a23140eb883f021e09cc2288d8114aa15b2228c8c503ae04b428a84ad0b9e11442488a551b6d11460eb812d0a2a12b42e78a551b2909ce08781cf91162e8a01ec1cf007a043c6e58d79032e27e40eb849118b232bc1c5822d093e0af46ce93d91b41073e01e810f173612445d2403d821e563c139803d039e132c228456d9baa0f1c2488c5a89ef4f6431144cd9e3e2352265cb3b13f2132c248862318b64f641e38da8899732946b48ebf11ce126497e8d7f189a4f646c14451967636142488daa839f01ac59d8cfe807b2cec2b68515095a1b6c09685cf13f2208401e84911b6e4f64975403d9ade1d6409684ad0a2a173c1b28197092a12644b4838b1d7e239c47487fd10e256940e787cb26f21334265845109ee1c6c390803d0e7125a665693d91951208636d812d095a14542e78821093e12446da93d91b7520866b88d9909324f646c946db93f2075a28dca591d7d09ce4fc827302ca0cc412b83930a3509ce035810f04e627e459d89d510424f6436d48238eee2f2a410ca0316d109ce5bc849116f5043e43f810f04e62cf428a878796762d0a139c10f167a1e1c139810f00d654fc59d8b43095a2c1409685cf16a51ce61e6873913a11e1e08789a889b716c40744273957a043e53c89691552065c08781d7167609cc41184db1b9636fc69489c314b231a226dc56d08ea1e1c28a84da8f0f375462688d511c6208226dc12d095a173c6db84db1a7511d68288dd7025a12b42e78dec85970cc40744273967615b45548197021e075c2c3953f156a09cc6e5847518ce367469382cb1b7911d64cb88eb103e12645438d1c84e715b41b2819708ea14548288a371ba209cc69844758ada065c55b838b08ea137c3c388e71346126469789d318d9268e62d89d31a3d11d625689a3089a265c4e18d22889b04b447387fd10e256949bc84cb089a029c1e184749347136c4d14ab79bd212646dc4aa994f2043c65f8aa9167615b408781d7104633546628515025a12b455b85cf19712ade09684ad09b6173c6494aa9821e2cec55a8cbf19aa) (ReplayFast.packedGroup 6 0x1edc32f81dd23c603943278de685a316c43db869b007a01ac17592cb0a6203942508d08859f03542d887b7296601ac06a85b10f6e0b3c28d869f061a0774168430d838a4ffc2e742d1a3de3d3486a89ca859f03542d887b7007a52cc12fc06b16b62f9c1b48c1f03ba54a40e6c2d11829035601e806b06ea0354a9f91110f6252544a390d1075e52441c083290a5204040e681c506c6160c5c68b73179607bc154822d053a1d6441c41cd8c2e3012080c51b17cd035606a830b2aae097c18695570399035606a85ff0616035408081c5059e127c5d142cf80d6161c1ba955b03ba0a8c8cd8531172e197c36041018bf60356185803d01aa555c12f849918090356185803d020216ac06a89e51809040601e830b059e279408042cf866205b452487a0820301ac01e8be706c60dd46028c2116b6305460e8bf10b0e16540cb812d055204045ee93cf2ab6279c15182cf29dd0c2e01e806b089a159c18584830a02165c33683bd2b1a1a3c34b849b01ca229c06f86990f7636fc04a8117014e229c06f954711ba218446a88e3100a19fc0cc84ab0a82119425f8dd71a62224451282f72a351a66aa388d5100a066492886231a511a5e6ea8dc91bda13ec69d468f8d1e551c46a849b100a039445380df19fe494466d468f99f6340468884fb19b919b6035830b089a14040e28b830b2e06642b38bc917662ef4311c4ad09551406226803d13d1120e185844d08b201ac34d84830a021a7c53886231bce19466e3867f0c8b1c7c0ee91e48c470c2c2418501089a19f403585e383ba0a8c5394501889a01ac2f144abaa8e23543ab90d309550c2e226803d00d60dd418591110f6252544a390d1075e52441c085010a53223c0c481850f99140603585010c2e0714294461796b630546108bdd136e2fc2280cbe7038a1402185c03d089a120c4f2849f1ba201ac1858de91b8e13ecac68d388bc7127c68444838906178c2ffc1c5178d178e24f844c8907113401e89e4889b00f422695570bc60ef4ac68c051b02120c6bc45e3889a555c9748d8e8b1f029c50c44839b2e13ec68d444d807a01ac2268bb50bc6163c2fd85cf038a1d5c2cb819917462ecc5de8c4d095a2354436880511c6120c19894b3071e43443d5834317963f841c6878501be1cd452f8aaa89072ef45c6925109062eb22fdc06b0a35178e226803d00d6163c0e28ab28b9f07145e4458f97ce305460b8b5b183e154609685d2889b00f4226953f17460714602444d86ea01ac226851b0aa20e5461187a7066251f4a488ee3038a160e5c6877516e515460e290d10a532ecc53f8bbc8a3707145c1444d90fe0dd401e806b180a2f9c60a8c17183a2d6c2c3844d18420e5461187a7062e0cc4631947d17e2279c7718bdd03e2464a226c4ad089a3b444e18bdd266e2fc2280cb8516fa2dfc27d8b7489b7294437f434986c607741a444d1807a2b5a259d4851e9112ae4a695468933126c5fe425f911e4ce43a280892a8a1fdc12f447b8cf6363a1ecc67b1b310d261959450859f06248cd429b80d60a6c3b582cf0e3e2f92165c193031a14dc0a742538ffe057e0af825284fb025452642578342095a13dc09507a614a422183f7029908ee24c8bac83db07748e241c383862ff2087c3d909ce4b8c02b403d8476043c0358b3b1ce6338413d88b91f4200f43d5885d1c4e07b413e87ab0b6e26b213ec23b007a1eac1d085af10bd00f6087803d113509ee11d810f007a16bc3bc889a807b08eca18815d0b5e0e847898ce11ce6295459d803d021e09ec3ae819d00d609f412b855709662d7c3d582cb06924fdc9c18a691bf64bc434b42cb8aae051c1ee84e70c2e3dca13ec23b286200f42c083a10b5e1d74087819d02fa09f45fc8e7d0ac213442678b1884fb08ec2d7803d0a6e043c3bc87e284f755e42558e7c84e705949ad42578b02158422a89608477043c3c3803d066e043c46c810f04ae2d54a9f803d021e160455e8b5304e62c3c0b288970662153c2a88b35092a08ec58e4273821e00f44e188e725fa2714338827312cd08ee29b939b032608ec54742738a6e1a6212bc10f04ae226a11dc193130608ea12bc03d066e0e4c2d882cb04ae043c587425784ae15ac177803d0b02043c03583930fc60f4c29b8b0506ca09ec5fc82730a02136c13e861708f6029c73e81a70a9e2a4226dce9707262fe42c0819d0eb60dd41d6835f0ee211ecae58e7d013e153c4b04273872600f429b83d30b0216c470384e10a9e09cc0df427b80d6043c12b82ef160a00f43f1853707a60e4c2d8827b0a02136c28d87b689b713b4177874f09b6318c5aa873d23e20774576451b821e0e4c0cb819d00d61d6c1ba8b550eb20e1c4e188e706be08ac58282a906ca1f0a280c66d023e4d7a13dc53707a61604703827b09c109f617787fb1006238c47089c3154e2d444228b5684e705ec0744257821e2af211dc925026e06420b1c4b5294d043e01e810f1ce6058c0b3c16719c203c4a1881d5011e0e842d78f13029a1eac4d883af10ba1adc0c1937d09ce05c6027811682c7043c01e8163117e50c467080f103aa023c0b3855f118a39cc29b8a8912a5058e53c810f82e2058c01e827304ae043c11d8c3f2a8e235447189fb0922322a087c03d021e05c411d8d1a84e705c408781d11a361244692417182e2043c01e81671b02)) (q (ReplayFast.packedGroup 6 0x2d520ecc5bb25ea009207ec4d104e61efc582827303b20e543ae82bb0a0206742d789752862338426d837111ea538444f865b0abe01ac18c81211bf603f44a0817f0382060c35e8f07060a1a544ac4305819e4d0c224830507922c72280c1d91136136c97a890c84e714040eb82bb09b60dc40ec83950b76002c739943102ba16bc7898ce1033a1d745048fa106be1c442f682728a03136c28081d90b76002c46845118b76002c5a945018b76002c48644db8b760092268c5bb0015132e55c80e7156107662dd81d8897f18fc19144ab90462ef2250ca8116a9127e54e8afe89370cac2c941ada8024a140d644998eb21d5c6f64491ab36503a241c367053a0774116875707060aa419595690eca0cfa23ac343142511360ee8bd6859f07940488814850b0a740f8917e83770fec8e7807b0375073eaa083fb00f6043201ed2fd0ffa0db44e281a70ce2029c178400b839e009401e8a05089a02543df800b090500f601e81cf838a073a01ec44d004a1254142803d059d0a16012844d092a0a1432592ea850b0094226849525d61264012844d092a025414288a7022e030405a847b059e00942268495012a073c59d80f5047611d42488db71b3e15446d344919d7e12444738d950fbe35e223ac4751b951266012844d0996125606489448907279408b80c9139d11ee0ea860a889b0094241847b039e0714241844d039e00941b8864b2b6a0e541d38c9f1ac22ff468a8ce1286222e415081f101ea05740bd91210062541a226c483004a11ec2418d65004a120c2268c9f01ca358435295b51a2a16c401e8b3b07260aa46ad80e906523f2a241c44d094212546d9447b940a0392226c025089a05146a784911a891136012844d028a073c0e289be889b009401e82bb11e2126c2264389850a00920e7c025018a073a185c1f10615002e45380f70016025408b80c113da08c406483712b6a50441c883890d721be437b89a504ce0d7c3f8812f0242278c0c74389872208c41e08e3d290a194c26d423b8a6e291a0ecc64b0049073e012823b039e051634681d9028a29f40648389270620ac232c113022e1154a6b430b85520cac18543898d1a07640a280c9122d08ee01280c5178e0094062823a863b4d5c1a688c08477127c11d80252b6a2e345d18b73019225145cb865f054207c4327831d23f108ee01289bd04750bfe15482fe86d31a941b1c2a90b59095e12b8960862f1e74516430b870a2982071c58101c507862b7862c839b1e8c9c8414591e25362092c1e10e2902a63c48c8480d70494389403d940a075a012c06b038a009418b8025061614dc19b803d012a229c08b809d01520cc413d8145039909ee04a853707a609ec22187e708950c5e19b8abc861701ac0e28025066e2e5c012833713e5043e327908480d71344012806b0616025429b88a7022e02a4198830d021e1e7a185c03d17fa00f4551410f83ca5004942810e8533500486a811681ab19f44f74025804a31a40128aed0532009406a830b2b1a0ef4aab8c55190230fc24d84fb18960da4637430b838a2d8a14cc299004a2bb214cc02518f60a64aab8025093e315214cc0d5038a00945b1425f868a4f0a06ac03d17a6009606a8b3d0532097c012806b062e035401e8b0506160d8c38f8ad70332313446d882911aa1d5c2328afd045a0e2441b82a9161e27342888b5488cb0d8c1b993cf2b1a0ca4aa88b0e84bf097c01280d5168614542c8806b0aca00f45a98b050ba604a4469858915ae06643118b2884bf009406a8b43007a01ac582825f0ba604b455e431781aa2d34185831701aa0a6444d858f26910c5e03580d516090c2e01280d516a5009606a806b004a0a6458293390f620dd444791c92a9619c4053812905b60a9657e8817161d06f65638ac5102e2b22012c0d5169a01ac1528299004a4ce4447858b0f4e308c18b954b03120614acd8e1b037a112a012c29900d60354152803d15ae2c1401285b706162d0c29881dd0546466a185cb5509f60b46ac68b0e854b035458e80d5092a2cd214dc1c515ad0a6606a803d1219097e56c81c5157d093e55081948153025455080a8839b025432088a6820327b408a40d58b6e00f4185825f054a15a41b580d50f560ef44e683af0652040416881c513ce0732080c25f01aa0ef408040d5854a0354035869f049e555c34d8a7105320a6c3288d8e853719ec24f86451af10a660358d09093e33aa080c03d00d60402127c06b007a0c2c1528101049e07142b48bc705a21284198816d14922e5a127c36b0ad230745ad89e70536305433d812d11b61c7c15188290532093a152c0d504be00f423283bd0549119603580d51a1a119403595571bce365433e85e288cb00f406a82a58b9e307a12fc30b054a097caab8369007a276c6a2844d892a35ba1b4c0950a62229c08b809d017e242c0c7874510a60fdc1f3865508910c3603c8a14859f27a4602425f81aa2ed4185803d04be0cc40b6838f21a229241a1836106421cd455282cf0b9e07149ff8bcb08c61daa167c03d04be0c2c0b68331149217ec552425f81aa00f412f82cf0b9e2ed40e282d186c64ffc5c6834926661daa167c03d01aa17ec12f42a581aa0c2c01e806b0b620b3caab8373054a1a6c3db91c914e20b4418681dd23d219fc23d430d8b621edc18680950a623b3c48a430d8b62) (q (ReplayFast.packedGroup 6 0x1c4492e45158a2a0a8428d472b86863bfa390c17f0e551c6e06484771726575238ac08903f91b1e21e804907c9038620e86c68017002c0704713801636b2068c00b01a11c4600587428db7002c3a94069801601a22f0c00b0bc1019e00580668d8f002c50346c180162d6235cc00b1bb91ade0058c728d53002c7b24699801623f234bc00b10911a4e0058d2c8d1f002c614466d80162f6a32dc00b1999195e0058b448cab002c5424653801635aa328c00b1b1119160058b248953002c254451d80161472292c00b0a4919060058c8e8c5b002c5c546238016336230bc00b1a6d17fe0058c6a8bf7002c5dc45ed8016373a2f1c00b17c5174e0058c328b9f002c67345c1801633f22ddc00b1a0916de0058d068b63002c57445ad801630f22cec00b18ed165e0058c5c8b2b002c628459380162f122c8c00b173d163e0058b808947002c251458b80162ea22c4c00b194d161e0058b6e8b07002c6604581801633222b5c00b1bb515a60058c0a8acf002c6784565801636ba2a8c00b183515060058d8c8a7b002c6f2452d8016333a294c00b18f1146e0058d5c8a2b002c64e4511aa6a1b1a192c3250c524612280d3bf0f6d13ee04e810b282d13e6296896289a347ec8218211246509261a0824889931664256851707d613e222dc00b178511360f890a1034a44820dec155100a20bc0de438980f6425a1bcc0950cbd0da62bd875486a31a8c1f592bd0e7a123c68d4305a2ea06dc88142ff80161d0c34f923485a3295c43d8429083a4a52152c00b1abd0a6e95a929f080e4b12139c1d901d50876a7e82f083b31bec4be41d78f8e28920e2c0251686248406741c18e5a1a1c8db41ad801634d2012c025260a033a012cb05004a06b43cd82da821f379c6b1810f18fd06b606780250b820cdc9df931302520714ac681c1035a54a45f881e1182906b619b8025019e56342e09313038a07049df812903b21a7c233857f071a08740d681d7167a0774276874f0e3e12848f6421d804a53841948895161d076669e86571b95070660f8d3b038237b20ebcc7b18d2313446a88e32a0a31820e2d3bf07221eccac4955e837b49449e682fc8337002c63a417580163062012c0cf260a009458241659e1e1daa099c00b1a05009601285c1019d00960678025277e1ed4ac4949e81fb002c07e411f8016332a07dc00b223d0096067802501f62b1456a833726262b3c56d859b06a21e743e340fb95fa033c0129313066e167407d92f5169a2d5459e8aed0ade0c5a07dc367169a2d5449f8b28804b009407d811f19a6009407d811f06e6032c3da8105239204cc5f98363182104ce24f83730f6a47249df877d09da1d3ca4f817b02662c4208fcafd111e0dcc3d891c92672552c29e86710252029c15d811f037a2b0a099c1550e7a432208fc3730f62472444793392a9619c409480a70a7a0a94572834f15bd03f60ee8c3c81f700940678b532b1608745a640d78016370a067c00b168d009601280cf1bda162446980b90f661aa2067c3732296035a012c02501ae37b2012c0250f36552c99c866906e61d6c0cd888f23922ebc08f835f072a0aec08289af2a964ce41b9888f23922ebc16b83372b360ebc0fd8185015d0096067802481af4c4c06540cf86e6041415d84ed03361d6c99c888f02ea04cc06787b10a7a2ebcaa591c903ca035c334811f02ee0d7c1ca89af21c2432c07d8155089903ee0ee8c40819f041406789af01f61ecc44990f081f7002c5a540cfa9d21e9c50d40cb8016378205cc00b1bc500960058b5726262d22005c0fd0b7616c401281c503ae08c41b888ff0f7e53e41c88165101a03ec00587dd0e7e099c067812f03aa263c0df400b84e616ec01281d7046223fc0b2880d0172002c47a8b4301960db42b581a312b219c43b688d511c6204458741d78b76002c01288f51686032c1b890d102ca075c1c983a7065209cc4d58afd161e07c4408873d05fd07162dd802501961d8c07e85b1287605942dd802506e2075c00588f51686032c3b180fd0b621edc8e48b4d043a2d520b2c1d90171032e05c85bb004a002c065816529f21efc5839111053505962dd800b038a2412065c5bb0016009415d80cb29f2059414dc5bb004a08c400580fd0b621edca2e889a84db2ca42498b34819702e42dd800b004a076406593f902cb1ec45a940cb83b216ec005827316a616ec005802515fa032c47387fd25d615ac98c869302ca2d342dd800b004a23d410e8b4282cb0dc41b282bb02ca565c1988a431f420d4c46693e904da01bc0538a44843b2bf41b48b0e83b316ec005829a83830cac44a40cb81fa16ec1c58305043902e626885bb0016076401288f516864d9c06592f505a207040eb80b90252174c49d43638d5a0d8a05cc0b92bbd0b462dd802525ea002c47a8b4301fa56341bc82d1165a2b2c27d8b0886f316ec01292f526ce002c49d42d18b7600940ec958d0b6e002c47a8b430b2215a4256827307120b44473887125fa116c38b8b0506660de497b445b899211743b34389895a31341c488d5033227f2168c5bb004a002c47a8b4301fa0b444088b5487131d5c626871f08b507660ec8501179207642dd83888a0314442dd8500838316ec0e0802483b30764268c4d1157907660ec92ea8a0314f401244db81924d0a182c6ad136509ce2dd800b01fa) (ReplayFast.packedGroup 6 0x50c446285af07260344365817310de06c453495651cee37ec12d80eb0c1e3c1a12dcce1286229dc4254173836a0a041508ce101e20e4c2d78f1328622314068819d0d960dc459d83a7189e24641bb816f02e60c5418480310f32096c361885b040211c40458049008a2c6428d4377918a16bc3658057092a18120dac2810542338407880df072616bc789875d01a206d40ce830704fe066c9fc83770f3608ac1d58671051a032c2b281ad138a1a9c1c188d687570e4c1b788c5286233841408307117209fc0cd83a7054206d40ce86cb16762a240bd82bf10b20a3422681ac857f19dc42d4281918a047a13fc8c5023e0f7467080df04fe0eac2b2829f00120a041c1862d14d6188a140c67b06d608b414f88010502163c40e92fd1b0e0afa13fc009057609fc22d42b38d961d8c3db800927f20acc2c9858b16c6161c3168ebf11d6207c3ca42b3a7f21b2c08387130566165c294868f1d7e239c97e89c50dd249aa159c6cb020e1c4c2b2884511aa238c159829f24d50ace32093410a590a2e3cd86cb039a0a2c507427f847a2314099836f04fe1e6c14582b310b909fe2b288c519c2037c42288d511ba206c40c88bd023e0a8c33d86a704fe1bcc2f9471b854627c2352c659143a197a110c22125061b8c94042218da21b5c93f420984123ffc873820721b108261108ffb04123fe2110c22114c91a8e33c840f20e519e63378425081a419a337c429084e209a32bc4352a81194e2a388f88c8b547c43345f5a81224041f245f1a2460694851454989de13c48bb41038a92106c08145d5a4ea117c85745b19ae6345c39e8d7c8b3b513c03f95988b3732dc3518cd48a93152420e840520cd152682c8411251113362a48a0a88a3152484d44178b4e22b2205c5a50a5e17121eec0d101950eae3cd885d05161b2c462887285171d5c2d783a10f361e5c350875d036a06749cc828d035a23149fc887d032e0db408f819b01be0a2c14f822d07062b8415382a906be0dbc09940e98f6e03a43c783ac873b06c4a7f438b873a03443db958083ab499c371925e80af0e2c02b808f0302061c0c583930ba20e9c0df84511251015e063828907361b2c06380570716034408b80c3016e07542e8892916760e4c3db853b07560eb20beca5b02fa105c205929c82fb4acc211928c80af0e2c14480c70b5e0e846709431107e277c7898eb301e205740be890715160e9c29d837107360eec1ee949700ad0e2e14486cb07161754a18815d19c203c451c8907107e39cc4628a8902e20f2223fc8c514690e2e59d80c701a20e2c0e680ca87171b2c06380d10f6e52cc1d7866700ce0e2a1cdc497093a194a1c5c0fb0cbe4b721a8c6a512bd0a2606382a48377133442240f58dd249a2063cb3b0d960e6c35780df0fb6031c2d480f508fe20f4004839305124fe43cd81bb06a236e20ddc38b03763b4424988e71b2a35e497e8c4d25ee33aa1c5cda709263602144c38b0512369a07ac6af01be1f6c00480c701ea1ebc9fc8571071706ec144c28906a3124c6cb42898716124c6ca8ba318aa1e7440041bb9b6e36e45d68a2f1add03d63ed8009018e1e6c3b0857101ea36dc6dc8bad0b363b441b688e7127e4bf46b78845138a3184338871a81eb1abc1c980f12bb2521c0ae8289147203d424b8d6481eb1abc2b8839303764cf4365810701ea28041a845719ab6125c6d3435186a2124c6a2447f8b521cca063c5f50b6217d499e86cb020e19142f894870b5216742bd80c70f5e20f40e4879b07f632dc3a786a3198a12b424b8c8916ce1cf40cb857108fe4af22cec59d267a124c65b4645a67a1d8465f460587420804a208dfb25e2389c34a45f5a67a1b2c3d68a348b634cf466a459da67a32aa1ecc59d01a216c21acc161026e5642127c10b049d0cae0d6832b02650d1e0cd81dd02650a360ba800908b509be2bb87688363176c7da41ab983a307c33c8c04827f4dc44934111936a044433e83d88223275c6c9409b93922f3c33d8c0680df1f8415586450b6219f432b403b93b204fc008826e805f06ac198811106b206741c8806f052638f403c948518ca18fc017804f00760392037c09b03560cc41998111033a23943fa80e500de197c033803b1e7e04bcadc406f833a04440d58391068e0eb419888e50fea039419986f9007601bc146409b833a044404d80e4807700ec0c5866e813706ac08883470a9a197c198819f034206c403c9485003e00bc1378ad1009e026c45a41b1835604441a3854d0cbe0cc419981b10a5e062c44e828d0c0a01ec51983fe8a9b1ed4a08428d913a04bc33741b18aaa15342e1406f80de074a0d5c391051904461a38391074e067c0d085ef066204444f680f7005e09bc02789d9133a213a088c333033e06842f78111003e01e409fc9d92756243c461400996760024059c0251685002600480b30ba217d407a87448167002405980bf03a900261c98373035606c42a28f77037e03c409f80088c673afc2b246318c261864382437786ee0d7c318863301821caa3afc20129fd1d6e194827781f605d408f85ed035a04cc05c81f104ee48023aad535281d1d4e8599135144206942fd4515853614523a1c6e90dbe1bbc96645898ad60a8408f45818b0219e42c4474180ce3d244b29189041a407239fc4b72b22262c1a182668e73106494f451b80ce))))) (q (q (q (ReplayFast.packedGroup 6 0x6aa06ad33d11aa238c06a41d781f2068c99e802b0e6a50240b7c331075e527c4168de9183a075c6e3415788e2524a06ad325181d026e07c91e7014e4efc094839122920ca44de955708ce5614183809b02ae379a04dc9bd072203e4ac284672aae1a6c1b983072972068c99e802b0e6a035404d811108c605ba0d1c0f90722561499e802b0e6a0c1c0d18253051a34245c18be72aae0dcc4de94b9262627ac2318110851b068c07c830708ce2e0a129c1a307220c1c3cd93571705068e19880f90722561499e802b0e6a0c1ca7083af293e1e6c3d68d09034630dc6878d090e6a2894a0c8d0c83a314e44a28095049e04520d1cbe9179a2fac42288d511c64c945f040f9a9660c1c09980f902ea00ac39a8307052e068c47881d107ba094c0cd41a38ca20f743cd82ff2b6a0afa07cc1a3052e00ac1c880f927820a3217fc8d511c61e6c0e8802b0e6a0e448688345051a02e45128174851b1e4c9b588a4834707441ee802b0e6a0e44aab9357137a02e40d1828d0f362894175c8e725fa194415fd54703350ace2e995470b9d0a5e0e880d10f6e52ca0fac1cd0ad50746a598331072200ac3c5877b0f5607440688307074e53841a1834503ea0a4c18d82b31156197c0688297012a48d411d8710856700ac3c58391074e0d14149831b068607d4a70877b0f5607440688307052e48c4033809504760bfa14bc56b0546066a148c19b0cf615aa147c6f90f6d0746183813303a205d41c88329074e0d141d7879b29c245241ee802b0e6a066c22d82530f561d1c3a4878b0ad617b414b88450cf60a8ca5588dd0aca206423580a7128a197c072806707d6491a129c79b0172289447392fd189a551c06b82530ca1035668686cb2aae0dcc4de94b91b2a1a6c06a8c7e85174964368925a84ab15f406840f981f209544ff83990b09071e148922300af015c78b8203038d09561cb80f90ba20c44452416fa87227d462a41118d36343c08889ef1901026e5f38bd3013627ba0abc16f1a12363c63d867f2a8e055c46d88dd10522064164833d04a905be1b38a9281d350e46268d7880b311c4a07402b86620e5c8a48059075e4f3c1a18345064200ac9e1815101be03a422d879b0f6a1eb45e38bcb16b60a045d640e9a79e0dd41d780e902de032c13fc7b5105905be07483af02de09fc05c87ab0ad509fe3da87ad1bd105be0748059279e0d149e180df072e0d0c190815100560ebc3cd94e102de1ed41cb8c7b183a224440392fd14be08f6aa387ff1b1d05be1d78059279e0d14015839706860c840a893c3047a1e6ca7080df072e05d40cd8891100e4bf452f89c5189a4c2caa389ed0ce2035c38b86510186051c1dc40e9847a01649e783452786037c1cb834306420544015837506c20ebc3cd94e104fe05bc07482811122201c97e884518c103a61d780e90aca1eb46dc40e980b253849e7836106ea0e5c1a18321068a00ac9e1823d075e054406f827f02de1e6c2d0828b0f5a03a4640428ba9c2066c02c94e1279e0d841ba839706860c841a2802b278608f41d7815101be09fc0b785a10f3603a633d884511aa2374402881901d206e20b7c3af181e05bc0ba87ad184105be5e983af0f3619ec42288d511ba238c40c816e84ff1e6c6db827f0502307a13fc0cb0f5a37b211ec059279e0d149e180df072e0d0c190815100560dd41d7879b060e08f43da87ad1a1209fc5f48d1119ee0a0697d952a84ff0c1c02c93cf068a00ac5f38307075e08f43da8d090f5a01649e783452786037c1cb834306420544a70827f185e30ec97d870684ff0c1c1d7823d0f6a34243d68059279e0d149e180df072e0d0c3cd884511aa20144718fe11a1d08f6183813280b301641d74213842e086c9394059872e4f3c1a1831f06420a3c02c80a502d2297c51c810c82af34240ee8c7a80b30c1c1cb93cf06860c7c1478371102a0dd4109823d0f6a1eb402c815704b501669e7834306ea0dc41cb831f051e08f43da933d060e205419082eb00b2363c08a816d012a019407281dd091e317a02cc05918fe19f46ca425b84b609fc8cf822523b509fe10f821724b108f69e78371060e0e5c1a1831f051e2054190823d0229096e919927f043646c211ec16d068e0192109c6f70d3506d64ab848b00a64bfa0b9c173081e10149504173a522106c95b40dd81a2033a045c7590eae14f202bc2132405011e85281a5224d009e06880cb008e1b2c01381070e26073404580d10f6e0a8c9354027804e011c1c980d10d960372013c047004e0a2c15940278116011c02b8009004e1e4c0da81730b2617ec3168a310b2205743874173836a1b2c023838b01f2009c0458565108a05cc46a85b71e3e188a0dac047039905ce33d836b047a211446a88dd11c6206424981732682150408a94d9115d05ce30b816faa0a03a619c871a81bb03e407487928117011c365819b01a22772023c28119c250c446285af07261b2c0da80dd02de022c1b88b3b074e157c0238dfb03060c545448057012a24bc15f4047872606d42d7943119c205bc04580dd050223143658e5527520afc0f5804d008d05be9b588830f31022e0b980dd036a0a041508ce101e250c406886cb151a197c12d816f07aa022c35b84d082e705cca188ce114ee096e13f819a82e71b2c23f40dd918a0344365817327f229a406e4173836a) (ReplayFast.packedGroup 6 0x1a0401d80f706be29ec15381210fe203be0c7817508b606b405c81331df20b342f6852b01ad031632580c5018204e406280b50182022cada88f10c96003c06883a306e206fc0448a39030a062c707817f09f602542e8817501de1bec39f874f0eb503be077825d23c20adc07281c109ce1c4418284250e7103be39f86ff212e03bc07241bf818a02d406080a72b6a06bc04588f11c92192c007879b01a2116c1b683a306e20454abf847b02720884338868704ba00d44e288d511be238c3e781a70252063c11e852b0a6e03ec00c89a706be01ac38684e90172151451281bf02e9088632580c5018204e405a811508f656d405381af011623c4724800f0f36034422d836d07460dc41338353045e063c09481a70ff6200c47188e10ed61c4405c833b029a05d403d8a250e6a0882117c1152afe034411e852b0e9e08ba11ec69f046f1c442fe422f867614ac3ad422186da03440c7850d025203ec0d387fb1006238c4708a250ed605d419d871082a725b40a983e312350736388894a82a714dc19d80e507c6040a09cc26127562632062c371018a09ac1328283022d039e51c84b702bd031647889b904660d6c1a9800f0746031408b8113011228e40af81090a9e4c5a062c23306a6151c0af8116811703140e2400f801e0c74067400f819e0dc4a08811f06e247240d68371075a0e041a683af06660ca49fc86c128e6034404594112392116c05c85650caa05d409980cb06da15dc166859f0d5a0d3c07382a903e2035c2f6852b1d9e07342b588f10ca2113c00786710d161cd439b873b02723f6444841398552039c0a881530a1a0fa4246886325fa1f0c41d876f045e12bc38e8138801f12c4295834d0492099c06080b5125a07ac4858661001d073636581cd10f106ee2b381dd0b2d068e67a81bb17062c143888d0d0442068c3dd85a50a5e1724a9887b519d6124c68442218b4e25543d685390d6233942478cea834708844898d0d0e22068c68741bb960a088448987111a1a15fc989955706e607246878ceb0f7608dc64384930a9a075a0d1c237190e068c0ab809b19b630dc3cd87b50376342211bcd0d19f215bc388834f19b656d461b83170902075a110c7110b5208846758513107a3424672849719e908860048b83032e1c44aec81511a1a2cec3dd8cf519f212b4686856f0eae1c4422785990a861f2c24984c903ae33940fbc7b510d5075e6848de70e3e371a0dad43100ee338207ec0fd0c4506be06e80ca83533afc08f415782ae0e44015823101361eb43da83cb06e2012c3df8539128a025424a80c1022a3d0c4f681eb061a110c15b82670bd60a4a0abc23100560e443df815702df06bc76c415781361e6c00c87bf072200ac11887ad0f6a0f2ca70837100964cf408a802f01ee24ac1af806b02ae05bc0c7812106321c940bb416f8fe21f940d4826482af03cc11885bd0b7e045c2b080c90cd6284422b404b8a6a05bc201804b29c208c41b8857901361ed41c8958502ae16942589531134e138c27082df10a9055e04d804b04621eb43da839102ae026c3da816f0806012c32f87bf0f360064076813b0aaa07fc0d7c08f0216156a0b7c04b04620dc404d87ad0f6a0e44ac2802b0f7e14d41e5816f02ae175c04a896d131206ae8dd83c082df14d42d287332a6221540da415791ee1632025d4090722012c1a283a7046e0d4c2bc809b0f6a4cf429a865302ae057e044872082af0d140d78237022a045c07b87c504fa287c32f80e5027719e433786a320c9012e025857901361eb43da83912b0a00ac3df85350ca6139427184710c3a1cb49978e3c822337a48be8d3880970e4402580a502223d440a64127801a03d636880f48223012c08a80f7014a0532025c3910096044407b8f51021904461c8802b026e051c4f68fa880970e44015804b022204ec06d80f31f51044619b8a6681370ebcac483af07220eb41a18111267a172429785350a72062c50f81171fbe049c3a6865f0135049e1d78391075a0d0c08885c90a7214d40c581171fbe045406f852f143e5604ac294f905324d5c99e802b0cce049c71a863f0135049e50f83912b020eb41a282930d42026c2e6812710a21a7c0e385fd1226055c0af8765001a16c42478d9e82bf37046e6956f1a55055e0ab8ceb091e33d20abc71f025a2f22093c69f0d5617f2088c6b10ffe17242a781830312049a07cd127081e44a2015c02b01ab1e6ca59409b82060392015c0f900561eb4a59402b81f2026c06a94b321a21ed4015882c821f177caf540d581360354868802b8d960c1c015839101f256140ab81a3068a0dc443a81f706261d2c2ef886f0cb2079c3dc8743044203a4161925d0dc6498a074c88d233903560d1802b01f24cf439a816f01f24cf4015873501aa235447184811bd2289460e40d581aa23fc0af823d18f5035624080f88137026c0d180f907225614015873501aa03a45e48bcb144a239c97e8c4d28122eca074c1d701d256d436581a301f20e44ac28307022236542bd94d91202197c0874111892636da074c0d503ae1b2c07c85a5072256140158735060e03a44738a2511fe0cc4297816d032654c486a811081d303e497e8845138a19c4a0481a3189a03a426d8c6881ab075c04d80f9267a00ac39a8b5b184203541c880f92b0a4cf460f86cb108a27145e9867109b6)) (q (ReplayFast.packedGroup 6 0x83c5a64221822a033a107c743041e0a2a10ec5cb0be9085653185f2841f1b5c371926083eb040c3fa8702835715b44d986a71601005e06881ab0f66005c0e641eb887a197a0ecc99b06a2166a0e0c6a5037106ae0e081d9037206ac0f587e7022907ae12a81c901a106ae0e081d901a2527422181aa83b304540e080d1293a09540e485390e46197c08141cf8046007408441cd81a21ecc1d741c18382001c06841c184aa0df40e084d72a3a199408b41c181a206fe3d985c883730b4422580e48357039432f82d083531274072417d887e197a0b9c2550afa033a066c7b318fd020e06780d101961e6c001808280630fac0724003a9661b2c067802702ea05cc0998367072a4d5c22d86c101a20cac0d683850552000c0cd8291068e0ebc1d6803104de0d1408f87170e2203340be85ed037a204c412846b034a0b220bec2a3072a1b2c952852b09621af427e84d913de451430c869b02f62262066c6cb019e000c0cd802702ea04cc068815102aa17b495285ab0a5612c4a7986bd09fa03344f786192bae1a6a0b9c3952b01020e36580cf01a207d4065400189461b6c4348001010505be363892307cd054e6e5871f1a1d04ee2508b4282731a0c09c9099048e42d209cc2450496471a09ac44902760392092c63107c9048603f9096821b175422e90aa8207111408180e482030f2407240f9878a0392077c5ad0936174a072cb1d01de03946b082a50f6a0e4c00493d90f5e28a44589581172e358c6a28c4b0af233941e38d5681cf169c07340ef85120392073c7ad0d61030684984f32179022e5c990e480d71bbc96940358dd64962016c6c50c3a00b426e845307c500c615083670eae08b40ee94de801f0dc498e80990c1e06aa005c0cf0116003c3cd83712b6a000c19992f706960e041ca800b011206bc01a8249016a00c409a847d05ce03ec38b80b91b461e1447392fd2616116a01ac00b0112000c97b834b06660dc401a80b504c2297201ac00f006a1bec338800325ee0d34005809506e252344d395b5035e1efc04481f9072a0e041a58f6d06660344045879b022601ac0608129017203bc47380e681df392401e845a81cf06a42b240c181be392417387170ece235440288e301ce203c0dc815101820644176852b2a69030607280c108b5039e2b4866d1d7e1542060c0c101f2011c0d2840f214d0306060820b041e42b2060c5f1044a4bca035c74f01f6073c0b980e4806b000c03592f68017000c97b839501a2003c3db800325ee0e5405c800300160ccc79795b500060ccc3df8f6d25ee0d341b8948d00164d64a8b957f2ace52dc4538193223a047c01a86ad0ac900d60be80e48017022c00192f7069a0dc4a4681af072a3db43df8333001e1bec1248115016a182c0c68129017239243cd811f08b6159401e8a82800756d4007837100064c8c9e7834d001600d406081d9227a3cba060c003264601ae1ca80d10f6e003a01ac00326460e54068800f0f6e000c991834d06e2099c00593cf2b6a003c37d81152afe3cba005c00326460e4c1ca834d06e24f3cada80d1001e0224047809503f20874064800b04ce09cc3af80ea801704e4077400381a2000c035800b011e06140c580950cbe019c01a812f076207ac27385db0e22146c1fe8514806b000c005809500ce197c0bf818b030a023c044856b004e03441b880e5006a0324aea869104ca1cac11985f71316039ca8484b90a46073c34f8711053500d61cd856a801701ac001856b004e003c46783a32b6a0dc40058117006a045201dc5810cb500d606480b501a2042400e803b04ce19c401a94bc807702d4084807b2afe037c06480c10ad603441a986690076395407781012746184c2218537046d0406abf87431e9103be2b5839b01c900ee068803b27461a7c4b68740807700eca38865f123e03160d6811f02ea04cc18585ec807703440a981cc801701ac001856b004e56d4068808b06e2002c086809103d6186c0488233021201ec00e93ab119a44f4097856b0076162416980e50a6e24c201dc711029e08542dc82a112e606942c3400b80d656d489e812f000615ac013800f01a21edc46783a301160dc406080b5019245444c3825903d6177c2ed85dd1caa00ec2a785450aaa16ac1af82b905aa048400e818f09d204249ae87110a76100c10a800b054219b2005c7bd042a002c0db917b108645c201dc7990ea2156448580c5057200ec1af40c5833e1fc452087e880d7000c00780d10f6e233c1d195b501160dc41188125018a580c26d826b018207ac2ed8e3d0f161e3498e8231018207ac2ed8e3d0bba02d409780d10202067c00e889f1f5201ac09087e9283a08ec1c481030549031611880d10f6e233c1328267016a032433892bb040200d471e82e1113e1e3435e945900d61fa44a08619026e139c00e8537109e1d02001c00f074656d43cd837111e2031411881d9024a000c132826701821a1c4c9937301de0064301844481df003c1d180c504620dc4092800304ca0304ada8267022a037c37b864b0ce200d431381d9140a022c0d783290f361fc41af81c1024203ba092c2312b6a05ba001c003018a003c1d195b5037e5654001823106e24f0c71e802f0bb60d7c09281ea83830a9c1af802f1be639bc1138e84837f03141188a05011656d40d7864b001e0e8c194879b06e2) (q (ReplayFast.packedGroup 6 0x1f449d282ff090a46844418f488387404c8ce822923290616070919d0386465c14b827d2332404ca6181810316061ca0a91a5228a465488991a305d20bdc16281850a1e14bc09941c381c2467416a828f202646640c0818b298645148ca91a505ee57d44c081ac830b14d429581ad11960c8a070c18523320384809843f03860a2c8cb853504b9070e07090130386077c0be41c381c2404c21f818523320a2c8cb9415234650d4889825d232a0ba4162852b0b8200c42b340e1830a466414d853901c206148cc829b0872465c01b8061010a15ac0678115037e021c3e987d1269a4e9417f8493090a0c448ac91a081c306148cc829b087203848cb41bf8c5e18dc095d1a1110645fa070c6cb01c204ac8cf862f049904ae365829b01c2467c37a91a1090a0c4c9dd812a830b10cc84790130592513c8cb417f80220f920a9d5410e460452056d07d05364ad204dc24b20e902362948ebf0b2d01c630980ac805b01640c585c900e200b404a833300b205fc19883290f361eb45a18b052bb22b5c587889516a901c602c802d03ee023404a8333030a4efc0bf83310316102c19289551376560c33089990d3e2cf449a8abd01362c12016c05903be197c02180c105c2102c1998185031605fc0e9869f12aa16949df8071038600b45e581531b9604b489d40718d3e33e40d192c52276130c94f8049037d00b60c5817f12aa102c24c8333030a074c34f85a5277e576419881c306ce1e740168b5b17662e349ff8199071a313415492db00e223541d183a523ae15620e1c1c31791074e2bc92ff09620d5c28541c38d3e372409691392276130449a9135011e06fea9883e0805b102c199833102fe062c0c2879d003200b434f81bf1a5204b438f913a837f06140c5817f0f3a00640168365032e2554205849906660cc4194838705524db4038854729ca0e8c1d285590456210447793411b3d01c60c5817f0b4a0c64284402d8b4a15e401680710962074c27140c180b2010c20585a503be197c1998185277e0cc40bf818b065234245e38d391bce0aa406092e729e61ad46e3854726da1e6ca7240c1a77e2f1c1998d0908161694198941b0a1a1a7c0eb8dc7290a026e09685b88087077c199805902fe0cc40c580430af6105c33381c303160164021857b082e199caa081df0cbe05fc11781df0ae23742021c1df0cbe0ccc0c28059277e05fcaec83310316010c04d87910386550411780c1037e0ce20e1c7912bb20ca40e1833b05c234246f48d390b921e6c44a433b85c2374204dc3310cce50ac9ca87ad0136451a19cc65304e2092c95041bf86f606a46c040c1a58e44e42558c17034a43fc08590b88087077c0c28059277e05fc0c581bf06720e943d6866700860b845a640439686197c11780752302025c1ff80430bb625dc49b80c121710ce60c585c900b1077e02c818b03bd0c962bc95a3063f169421886530a1109c602483e10af209c217ad1d1238a0a348de42b78b4a194c1e7958284ef191488d402d8b4a00b4a7941eda47a491c146924e82c748ec152923882bf025406740598662062c067809501a2002c19990d505ea016434f8711068e17b406b82b723a9016617a80cf0666002c047809503160614194805909ce058c0f6815f0cbe2c343fc944d294e18e42a784b513622aac49487ff04ed07b604a954082c706140c584e70112023c04a81f91f4a3b541c885db0ef60f8c0b18a3882bf4354366823b21aa0a4492392110406471202cc2f5019e0ccc00590d501a2022404a818b08e2016476a83ff0d9a057c085806504760a4492382032421057e005833321aa033c06884711daa025402c818b0d9a0bd49be808907fe0cdc047817f030a07b430e84d307c608ec386815f014a08bc34985fb0b0607c42f841ed863e08bc3a985ff0b820a340f6431f85a60a941a391b885eb033c199800b21aa0344044809502fe062c0c289bb064a0ce418f847106764dd417a433b88e24fcc2ec850c86731a7c38887c90e5e22ea192d0d501a2016419d871104ba0ce4192433b89ce12c4a538b0c86734354068869f0e22092c8ea92190406494a192d1c12482080c907431f896213942a2897e863b483491e820323790c6e8cd823b0522092c8ce91990faa465a18cd2e710ad0c5620195528627100c254431188060f32185c4030a390c262018524860b100c1f942ff88060fc2176c40307d90b9e20183ee81cb108407242e18c9e039216ac42301c90b4e20f80e485a3125c07242cd891e0392164c41d01c90b0e20d80e48573109c07242b78a2e0392153c41501c90a9620980e4853710440724297881e0392148c40d01c90a3e20480e4851b101c072428b880a0392144c42b01c909f621480e48477109407241618a560582117c23b045d0006207800081d34774074406f8ce201ba11bc439046d09ce3c5828e84df0aec19540e1806e0382132c64d0649098628184ba84bb184c36340c7818e009a12cc011076d095e1b3876884ab550439481b8805b15e42d2850b09624bfc32384e326ea00440164253893e2b62125c41901c905661b6875702b221120b0c4b112d6506c0b082568107020c2b54249894a13c42779162847715248b984f5258d08de29a938c8467457c25284f3249508be8b692ab09e64ada0cfc19f0af615842d493b6835706ac5a642278dfe) (ReplayFast.packedGroup 6 0x33c4fc8303060207c405441a9a3ea081c81d4171ab3a059e0248170800b059c00240e185164032068c1a9169902b611d824b2379019ea59816d0662019c1c780ad011200ac12490d0815b0a9429780ce80cf0384152852b02da019c153941f020650841f24067854a14bc070852b01a20a9ca0f81030c32093416a87a7139a15cc033871101590b562ee85db0d9200ac06742a78a5605b419184ff02062e4c7b040e1854a14ac29780d102da197c19887b1054e0b542ed80e10e2200cc46394ae85ab197418784be854f50d40c642a582da0a9c15242d385720a441259054855f49e412e9270854f05b4153850d055e0b3e01680cf011200ac442946a855f05b415b42a782da0a9c0168980854f05b4152c3310325034606885a501da034429785a5060e171434f40d1819e034415283070d3d0a96068816d0a560c1c015833128d6064c23887148547033c3be826d169a1ed4151949f066617242978535031204ec3a789350d3e4504582812d16790a8e1368b4d0902033a022c38f066205b452f851f032601149c44185a0e2061413e92b902e25672054c641055202a2147c9f90a7d0a360a88fad05fa037c404428993f2047a130c24b047648f2124c34305f101b64fc811f004e15ac3cd93f90dfa066c14e806c836b235447181b38c6602e20cec2eb0c6505be86883310686033c4fc8a4281e33e04058d3c500b2002c0d7876301621c4434f83950f5652cc1cf82cf1dc617f205fc117017e04540c7874500f605ba058c0cf000b03442d783a1033a1d747398335286233840da815d01e228e400282611ffa280400487e8800b3384078943102ba28e40da801f07420cd405881b3000a045a037c06f0d360032119c24904650a1e9bb8ec8821b14a40ee85b68183042c3fa84770dfe083c6c78287058648fc060822502190a1e49e929a84e311b41bf424d8dfe083c2b5422f845e0b0c14592b0845f4a6c14b928a845315ac0cd867b01950396801910101ca43d20dbc1b7182907fe3d2877283db0ae414d91b9250e0b1c0c4913283bf077c145829b20b5077e94582c920d1074e38183890205070e29c87e7088505be22181350c2605ba0dfd07505364ab20cfd47929c6473c9904185830a0a2c14d9062830b41c4164929282c70b2483c415f8b4a521448186b482b70b2415c9296825716cc0a68270806700cc947829b20bd00ce1648032821b1754230810c81d33f7c2d9811681c30abc32e836f065a56aa058c55f076a0eca035c6e900d501a614e8068810f07b40b1828f05a64912042c34128d90206151806880db0d1c000406983ba0002030c7ab0161017e330865c80bb11ccace405ba5ee0dbc1a595b705c605242884041942e334201bd061051641ba019c28b20d90096a71810280430084152828d25410086963828f2531001602781028003008400280010082064a002c021202600048cd82b90082451400291130042404c019802523320174000919b006e10bc8cb84c3030900de0108025233201048a28001006e021445440378042404c0029113004a466402091450002466c18a88810fe6016cae34005804200dc0129199010a00848098001233600dc8ce8289004a4664020914511520c5444088890fe61f64002405b85de12ca002c021202600048cd919d051201740438f49000a0204a42944505de22a40ad40378002466c0109013057200948cc8021202601048a2805d0002466c2179197006e070c8d1861100b612f40c2405b85be00848098041228a0174000919b0e621c2c454831511121f6404340418042404c0208001233601848cb844301c90106000802100c2465c020909508be045c067845126a22ca2020c061232e01048ce80690042404c01b800123360394043805b00be433c8bf861f286e0652034c001233600848098061232e039403f87d7110e0c54276959880c301048ce8021202600048cd8061054e42fc8cc4061808246740109013085e01848cc40418042404c000919b0c9a3d24114936b232a4694a5680692331009601080612025008607080250862466421e919d0c520084000919b062a22049d288b305da0c14867848500da04aa012c0e1012a009484a802101c2010476e80cf168613e4480857f09f60364867887d03fe2422012d1970042038422f8025019e2d0c27c8b28804b0254070402181c20254276806501c200048cd8025233210dc2188389233a465c8d080e90d2e18940109113212a187c8a2844111510096000919b09e24514276806501c201040bc9113004a057c2288653033e537484a419f89f602740cf85ee82bf057c070c0010635021643b8f4880c300048cd82a7010a00048cd806101c206fc27684f1228a4dac8bf8f49042218ec8ca81d3270a444c8d18033098a061604381850fad074e000919b02f6451427881bf80c200048cd831511024e9418282e7037e121c86740e1800203848cd41c389822fb44268185910e0c22070c069234900060c28539030a00048cc8435202603848ce80411dba3d241149195044252144cf8883050e22342b583a50e0500060e1919701c20fa408181d300ca00040ef9094800303848ce845f045e220c44691a1090a0002117c0e100b203aa0efc10b019d074e29881848387061421d9013085a466403080e1233a18a40e18189222600cc0678087022a)))) (q (q (ReplayFast.packedGroup 6 0x498c96794b904364792001c45b000a1b040058009010615ac06780dd0196066c001802b060e047c1a382148007002400580dd0452000c19987bf00ad000e0028175035a0e1400480830016066c2b580dd0196211446a836d0eae04cc1548159106e047c11580030266066c004856b03ce0202001c391035a04cc154800502ea0e1400480830016066c2b580dd0196211446a85650926194400185ed065606f2001c0030bb6177c1c880090106002c0cd856b01ba032c42288dd1032236c4148229001203743db85ab119e04cc2b58e3d27c209bc88b81610e21000e1c880dd019600242b580030795015e014800901ba015c0fd81f90bb606c400881e904b5015e01480090ad6033c0758f2f012a1354170921d24b2082c93f40298012033c02c865f0056015c02c80290c7e0c1cac6833103fa39dc00e80110595016601481f326de0882014c02900af00241bc80ce80770e3c97c4029801215ac067805700b200ec014811701921ba40529033040602aa01dc0090ad60a84046803b2066080c80f861527521b7c841403b811a002406e86b7007608c40048371001e0f0413381e3275100ee00480dd0075016602b80090ad6088c10c820d00b21ba4046920b2316002c199922280b3015c1068219001215ac0678029022e032437480a52315015e00480cf01ba0164000806908b2045c06480a500ae081c11491fa80af029402b9042814b002406e8fb880af409c00081cb0012020c02b865f0ad6037430386d1208a51fc13993a90bfa412430987090c6a06a465188470d3a19cc33a83d880d3023402c8001014a081c03491fa814b02340349042811b002406e806d840246fa034c00901ba002c35b4059819e045c0058e388053045c0648e388013029401480090d76033c078808d0f3601a400283af00b2045408b80df013a182c084807b00da0312052cf81001302343cd835500d2023400281750d7206640d680290d421e6c0d780cf02660aa4052845b0aee0ebc00580590652066c14c8115022e120c0ee88e5013a047c000941101ee0d0c053814d01521c5c05c80090bda14ac1ac84e7009e27b2055d01f041a462a054c3670eae0cfc1208256814f037411e40a5811a04cc034800502ea06640d6879b035e0b6c08f800b0906066a014c0690052023400281750d7206640d680cf0f361c043388703035e1d5c1aa83af001604cc02c819b022a045c1b382a926de029c24181dd023e352c1c88a3a8053033c046879b0e06018431d87010c1e4a940348ffd005203c406e83af0c96197402c8521022a045c04e827a811b023405283bd08b502960468069035e00140ba81ad073e192c7c08385023e066c09980b1019e051404680690f560e541cf8f81075e3b8c02c81c6811b02a403481af011a15dc1b681970eae033c00280dd02ea02e40d6865100161ae40cd80d701c604cc15480ef11ce2894abb80fb0d4203f40d387fb100620dc470822b045a4c2c08f8711014a1ffc9e180f7029a02aa07ec069035a04cc154819b035e1d5c06780a7022e18341a3800104de08fa077c577032e1d5c3fe92fd1222090c2da40e380d20234002800b033606b405c8175035e0db407140d780d20234002800b033602a432881ad017205d40d7836d01ae038e3df811f04a2159206bc129000a05d41b680cf01ba04cc09680d701aa17b405585650ffe094408f40d5855215dc1b68165058a3be2055c4b50a560d64a5383db0e1902a603481af011a15dc1b681970eae00140ba80b9035a002c35c85a3033602ac33f95471462228c46f85ed0d421f3c2da8129015204cc15483c7057a13dc06b822b023e14ac1c893c31d720a4c0f789bb04de0a32054c00b03360dbc3df8333023e08b454f408d88b601a419b80dd011a1c4400580cf2aae06bc0d6819b0266194415f88db10520d22046c00b0d6501e654d870080d30c1c06a88a1000a033c015811f0d5256d4034845b011a01e405481ae816313dc32840a98ca213dc0cd4079914202e40028175019e00ac08f838f0c6623b4198880b074e01e40898115155605a41678a5e80f30d0c00280cf01be073c4488151056a0c8403c86490e2a2802046c0cf0056047cada85d3114216dc00285e305320a740008a6d037501a645080cf0056047cada83732aae52e409980a911aa238c034808c815302a415982bf00d21652054c0dd0b7601a41ec406d8b5625c2013d153114d0026515956e800b0e4c19a80cf004e15ac0b781f1000a1cd407d87ab10b9001606780270ad605bc00280a90ce204347b680cf0012116c0d780b101fa15d441892fd00da2712058c00908b606bc19483af0f3606d44e240a9819e009c2b58f6d00160a640b789f901ba02a419480e3075e02c408f87110d3e1d3c0d991ed24da003412380ee8153043407e80a9019e27e41c1811e81c7002c1c980cf004e15ac54c81af13f20ca41d383af06861e6c3d5811f01723a5c071819c821b05442e880df2862033c7b6800b053205bc14780fd03e204342e985970bfe0d8c294410d853a0a14116810d055a06ea07ec0cf1eda002c14c816f13f203f2054c0cf1eda002c14c816f13f202a407ec0fd0c82000414e85ac815302a441a881f019e009c2b581f1001606cc38086a113c2066a0d9c83311d2033c013856b0f361eac0d941f18512033a054cf6d02de) (q (ReplayFast.packedGroup 6 0x86605c811f02a5085e10f82170431087e10f821724b1087e10b92d30dba4b3210cc21925c21b6493342198dda1b5493042178dc6085c96b86d324bd085e36786e70dc2496a103c0fb0e95080607e80ca8017035c00541a183420b0c14592b483434a3c14b929e829748f414b9238810b054c081400b8016021410381a1042e040c0c3814b01a21a6a0a5c2070342085c081808d02ae1c541b88017254e081c0428217020603f40c593230696052c14180ea834306841fc80d10401068607d80858342197c10c80ad010a09520d0c2190df6068405683e900e6095210cd3810c324c3c4a78219034203441d289770d35068637d81a084334b244a78194834304d40dc81a1235d085e0b391e084173d2438c89652045081e37d865e840b04ac06b804083e34e341ef85b307c2176c3318134815b02b4112412b85a604ac82b828b20c906ee8c18781022906860a8895b04a905ce984953482db4574278921282570a6c164928681e701cc1f480fb023e07ec0f785090a0e05b47744041823e03ec02080b500ad023e08f890b0a06023a071d12924ba48c416081a2818304140ec890921e6436c10f9104816b02c40cd40af853e2bf2039c073005a056407d811f03f20214114804100ad025e016815880bf18ec02f407382a201240398621041501ce12e811f01f601040578049005a03048e291ab016a025c0399522816b047c07d8041015e097406091c52386012427681cb048202140fd820b12f605e40b691c7120617e437191cb2232099405a40c1823e03ec02080af078600b427680c124ee0abc30080e30396090404281fb12f605e40b6927b12061b8c93e912f240e18ac05a40e38786047c07d8041015e00b4157823b24ed030612e811f01f601040578049043e038c04b80730181038e10f825d023e03ec02080af048207ec0b689030183081490840b5898a0a1c18540af809201d42188096815b08ec148824b251102ae0558219040640ca054c295014f2424057409f89962ab202fc0e300bd02561688b4c811f02c40d0931a810f0fd4825408581f60214016819b0162047c020815900ad0216042819b01f602c40b980cb01ae1a6c30c81511c361fb41b88976810b03ec065819b016205cc0dc86fb00d901a610380008043022404a8041023e0fec06f802d004201a4350808f013e076437f930f05e6089404382170109027e0168021049e01a4350825f279d023e016809502c9021614880a680d30254016816501120254020811f07f601a40168021049e0104044804b010a06ea010c04b022600840798089012a010408f83fb01be06ec1bc81d900d301a411d8297255d01a696182912565012e06b80ca8043032c06b8041011203740898109012a023c010804b0445008604480950082153c095802101ba044c084802d218e022404a8041023e0fec0168165039a055c112869b21aa02b4034820e8043010404480dd0226042404a811f07f6037c016808f02ca073402587bf00561d3c08881d70d3e088c0748021257d010605481cb005a02540ac8041011a288a020c02d01520254047808900820bc405a83fb121608aa020c1cb012a03b4074820d005a0ebc0b281590152023c060824f01b6550404f809500ce521404481f10486083c9e180408487025404494c683e30984a63820f278631ec14e8cd0818303a408980c10fea083c6c78c7b0cfe07c2054c0a9039600b404a80ed01d20594112c225250e0a5c94a422585160b0c95540a9812a0a440544085a79e00ac7d28084842f085c11282f48007120400141ff83fe000a0afc15f000504ae09580028387070c0014241863e000a0fbc1f7000508fe8488002847b105c0014237846e000a116c4f9000508ae15b800284532fdc00140cd819a000a111c2770005039e073800282af055c00142219242000a025c04b000507460e88002843b560c001421b8816000a106c2750005082e10e800283fb133400141fb8ca6000a0fcc451000507cea72800283e309fc00140ed81da000a0f7c955000507a6435800283cf0da400141e39452000a0eec83d000507564798002839754c400141c990ce000a0e3c519000506f63c8800283771dfc00141b58d62000a0d9d4f1000506be9df8002835b57640014007800e000a0d4c6af0005069e5fd8002833b4c14001419b8392000a0ccc2ab0005065eab680028323526c0014175a622000a0b7d48700050596a7d800282b3527c0014151a812000a0a6d42b000505069ee800282674e54001412da6a2000a08fc5a5000504362de80028203149c00140fd8a6a000a07dc52f000503de2bc800281e314e400140e38f52000a06fc5a7000503762d4800281af1ed400140d18f66000a067c7ad0005032e2e48002818b171c00140b98b86000a058c57b000502a60019531005a0254076824b000603a411d94fb2511029e1259270814b0644016818e811b0d7400b820080d701ac0ea40838006169408b80c3022a1b2c081821d08de11a42ed85dd041e24cc138406f8006045c08a81352a6206e403d85a508de425c107406991060ac202cc05905920b0c83f4059a54209f4830405784da2d32014c13b00dd002e0688b288013111c08040058a66000e001800901ba001497b8141072a14041aa400581ba002400180cf2aae002c34d86b7066e0dcc014869f0e22) (ReplayFast.packedGroup 6 0x1a5402580f10cb901361b8823512fa1a148df403f8c722652017c03506e2055c1c8802f0462441c01f8099263900fe1188391218e02644e04035806a055ca6082d90ab500d61b88105152e264408b80a3014209ac01a8097006f023432c4035828a07ac0f340138162190c09f4011a61e013c09281f2801b0384805400b85462af2000c00102b203c432f8013000203f407880350112002c5c993ad0bb6213c075400b8002056401a8181030e000400680fb01e2002c008810b08ee00dc0a5822f0dd2363c23090b3052e42c201bc0f101f6054a008c0f101f603f40068001002600d40c381810016054c0a5822f0dd200444ba940d040d00463a7811121ee4a842f092908017002c08982f300ca054c109814a8017042c008800b075d0046096855708aa004201ac0f101f6021407880fd0002004c08a80190bb638d4797401982ce0f92009c00102b203c432f8001001a43441c7802b06860064009808903020be200cc3af019e434407e80fb01e203a40b383e5021e11d40c08169022d004e07d80f10206232c253400181fa03c400980e90316045408b8189001a03ec19983310002035c0fa81bb130e12440198007034607b480b82c72009000607e80f101d2045407d865f020601ec3fa83ff02660234323800102220162009c18b022e045407e80f10192030c199833103ca004c237959d12ba0f940cc80010bb638d400c81d71295006606b81248027062c08b80c301920ccc0f280fb01ce199c19881150306003407e80f10026035c0fa8153006e0064344869f0dea00cc0d181ed20ba415480b900b090a13d42b140138cbe040c02c88cb02220b8418e400d81fa0f0c01a800d03160ccc009400d878600d40068477018602dc4b784eb01e203ec07e8153007e040c009804d0332056402d404d87861f04081403f830e0604008c9791471003601f80f101f600d40a982c305160f0c006822f0206491c0c5806a801b00fc07880fb01fa00d40a982c905160f0c0068063022e00443748d8f00e20624803807707860894026953b05ba4ec432e803700660cbc31c84c700c216c203bc071031203c4145803501f603f40a9803f00c60b241e1821f18aa005c009875528cd01c601f80f1006a03ec0a9800d0786018c008806b8dd205646c7406381e2018a006c0f1001a018e0c58164807f03c407d80fd006a054c145845d08be03e400690b50302042c8b785d1036e43f201ac0f101f6054c0318117006a116407882c905160f0c035803300e2401c01f83d1098e21343f780770306403408d813105760b1c16b901880ef401c08a811708b2063482780770c1204641dd407181e2018c1e18103006a045c064818902b207341ce406b80c60f0c081803501fa045c06483a901e20d542484063806a116407882c305160f0c07e80fb0316061c0c0815300ba197c10b916d24f2046c30481a1075e07340d694230d3e03243df846503cd01760c58158806b03c401a80f9059a03f46cf403581e2002c16182c9078603ec0318117022a00d40dd801101e20a2c164860f05e6197480c863f00b9018e078800b03160eba02ec203205900d682081d321021bc46c7401381f603c404280f1001a117400082c9051603ec00981bb030a07f41148d8f0332056401a8189200d00d634f85e9006500664c781b4802703c406b865e8023004414582c92079004681d829b2471000607886cb0002197c00686e500321b8c374820f20820b2414d923d248e538c08a80e90fea020a000c011000203c4009822f2992083a009c6cb02f90046000825d002201ac37880348023097410780f100920f9436580cf26590006008825d041e03c402483e50bba176c5c994150d961ba43718001002607fc35f40138316061c071401181e2004410786e90dc648f414594c9248d0046365865e801b056c00681df00e24e34058959d009e3a94008801301890046008800d057206fa009c15b001a077c038938d0162567402784790aba2e4c008806300260a6c02e40718022003415c80fd037d0176134813915d900460ad800d03be018c8348e1d052206fc0088013040205c2009c10d02e2045c0b384cf28ae2832008c00d03be056c8348291037e50d470e806300220174844810d00e2420c242801320123fdcaef809a80bb00348348291037e056c0ef805d009e56740808b4300622cd202ec79b002202c475280c48027013c02e4011801a077c0ad9069052206fca1a8a0d271a013c7fb80110026402405e94dc82b700340ad9069052e41e20adc27d05364ac204dc1a51571003604d800d0586058a04dc00d0c7a069c1e1815b01350036006819f044608ac0bf82b9258108ae111872926f600440a8959c8447003494d863d033e069c0ad419f801a416ca279078801b09f482d800d047641d2006c00d02022e4c326941f1239003646590330e464004af988c729c6403c006908305f609e42448d25033e32da0bfc0fb01fa069c1fd85db02fd085e10b8297058644ca10bd137051644d201bc03705920a6c94842078d3e075c0d041f38cbe4cb410b81030c3a088cae981f30206187410082250bb6177c10c8207077e52cc0eb8111257e0a5c96c422597261854081421fa07a41a412390188433008406580d7043e045c11182190cbe04d2111c0f701623f7a10fc21f0096197a10fc0210371))) (q (ReplayFast.packedGroup 6 0x9640a7400f801600dc06580d10f3606f400480030cbe00d401c93a92376004c97b8017000a0704097800f03a22514a8e832908de00cc08885fd2036068c0408c6900620332007d2f70006197c0e0812f001209640ee80dd0cb2179c8dd93a90196034401a80b3001e06c40e493f70472029a007c009037a000c007802e802f00e4001865f001600dc06580d1001201b400b80f7128607040b3804f00aa09a401140178016000c32f8039017203740e0803d007e251400b816701b60cdc4a1403f8006015a01ec003004e015a009c00907220e8c00981928073000c00594610cbd00de00480031dda18ec004800306620ebc067810f0cb1002e005842f006e002405981c3022900de31e8009006e23ec0c94037801600242ce800b085e000c00c8035038e18f41998009014a54849ae4033824e075c2fe400b8006197a004c0090006197c0a88009000603cc10d80fb1676002c06581d1128a04543cd832906660cc44c3830d147a005c2fe901b03ae068c0408c6918fe00c661f84c503c1002e001822d00ad00260048003008100260048333001604bc198821b01f6047c07681fb0d3e057c0188935129500c607d81350442002c05a8b3b0432009c4a2811502ce0fdc06d81570211002e07d81b8801300e4005803101f6064c0ca80290436071408e814f00a600242828036801700c407d81950052086c07b8143047a002a018c0fb032605ac0ca811d0066047c05d822d007a051c018403d829e014c0288009283e3d8201cc33301f6001e86380068067152c0cd400780660ccc014940d000606ac003400d921243ba003c3330052001c39a800c800f000c1998029169a047c97b838106963db408283af01a20c1ca06810706de001c0ce80391f3a3e24172812903b600f402b81dd0082022c072403d875e03443cd89af04a61e0c473809f15fa15dc10a803d15d900e619980291eda0414a068003020e00aa019c33300523db40828307281a000c083874f03b204ec015c90922110036a06800d00560c1ca06813a80570ccca06819d023e0114065879b167604140018107121243cc5a68ad716aa2cd458782f70501003600181d8800f001c07e833301264c241b78149014a03dc0a0819b001a22dc09e8864801b001c19980fd029207ec07b800d0336032c05294e12b6a053400940078056052407e8033005a001a019c14901fa0ccc0ca4031811e0582015c0fd029207ec11f4011966a13b4001802b0402032c1d781e90316054c32f8011020500ae6dc80030f3603446d98db7018e15dc1b68c0f006233d40198d252b6a00ac6308317196d00ce1c685771386035444a88e701de0ca401e8c608063000c6d980c7181e36e427683070666431c3a78d25020e076439e80f5114500a60e88218802703c40e8801301fe03741c981cb074e0dc4011c0d101ae06f40144013802603c40d48023032a04740bb807d01ae06f40d481d1020e24240ec900321e60844874401381e207e40e880b301ae06f4018807f006606a40bb811d032a10c401c8013025a08a417980c08073034401bc1bd001500ce0e880b301e203440de80ff01ba072c005403183a203c406b803101fe03740e580568063035c0de8107027606ac95e910925aa1a64934402383a203c40fc8865004605e40918015035e034406b81bd087a4f7c11f8057025a08a4069826305e646fc7659535005f04ec017400383ee000a012c0f10042009c048810908f6073c75c80bf029d003607b81490e4d000e001804a800f08640ca80490071000e00380370006045c0218158800700dc0598abd01fa2d0c01280070006035c0fe800d1726049451380530162064423c8b350e9e12843468031239a2bb40238245216d003601b8003161e2d0c0128159005a060c0d6800d02aa2b5a012c0370e5200cc01b807502fe0092019c03707f5001e02c804b01fa016c826805d000e025c01f805f092200ca02fc0fd007e54fc49a4007806e02cc02d80d903c6035c003405d80b600dc394405b8096016c0bf805d006e009606b802480bb016c02580370cad016e025805b00ba040a02dd30f01ae1c12026c2191212082201bc11f01f6072c06b8175006e07dc07d81f0806f07dc07d8037009a04ac85f81f700ce03ec065805f043901360fb803701f6423c10280ca806f03ec0dc80ad07d201ca012c0250e05006606880ca8023045c00c815300210036006829b0592459a01ad3a3270e0ccc0b9402f835624d49724007802e0dc41d783ad069a0d544be802d0c1e032c07e80f1046e311c2488007126a00ca005c00b16a9005e00b81b302ae0454089802f0c2a0bcc01a80cb087e05f432e85e500f100d606b8378805f005c08a8113019200b41b88159074e26843078036802f016c0178105006a024404e860b138e042c084807b002e00fc026405b805e041401a8091013a182c4e3810b021201ec00b80c90bb618e402d80610cbe03c40c781c102920f9a030c0d70e01016e064808d007f0ccc0ac401781920dc49d58017007e25f404680598002012a01fc0170c760dc40d9803f06a60d34334832703aa197c078808700b2016c03084df0fd608cc80d820302d901868f592690406489202dc1110da21ba4822806923f9016605581d924c1005e0648017069a0754026c65f0cb203c4a304017809a005c1b8897d0c1e) (q (ReplayFast.packedGroup 4 0x33c004874f004204ec001800b0356041c9348b4d016603740d683931cfa05e41d390c3227e0dc40d28aed053e2ac2005c005004200b4a708aed218e000c0108b4d21aa02045824007820a0032002c1ef001e072c00b8007001e002c00280ed043208340138945022a059c012815701b5001600280150012004c0058007025e006200bc005002a0024009800b000e04bc0d681a902ba005c00cc74f0276082a00bc167125100560048005296a04d2003c333000d003e00281350026005ca42800b066604bc00480df0e9e03740028003019600641d28015031e2524007801d00f60454059814f0036287c026401b87a60f5c011801b12ed003e00580151292063c00b80cb074a0e8c00c8013290a0ccc2aa8553000a0024001935d07f6425c2f385db08e2421c1af800f003e17dc01381b1044d003e00c800b002e0ccc09780130012037c3a780dd000a000c09b800e802b00640098017290a002c199812f0012037c3a780dd0a8a153c002800302f6005403f91cf024205dc9ae85db08e21394007c3e700522514037846f001d00a69db80a8802f03740098005001206540c9811d02ee01fc09a4013800a00241988193026a1004a5a803a801f0444019400b837200160048003001600dc007838f0662297c014819501660c1c32f8057000a) (ReplayFast.packedGroup 2 0x2405881970002000c00280f1012a001a000c001000900260028001007d001e0048b430166004455c4005800a00840168003075e033c5a6800b001a05bc868837115da06ac08380af000d00360048005004200b41d780cf02761d3c00580030356041c006810500550036002802d075e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37360 : (runProg 6 (evenMask 217) (s37360,get4 s37360 0) p37360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h40 h60 h76 h80 h88 h96 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z6743,(R u1 Z3 1)⟩,⟨Z988,(R (R Z4504 u60 60) u124 124),(R Z7576 u88 88),Z988⟩,⟨(R Z1817 u103 103),Z5280,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),Z5980,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3725,Z6873,(R u65 Z130 65)⟩,⟨Z1172,Z4688,Z7719,Z1172⟩,⟨(R u40 Z1980 40),(R (R Z5507 u60 60) u124 124),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2755,Z6142,Z2755,Z2755⟩⟩,⟨⟨(R Z348 u103 103),(R Z3994 u8 8),Z7154,(R Z348 u103 103)⟩,⟨Z1383,(R Z4825 u8 8),Z1383,Z1383⟩,⟨Z2224,Z5641,Z2224,Z2224⟩,⟨(R (R Z2890 u88 88) u104 104),Z6396,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z600 76),Z4228,Z7490,(R u76 Z600 76)⟩,⟨Z1553,Z5122,Z1553,Z1553⟩,⟨(R u109 Z2360 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3232,Z6546,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,Z6803,(R u65 Z27 65)⟩,⟨(R u20 Z1005 20),Z4584,Z7622,(R u20 Z1005 20)⟩,⟨Z1833,(R (R Z5311 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6016,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R Z6959 u88 88),(R u65 Z232 65)⟩,⟨(R u20 Z1208 20),(R (R Z4723 u60 60) u124 124),Z7757,(R u20 Z1208 20)⟩,⟨(R u40 Z2047 40),(R Z5551 u103 103),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2787,(R Z6188 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7215 u88 88),(R u65 Z446 65)⟩,⟨Z1409,(R Z4869 u8 8),Z1409,Z1409⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5682 u103 103),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2966,Z6432,Z2966,Z2966⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4334,(R Z7508 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),Z5161,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2397 45),(R Z5821 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3272,Z6582,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R Z6823 u88 88),(R u1 Z45 1)⟩,⟨Z1099,Z4615,(R Z7649 u88 88),Z1099⟩,⟨(R Z1865 u104 104),Z5453,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2612 113),Z6058,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z285,Z3843,Z7030,Z285⟩,⟨Z1321,(R Z4767 u8 8),Z7818,Z1321⟩,⟨Z2150,Z5572,Z2150,Z2150⟩,⟨Z2835,(R Z6248 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u76 Z497 76),Z4152,Z7290,(R u76 Z497 76)⟩,⟨(R u93 Z1484 93),(R Z4890 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z5754,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3023 u60 60),(R Z6472 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4384,Z7528,(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5182,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2482 u104 104),Z5841,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3321,Z6652,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,Z6846,(R u1 Z92 1)⟩,⟨Z1140,(R Z4646 u103 103),(R Z7678 u88 88),Z1140⟩,⟨(R u40 Z1940 40),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6096,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z314,Z3879,Z7094,Z314⟩,⟨Z1353,(R Z4803 u8 8),Z7845,Z1353⟩,⟨Z2183,(R Z5609 u103 103),Z2183,Z2183⟩,⟨Z2851,(R Z6356 u88 88),Z2851,Z2851⟩⟩,⟨⟨(R u76 Z542 76),Z4184,(R Z7336 u88 88),(R u76 Z542 76)⟩,⟨Z1500,Z5096,Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6506,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,Z4446,Z7555,Z926⟩,⟨Z1760,(R Z5239 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2509 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3376,Z6683,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3463,Z6759,(R u1 Z8 1)⟩,⟨(R u20 Z993 20),Z4556,Z7582,(R u20 Z993 20)⟩,⟨Z1821,(R Z5286 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z5988,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3732,Z6877,(R u76 Z172 76)⟩,⟨Z1187,(R (R Z4699 u60 60) u124 124),Z7735,Z1187⟩,⟨(R u40 Z1987 40),Z5522,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2774,Z6150,Z2774,Z2774⟩⟩,⟨⟨(R Z352 u103 103),(R Z4012 u8 8),Z7168,(R Z352 u103 103)⟩,⟨Z1389,(R Z4840 u8 8),Z1389,Z1389⟩,⟨Z2237,(R (R Z5647 u60 60) u124 124),Z2237,Z2237⟩,⟨(R u49 Z2895 49),(R Z6404 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4242 u60 60) u124 124),Z7495,(R u76 Z607 76)⟩,⟨(R u29 Z1567 29),Z5132,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3237,Z6554,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z6807,(R u65 Z31 65)⟩,⟨(R u20 Z1009 20),(R Z4592 u103 103),Z7630,(R u20 Z1009 20)⟩,⟨(R u40 Z1837 40),Z5426,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2578 49),Z6024,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z3800,(R Z6979 u88 88),Z255⟩,⟨(R u29 Z1255 29),(R (R Z4728 u60 60) u124 124),Z7762,(R u29 Z1255 29)⟩,⟨(R u40 (R Z2055 u8 8) 40),Z5555,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨Z2802,Z6208,Z2802,Z2802⟩⟩,⟨⟨Z459,(R Z4046 u8 8),(R Z7232 u88 88),Z459⟩,⟨Z1413,(R (R (R Z4873 u8 8) u60 60) u124 124),Z1413,Z1413⟩,⟨Z2270,(R (R Z5690 u60 60) u124 124),Z2270,Z2270⟩,⟨Z2989,Z6442,Z2989,Z2989⟩⟩,⟨⟨Z714,(R Z4340 u103 103),Z7512,Z714⟩,⟨(R u96 (R Z1654 u88 88) 96),(R Z5167 u103 103),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u109 Z2412 109),(R Z5826 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3298,Z6590,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z6827 u88 88),(R u65 Z65 65)⟩,⟨Z1109,(R Z4623 u103 103),(R Z7655 u88 88),Z1109⟩,⟨(R Z1869 u104 104),Z5469,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2616 113),Z6066,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z3854,Z7066,Z289⟩,⟨Z1328,(R Z4772 u8 8),Z7825,Z1328⟩,⟨Z2157,Z5577,Z2157,Z2157⟩,⟨(R Z2839 u103 103),Z6266,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4159 u103 103),Z7310,(R u76 Z501 76)⟩,⟨(R u93 Z1488 93),(R Z4896 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R Z5762 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,(R Z6478 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u12 12) 16) u32 32),(R Z4392 u103 103),Z7535,(R (R u16 (R (R Z803 u8 8) u12 12) 16) u32 32)⟩,⟨Z1733,(R (R Z5190 u60 60) u124 124),Z1733,Z1733⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z5850 u60 60) u124 124),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3328,Z6660,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,Z6851,(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),Z4655,(R Z7683 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,(R (R Z5491 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z6114,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3883,Z7103,(R Z321 u8 8)⟩,⟨Z1357,(R Z4808 u8 8),Z1357,Z1357⟩,⟨Z2187,Z5621,Z2187,Z2187⟩,⟨(R u40 Z2856 40),Z6366,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u76 Z546 76),Z4195,Z7356,(R u76 Z546 76)⟩,⟨(R u29 Z1508 29),Z5106,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),(R Z5790 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3180,Z6514,Z3180,Z3180⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4458 u60 60) u124 124),Z7560,(R Z932 u84 84)⟩,⟨Z1765,Z5245,Z1765,Z1765⟩,⟨(R u113 Z2513 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3386,Z6694,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z6793,(R u65 Z19 65)⟩,⟨(R u20 Z997 20),(R Z4560 u103 103),Z7599,(R u20 Z997 20)⟩,⟨(R u40 Z1825 40),(R Z5290 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2550 113),Z5996,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z180,Z3739,Z6918,Z180⟩,⟨(R Z1195 u88 88),(R (R Z4710 u60 60) u124 124),Z7739,(R Z1195 u88 88)⟩,⟨(R u40 Z2032 40),(R (R Z5529 u60 60) u124 124),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2779,Z6160,Z2779,Z2779⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4018 u8 8) u103 103),Z7202,(R (R Z402 u88 88) u104 104)⟩,⟨Z1394,(R Z4847 u8 8),Z1394,Z1394⟩,⟨Z2241,Z5652,Z2241,Z2241⟩,⟨(R u113 Z2934 113),Z6412,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4247,Z7499,(R (R u76 Z614 76) u80 80)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5149 u103 103),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u45 Z2383 45),Z5812,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3258,Z6561,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,Z6812,(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z4603,(R Z7637 u88 88),(R u93 Z1070 93)⟩,⟨Z1848,Z5437,Z1848,Z1848⟩,⟨(R u49 Z2588 49),Z6032,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3816,Z6992,(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),(R Z4754 u8 8),Z7782,(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R Z5560 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2812,Z6216,Z2812,Z2812⟩⟩,⟨⟨(R Z483 u12 12),Z4132,Z7242,(R Z483 u12 12)⟩,⟨(R u96 (R u76 Z1445 76) 96),(R (R Z4877 u8 8) u103 103),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u76 Z2277 76),(R (R Z5695 u60 60) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z2996 u124 124),(R Z6452 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4352,Z7517,(R Z721 u80 80)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z5172,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨Z2435,(R Z5831 u103 103),Z2435,Z2435⟩,⟨(R u96 Z3305 96),Z6598,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z6833,(R u65 Z69 65)⟩,⟨Z1118,(R Z4634 u103 103),(R Z7669 u88 88),Z1118⟩,⟨(R u45 Z1885 45),Z5476,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2649 u60 60),Z6078,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z293,Z3866,Z7084,Z293⟩,⟨Z1333,(R Z4778 u8 8),Z7835,Z1333⟩,⟨Z2165,(R (R Z5581 u60 60) u124 124),Z2165,Z2165⟩,⟨(R u40 Z2843 40),Z6278,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z512,Z4168,Z7315,Z512⟩,⟨(R u93 Z1492 93),(R Z4900 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R Z5767 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3049 u124 124),(R Z6486 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4412 u60 60) u124 124),Z7546,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,Z5215,Z1737,Z1737⟩,⟨(R u49 Z2494 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3351,Z6668,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,Z6855,(R u65 Z116 65)⟩,⟨Z1148,(R (R Z4663 u60 60) u124 124),Z7688,Z1148⟩,⟨Z1970,Z5498,Z1970,Z1970⟩,⟨Z2734,(R Z6124 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z328,(R Z3978 u8 8),(R Z7117 u88 88),Z328⟩,⟨Z1363,(R Z4812 u8 8),Z1363,Z1363⟩,⟨Z2198,(R Z5627 u103 103),Z2198,Z2198⟩,⟨(R u40 Z2860 40),Z6378,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨Z551,Z4204,Z7367,Z551⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5111,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u45 Z2336 45),(R Z5795 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3195,Z6524,Z3195,Z3195⟩⟩,⟨⟨(R u20 Z941 20),Z4476,Z7566,(R u20 Z941 20)⟩,⟨Z1788,(R (R Z5255 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2517 113),Z5956,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3420,Z6712,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z6797,(R u65 Z23 65)⟩,⟨(R u20 Z1001 20),(R (R Z4577 u60 60) u124 124),Z7615,(R u20 Z1001 20)⟩,⟨(R u40 Z1829 40),(R (R Z5304 u60 60) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2554 113),Z6008,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3767,Z6950,Z194⟩,⟨(R Z1199 u88 88),Z4715,Z7752,(R Z1199 u88 88)⟩,⟨(R u40 Z2038 40),Z5544,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2783,Z6180,Z2783,Z2783⟩⟩,⟨⟨Z406,(R Z4035 u8 8),Z7206,Z406⟩,⟨Z1402,(R Z4863 u8 8),Z1402,Z1402⟩,⟨Z2247,Z5675,Z2247,Z2247⟩,⟨Z2952,Z6424,Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4322,(R Z7503 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R Z5157 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2393 45),Z5816,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3263,Z6574,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R Z6818 u88 88),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),(R (R Z4610 u60 60) u124 124),(R Z7643 u88 88),(R u93 Z1083 93)⟩,⟨Z1858,Z5441,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6050,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,Z3823,Z7016,Z281⟩,⟨Z1304,(R (R Z4760 u8 8) u103 103),Z7786,Z1304⟩,⟨(R u109 Z2128 109),(R Z5564 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2820,Z6238,Z2820,Z2820⟩⟩,⟨⟨Z491,Z4138,Z7272,Z491⟩,⟨(R u29 Z1474 29),(R (R Z4882 u8 8) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u76 Z2286 76),(R (R Z5702 u60 60) u124 124),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3016,(R Z6460 u88 88),Z3016,Z3016⟩⟩,⟨⟨Z750,Z4364,Z7522,Z750⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5178,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2454 16),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3317,Z6634,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z6842,Z88⟩,⟨Z1127,(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z7673 u88 88),Z1127⟩,⟨Z1924,(R Z5481 u103 103),Z1924,Z1924⟩,⟨(R (R Z2676 u84 84) u124 124),Z6086,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z297,Z3875,Z7089,Z297⟩,⟨Z1344,(R Z4782 u8 8),Z7840,Z1344⟩,⟨Z2177,Z5593,Z2177,Z2177⟩,⟨Z2847,Z6350,Z2847,Z2847⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4179 u60 60) u124 124),Z7319,(R Z534 u12 12)⟩,⟨(R u93 Z1496 93),Z5068,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z5774,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6494,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4438 u103 103),Z7551,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,(R Z5227 u103 103),Z1753,Z1753⟩,⟨(R u49 Z2505 49),Z5862,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,Z6678,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,Z6869,(R u65 Z126 65)⟩,⟨Z1167,Z4671,Z7699,Z1167⟩,⟨(R Z1974 u104 104),Z5502,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2748,Z6131,Z2748,Z2748⟩⟩,⟨⟨Z334,(R Z3983 u8 8),Z7138,Z334⟩,⟨Z1374,(R (R Z4818 u8 8) u103 103),Z1374,Z1374⟩,⟨Z2211,(R (R Z5635 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2871,Z6386,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z593 76),(R Z4222 u103 103),Z7390,(R u76 Z593 76)⟩,⟨(R u93 Z1532 93),Z5118,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3208,Z6535,Z3208,Z3208⟩⟩,⟨⟨(R Z983 u84 84),Z4495,(R Z7572 u88 88),(R Z983 u84 84)⟩,⟨(R Z1812 u103 103),Z5271,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,Z5966,Z2522,Z2522⟩,⟨Z3430,Z6734,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,Z6744,(R u1 Z4 1)⟩,⟨(R u20 Z990 20),Z4507,(R Z7577 u88 88),(R u20 Z990 20)⟩,⟨Z1818,Z5281,Z1818,Z1818⟩,⟨(R u49 Z2527 49),(R Z5982 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z139,Z3726,Z6874,Z139⟩,⟨Z1173,Z4692,Z7723,Z1173⟩,⟨(R u40 Z1981 40),Z5508,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2757,Z6144,Z2757,Z2757⟩⟩,⟨⟨(R Z349 u103 103),(R Z3996 u8 8),Z7155,(R Z349 u103 103)⟩,⟨Z1384,(R (R Z4830 u8 8) u103 103),Z1384,Z1384⟩,⟨Z2231,(R (R Z5644 u60 60) u124 124),Z2231,Z2231⟩,⟨(R (R Z2891 u88 88) u104 104),Z6398,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z601 76),Z4234,Z7491,(R u76 Z601 76)⟩,⟨(R u29 Z1564 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),Z5805,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3233,Z6548,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3551,Z6804,(R u65 Z28 65)⟩,⟨(R u20 Z1006 20),Z4588,Z7625,(R u20 Z1006 20)⟩,⟨Z1834,Z5422,Z1834,Z1834⟩,⟨Z2575,Z6018,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3795,Z6965,(R u65 Z233 65)⟩,⟨(R u20 Z1214 20),(R (R Z4724 u60 60) u124 124),Z7758,(R u20 Z1214 20)⟩,⟨(R u40 Z2051 40),Z5552,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2795,Z6194,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z447 65),(R Z4042 u8 8),Z7221,(R u65 Z447 65)⟩,⟨Z1410,(R Z4870 u8 8),Z1410,Z1410⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5683 u103 103),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z2967 u60 60),Z6434,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z671,Z4336,(R Z7509 u88 88),Z671⟩,⟨(R u96 Z1639 96),(R (R Z5162 u60 60) u124 124),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u45 Z2398 45),(R Z5823 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3278,Z6584,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R Z6824 u88 88),(R u65 Z62 65)⟩,⟨Z1105,Z4616,(R Z7651 u88 88),Z1105⟩,⟨(R Z1866 u104 104),Z5464,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2613 113),Z6060,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,Z3848,Z7032,Z286⟩,⟨Z1322,(R Z4769 u8 8),Z7819,Z1322⟩,⟨Z2151,Z5573,Z2151,Z2151⟩,⟨(R Z2836 u103 103),Z6256,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u76 Z498 76),Z4155,Z7307,(R u76 Z498 76)⟩,⟨(R u93 Z1485 93),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z5757,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3037,(R Z6474 u88 88),Z3037,Z3037⟩⟩,⟨⟨Z776,Z4386,Z7532,Z776⟩,⟨Z1712,(R (R Z5184 u60 60) u124 124),Z1712,Z1712⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5844 u60 60) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3323,Z6654,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,Z6847,(R u1 Z99 1)⟩,⟨Z1141,(R Z4647 u103 103),(R Z7679 u88 88),Z1141⟩,⟨Z1943,(R Z5487 u103 103),Z1943,Z1943⟩,⟨Z2681,Z6100,Z2681,Z2681⟩⟩,⟨⟨Z315,Z3880,(R Z7095 u88 88),Z315⟩,⟨Z1354,(R Z4804 u8 8),Z7846,Z1354⟩,⟨Z2184,Z5612,Z2184,Z2184⟩,⟨(R u40 Z2852 40),Z6358,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u76 Z543 76),Z4187,(R Z7341 u88 88),(R u76 Z543 76)⟩,⟨(R u29 Z1505 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R (R Z5786 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3158,Z6508,Z3158,Z3158⟩⟩,⟨⟨Z927,Z4451,Z7556,Z927⟩,⟨Z1761,Z5242,Z1761,Z1761⟩,⟨(R u113 Z2510 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,Z6684,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,Z6769,(R u1 Z9 1)⟩,⟨(R u20 Z994 20),(R Z4557 u103 103),Z7583,(R u20 Z994 20)⟩,⟨Z1822,(R Z5287 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z5990,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z174,Z3733,Z6881,Z174⟩,⟨Z1190,(R (R Z4700 u60 60) u124 124),Z7736,Z1190⟩,⟨Z1996,(R Z5524 u103 103),Z1996,Z1996⟩,⟨Z2775,Z6152,Z2775,Z2775⟩⟩,⟨⟨Z380,(R Z4014 u8 8),Z7169,Z380⟩,⟨Z1390,(R (R Z4841 u8 8) u103 103),Z1390,Z1390⟩,⟨Z2238,Z5648,Z2238,Z2238⟩,⟨(R u113 Z2921 113),Z6406,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4243 u60 60) u124 124),Z7496,(R u76 Z611 76)⟩,⟨(R u29 Z1568 29),Z5133,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2365 109),Z5809,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3242,Z6556,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,Z6808,(R u65 Z32 65)⟩,⟨Z1042,Z4595,Z7631,Z1042⟩,⟨Z1838,Z5427,Z1838,Z1838⟩,⟨(R u49 Z2579 49),Z6026,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3810,Z6982,Z267⟩,⟨(R u29 Z1266 29),Z4731,Z7776,(R u29 Z1266 29)⟩,⟨(R u40 (R Z2056 u8 8) 40),(R (R Z5556 u60 60) u124 124),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨Z2805,Z6210,Z2805,Z2805⟩⟩,⟨⟨Z466,(R Z4048 u8 8),(R Z7235 u88 88),Z466⟩,⟨(R u20 Z1415 20),(R Z4874 u8 8),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u76 Z2272 76),Z5691,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z2993 u124 124),Z6444,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4343,Z7513,(R Z718 u80 80)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z5168 u103 103),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u109 Z2420 109),(R Z5827 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u96 Z3299 96),Z6592,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z6828 u88 88),(R u65 Z66 65)⟩,⟨Z1111,(R Z4624 u103 103),(R Z7658 u88 88),Z1111⟩,⟨(R Z1870 u104 104),(R (R Z5470 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2617 113),Z6068,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z3855,Z7067,Z290⟩,⟨Z1329,(R Z4775 u8 8),Z7826,Z1329⟩,⟨Z2158,(R (R Z5578 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2840,Z6270,Z2840,Z2840⟩⟩,⟨⟨Z502,(R Z4160 u103 103),Z7311,Z502⟩,⟨(R u93 Z1489 93),(R Z4897 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R Z5763 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3046 u124 124),(R Z6480 u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4406,Z7536,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,(R (R Z5191 u60 60) u124 124),Z1734,Z1734⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z5851 u60 60) u124 124),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3333,Z6662,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,Z6852,(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),Z4659,(R Z7684 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,Z5494,Z1967,Z1967⟩,⟨(R u113 Z2719 113),Z6118,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3884,(R Z7111 u88 88),(R Z322 u8 8)⟩,⟨Z1358,(R Z4809 u8 8),Z1358,Z1358⟩,⟨Z2188,(R (R Z5622 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u40 Z2857 40),Z6368,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R u76 Z547 76),Z4198,Z7363,(R u76 Z547 76)⟩,⟨(R u29 Z1509 29),(R Z5107 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),(R Z5791 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3181,Z6516,Z3181,Z3181⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4459 u60 60) u124 124),Z7562,(R Z933 u84 84)⟩,⟨Z1770,Z5246,Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z5871,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3390,Z6696,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,(R Z6794 u88 88),(R u65 Z20 65)⟩,⟨(R u20 Z998 20),Z4564,Z7603,(R u20 Z998 20)⟩,⟨Z1826,Z5294,Z1826,Z1826⟩,⟨(R u113 Z2551 113),Z6002,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3756,Z6926,(R u76 Z182 76)⟩,⟨(R Z1196 u88 88),(R (R Z4711 u60 60) u124 124),Z7740,(R Z1196 u88 88)⟩,⟨(R u40 Z2033 40),Z5530,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2780,Z6162,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4019 u8 8) u103 103),(R Z7203 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1395,(R Z4859 u8 8),Z1395,Z1395⟩,⟨Z2242,Z5668,Z2242,Z2242⟩,⟨(R u113 Z2939 113),Z6414,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4248,Z7500,(R (R u76 Z616 76) u80 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5151,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u45 Z2384 45),Z5813,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3259,Z6564,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z6813,(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z4604,(R Z7638 u88 88),(R u93 Z1076 93)⟩,⟨Z1852,Z5438,Z1852,Z1852⟩,⟨(R u49 Z2589 49),Z6036,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z275,Z3817,Z6995,Z275⟩,⟨(R u93 Z1287 93),(R Z4756 u8 8),Z7783,(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R Z5561 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2815,Z6218,Z2815,Z2815⟩⟩,⟨⟨(R u76 Z486 76),Z4134,Z7248,(R u76 Z486 76)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R (R Z4879 u8 8) u103 103),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨Z2279,Z5697,Z2279,Z2279⟩,⟨(R Z2998 u124 124),(R Z6454 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z722,Z4355,Z7518,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5175 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u40 (R u16 Z2444 16) 40),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩,⟨(R u96 Z3306 96),Z6600,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z6834,(R u65 Z70 65)⟩,⟨Z1119,(R Z4635 u103 103),(R Z7670 u88 88),Z1119⟩,⟨(R u109 Z1905 109),Z5477,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,Z6080,Z2660,Z2660⟩⟩,⟨⟨Z294,Z3868,Z7085,Z294⟩,⟨Z1335,(R Z4779 u8 8),Z7836,Z1335⟩,⟨Z2170,(R (R Z5584 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2844,Z6284,Z2844,Z2844⟩⟩,⟨⟨Z524,Z4175,Z7316,Z524⟩,⟨(R u93 Z1493 93),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z5768,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3050 u124 124),(R Z6488 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4418,Z7548,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,(R (R Z5219 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2495 49),Z5859,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,Z6672,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,Z6863,(R u65 Z117 65)⟩,⟨Z1154,(R (R Z4664 u60 60) u124 124),Z7691,Z1154⟩,⟨(R Z1971 u104 104),Z5499,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2736,Z6126,Z2736,Z2736⟩⟩,⟨⟨Z329,(R Z3979 u8 8),Z7124,Z329⟩,⟨Z1368,(R Z4814 u8 8),Z1368,Z1368⟩,⟨Z2199,(R Z5628 u103 103),Z2199,Z2199⟩,⟨Z2862,Z6380,Z2862,Z2862⟩⟩,⟨⟨Z555,Z4207,Z7377,Z555⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5112 u60 60) u124 124),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u45 Z2337 45),Z5796,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,Z6530,Z3205,Z3205⟩⟩,⟨⟨Z962,Z4479,(R Z7567 u88 88),Z962⟩,⟨Z1789,Z5256,Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z5958,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3422,Z6718,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z6799,(R u65 Z24 65)⟩,⟨(R u20 Z1002 20),(R (R Z4578 u60 60) u124 124),Z7617,(R u20 Z1002 20)⟩,⟨(R u40 Z1830 40),Z5306,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2555 113),Z6010,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,Z6952,(R u1 Z195 1)⟩,⟨Z1200,Z4716,Z7754,Z1200⟩,⟨(R u40 Z2041 40),Z5545,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2784,Z6182,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z408 1),(R Z4036 u8 8),Z7208,(R u1 Z408 1)⟩,⟨Z1406,(R Z4864 u8 8),Z1406,Z1406⟩,⟨Z2253,(R (R Z5677 u60 60) u124 124),Z2253,Z2253⟩,⟨Z2956,Z6426,Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4323,(R Z7505 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1592 93),Z5158,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),(R Z5817 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3264,Z6576,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R Z6819 u88 88),(R u1 Z41 1)⟩,⟨Z1091,(R (R Z4611 u60 60) u124 124),(R Z7645 u88 88),Z1091⟩,⟨Z1859,Z5442,Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6052,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z3824,Z7022,Z282⟩,⟨Z1307,(R Z4764 u8 8),Z7789,Z1307⟩,⟨Z2133,(R Z5565 u103 103),Z2133,Z2133⟩,⟨Z2822,Z6240,Z2822,Z2822⟩⟩,⟨⟨Z492,Z4139,Z7280,Z492⟩,⟨(R u29 Z1475 29),(R Z4885 u8 8),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2289 u124 124),(R (R Z5705 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3017,(R Z6466 u88 88),Z3017,Z3017⟩⟩,⟨⟨(R Z771 u80 80),Z4371,Z7524,(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5179,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u40 (R u16 Z2455 16) 40),(R Z5837 u103 103),(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨Z3318,Z6636,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,Z6843,(R u1 Z89 1)⟩,⟨Z1128,(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z7674 u88 88),Z1128⟩,⟨(R u40 Z1925 40),(R Z5482 u103 103),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2677 u84 84),Z6088,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z298,Z3876,Z7091,Z298⟩,⟨Z1347,(R Z4783 u8 8),Z7841,Z1347⟩,⟨Z2178,(R (R Z5595 u60 60) u124 124),Z2178,Z2178⟩,⟨(R u40 Z2848 40),Z6352,(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4180 u60 60) u124 124),(R Z7320 u88 88),(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6496,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z883,(R Z4439 u103 103),Z7552,Z883⟩,⟨Z1755,Z5230,Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,Z6680,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z6870,(R u65 Z127 65)⟩,⟨Z1169,(R (R Z4682 u60 60) u124 124),Z7700,Z1169⟩,⟨Z1975,(R (R Z5503 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2749,Z6132,Z2749,Z2749⟩⟩,⟨⟨Z340,(R Z3984 u8 8),Z7139,Z340⟩,⟨Z1380,(R Z4822 u8 8),Z1380,Z1380⟩,⟨Z2212,Z5636,Z2212,Z2212⟩,⟨Z2877,Z6388,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z594 76),(R Z4223 u103 103),Z7392,(R u76 Z594 76)⟩,⟨(R u93 Z1534 93),(R Z5119 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),Z5800,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,Z6536,Z3209,Z3209⟩⟩,⟨⟨(R Z984 u84 84),Z4498,(R Z7573 u88 88),(R Z984 u84 84)⟩,⟨(R Z1813 u103 103),Z5272,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2523 49),Z5974,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,Z6735,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,Z6754,(R u1 Z5 1)⟩,⟨(R u20 Z991 20),Z4510,Z7578,(R u20 Z991 20)⟩,⟨(R u40 Z1819 40),(R (R Z5282 u60 60) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2528 49),(R Z5984 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z141,Z3727,Z6875,Z141⟩,⟨Z1174,(R (R Z4697 u60 60) u124 124),Z7725,Z1174⟩,⟨(R u40 Z1983 40),Z5516,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2764,Z6146,Z2764,Z2764⟩⟩,⟨⟨(R Z350 u103 103),(R Z4004 u8 8),Z7159,(R Z350 u103 103)⟩,⟨Z1385,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1385,Z1385⟩,⟨Z2235,Z5645,Z2235,Z2235⟩,⟨(R (R Z2892 u88 88) u104 104),Z6400,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z605 76),Z4235,Z7492,(R u76 Z605 76)⟩,⟨(R u29 Z1565 29),Z5126,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z5806,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3234,Z6550,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,Z6805,(R u65 Z29 65)⟩,⟨(R u20 Z1007 20),(R Z4590 u103 103),Z7628,(R u20 Z1007 20)⟩,⟨(R u40 Z1835 40),(R Z5423 u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2576 49),Z6020,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3797,(R Z6973 u88 88),Z244⟩,⟨(R (R Z1225 u8 8) u32 32),(R (R Z4726 u60 60) u124 124),Z7760,(R (R Z1225 u8 8) u32 32)⟩,⟨(R u40 (R Z2052 u8 8) 40),Z5553,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨Z2796,Z6198,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z452 65),(R Z4043 u8 8),Z7224,(R u65 Z452 65)⟩,⟨Z1411,(R Z4871 u8 8),Z1411,Z1411⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R (R Z5684 u60 60) u103 103) u124 124),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z2970 u60 60),Z6436,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4338 u103 103),(R Z7510 u88 88),(R u16 Z682 16)⟩,⟨(R u96 Z1645 96),(R Z5165 u103 103),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u109 Z2409 109),(R Z5824 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3293,Z6586,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z6825 u88 88),(R u65 Z63 65)⟩,⟨Z1107,Z4618,(R Z7653 u88 88),Z1107⟩,⟨(R Z1867 u104 104),Z5466,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2614 113),Z6062,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z287,Z3850,Z7039,Z287⟩,⟨Z1323,(R Z4770 u8 8),Z7820,Z1323⟩,⟨Z2152,(R (R Z5574 u60 60) u124 124),Z2152,Z2152⟩,⟨(R Z2837 u103 103),Z6258,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u76 Z499 76),Z4156,(R Z7308 u88 88),(R u76 Z499 76)⟩,⟨(R u93 Z1486 93),(R Z4894 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R Z6476 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u16 Z781 16),Z4388,Z7533,(R u16 Z781 16)⟩,⟨Z1723,Z5186,Z1723,Z1723⟩,⟨(R Z2484 u80 80),Z5846,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3325,Z6656,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z6849,(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),(R Z4648 u103 103),(R Z7680 u88 88),(R Z1142 u88 88)⟩,⟨Z1949,Z5488,Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6106,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z317,Z3881,Z7100,Z317⟩,⟨Z1355,(R (R Z4805 u8 8) u103 103),Z7849,Z1355⟩,⟨Z2185,(R (R Z5614 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u40 Z2854 40),Z6362,(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R u76 Z544 76),Z4188,(R Z7342 u88 88),(R u76 Z544 76)⟩,⟨(R u29 Z1506 29),Z5103,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),(R (R Z5787 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3169,Z6510,Z3169,Z3169⟩⟩,⟨⟨(R Z930 u84 84),Z4454,Z7558,(R Z930 u84 84)⟩,⟨Z1762,Z5243,Z1762,Z1762⟩,⟨(R u113 Z2511 113),Z5868,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3384,Z6690,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,Z6770,(R u1 Z12 1)⟩,⟨(R u20 Z995 20),(R Z4558 u103 103),Z7591,(R u20 Z995 20)⟩,⟨(R u40 Z1823 40),(R Z5288 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2532 49),Z5992,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3735,Z6882,(R u76 Z176 76)⟩,⟨Z1192,Z4703,Z7737,Z1192⟩,⟨Z2003,Z5526,Z2003,Z2003⟩,⟨Z2776,Z6154,Z2776,Z2776⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4015 u8 8),Z7174,(R (R Z400 u80 80) u88 88)⟩,⟨Z1391,(R Z4844 u8 8),Z1391,Z1391⟩,⟨Z2239,(R (R Z5650 u60 60) u124 124),Z2239,Z2239⟩,⟨(R u113 Z2928 113),Z6408,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4244 u60 60) u124 124),Z7497,(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2381,Z5810,Z2381,Z2381⟩,⟨Z3245,Z6558,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,Z6809,(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z4596,(R Z7633 u88 88),(R u29 Z1044 29)⟩,⟨Z1846,Z5434,Z1846,Z1846⟩,⟨(R u49 Z2586 49),Z6028,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3811,Z6986,(R Z268 u8 8)⟩,⟨(R u29 Z1267 29),(R Z4751 u8 8),Z7777,(R u29 Z1267 29)⟩,⟨(R u45 Z2084 45),Z5557,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2807,Z6212,Z2807,Z2807⟩⟩,⟨⟨Z478,Z4124,(R Z7237 u88 88),Z478⟩,⟨(R u96 Z1440 96),(R Z4875 u8 8),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2273,Z5693,Z2273,Z2273⟩,⟨(R Z2994 u124 124),Z6448,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4346,Z7515,(R Z719 u80 80)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u109 Z2421 109),(R Z5828 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u96 Z3300 96),Z6594,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,Z6829,(R u65 Z67 65)⟩,⟨Z1114,(R Z4627 u103 103),(R Z7659 u88 88),Z1114⟩,⟨Z1871,(R Z5473 u103 103),Z1871,Z1871⟩,⟨Z2628,Z6074,Z2628,Z2628⟩⟩,⟨⟨Z291,Z3857,Z7082,Z291⟩,⟨Z1330,(R (R Z4776 u8 8) u103 103),Z7833,Z1330⟩,⟨Z2159,Z5579,Z2159,Z2159⟩,⟨Z2841,Z6272,Z2841,Z2841⟩⟩,⟨⟨Z503,Z4163,Z7313,Z503⟩,⟨(R u93 Z1490 93),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R Z5764 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3047 u124 124),(R Z6482 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4410 u60 60) u124 124),Z7537,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,Z5209,Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z5852,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3335,Z6664,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,Z6853,(R u1 Z104 1)⟩,⟨Z1146,Z4660,(R Z7685 u88 88),Z1146⟩,⟨Z1968,Z5495,Z1968,Z1968⟩,⟨(R u113 Z2720 113),Z6120,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3885,(R Z7112 u88 88),(R Z323 u8 8)⟩,⟨Z1359,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1359,Z1359⟩,⟨Z2189,Z5623,Z2189,Z2189⟩,⟨Z2858,Z6374,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z548 76),Z4200,Z7364,(R u76 Z548 76)⟩,⟨(R u29 Z1510 29),Z5109,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),(R Z5792 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3182,Z6518,Z3182,Z3182⟩⟩,⟨⟨Z934,(R (R Z4460 u60 60) u124 124),Z7564,Z934⟩,⟨Z1786,Z5252,Z1786,Z1786⟩,⟨(R u113 Z2515 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3413,Z6706,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z6795,(R u65 Z21 65)⟩,⟨(R u20 Z999 20),Z4566,Z7612,(R u20 Z999 20)⟩,⟨Z1827,(R (R Z5295 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2552 113),Z6004,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3763,(R Z6947 u88 88),(R u76 Z185 76)⟩,⟨(R Z1197 u88 88),(R (R Z4712 u60 60) u124 124),Z7748,(R Z1197 u88 88)⟩,⟨(R u40 Z2035 40),Z5542,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2781,Z6164,Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4020 u8 8) u103 103),Z7204,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1396,(R (R Z4860 u8 8) u103 103),Z1396,Z1396⟩,⟨Z2243,(R (R Z5669 u60 60) u124 124),Z2243,Z2243⟩,⟨Z2942,Z6416,Z2942,Z2942⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4314,(R Z7501 u88 88),(R (R u76 Z617 76) u80 80)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5153,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u45 Z2385 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3260,Z6566,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,Z6815,(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),Z4606,(R Z7640 u88 88),(R u93 Z1077 93)⟩,⟨Z1853,Z5439,Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z6046,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z276,Z3818,Z7004,Z276⟩,⟨(R u93 Z1292 93),(R Z4758 u8 8),Z7784,(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R Z5562 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,Z6230,Z2817,Z2817⟩⟩,⟨⟨(R u76 Z488 76),Z4135,Z7251,(R u76 Z488 76)⟩,⟨(R u29 Z1470 29),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u76 Z2281 76),(R (R Z5699 u60 60) u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z2999,(R Z6456 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z724,Z4356,Z7519,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5176,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u40 Z2452 40),(R Z5834 u103 103),(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨(R u96 Z3310 96),Z6630,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,Z6839,(R u65 Z71 65)⟩,⟨Z1120,(R Z4636 u103 103),(R Z7671 u88 88),Z1120⟩,⟨(R u109 Z1906 109),(R (R Z5478 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2666,Z6082,Z2666,Z2666⟩⟩,⟨⟨Z295,Z3873,Z7086,Z295⟩,⟨Z1341,(R Z4780 u8 8),Z7838,Z1341⟩,⟨Z2174,(R (R Z5585 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2845,Z6286,Z2845,Z2845⟩⟩,⟨⟨Z531,Z4176,Z7317,Z531⟩,⟨(R u93 Z1494 93),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z5770,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,(R Z6490 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4422,Z7549,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,Z5220,Z1751,Z1751⟩,⟨(R u49 Z2498 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3353,Z6674,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,Z6864,(R u65 Z118 65)⟩,⟨Z1155,Z4667,Z7692,Z1155⟩,⟨(R Z1972 u104 104),(R (R Z5500 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2738,Z6128,Z2738,Z2738⟩⟩,⟨⟨Z331,(R Z3980 u8 8),Z7133,Z331⟩,⟨Z1369,(R Z4816 u8 8),Z1369,Z1369⟩,⟨Z2209,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2209,Z2209⟩,⟨Z2867,Z6382,Z2867,Z2867⟩⟩,⟨⟨Z556,Z4216,Z7380,Z556⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5115,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u45 Z2338 45),Z5797,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3206,Z6532,Z3206,Z3206⟩⟩,⟨⟨Z979,(R Z4483 u103 103),(R Z7568 u88 88),Z979⟩,⟨Z1799,(R Z5269 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2519 113),Z5960,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3424,Z6725,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,Z6800,(R u65 Z25 65)⟩,⟨(R u20 Z1003 20),(R (R Z4579 u60 60) u124 124),Z7618,(R u20 Z1003 20)⟩,⟨(R u40 Z1831 40),(R (R Z5307 u60 60) u124 124),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2556 113),Z6012,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,Z6953,(R u65 Z221 65)⟩,⟨(R u20 Z1202 20),Z4718,Z7755,(R u20 Z1202 20)⟩,⟨(R u40 Z2042 40),Z5546,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2785,Z6184,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4038 u8 8) u60 60) u124 124),Z7209,(R u65 Z434 65)⟩,⟨Z1407,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1407,Z1407⟩,⟨(R Z2263 u60 60),(R Z5680 u103 103),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2964,Z6428,Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4332,(R Z7506 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z5159,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),(R Z5819 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3266,Z6578,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,(R Z6820 u88 88),(R u1 Z42 1)⟩,⟨Z1095,(R (R Z4612 u60 60) u124 124),(R Z7646 u88 88),Z1095⟩,⟨Z1860,Z5449,Z1860,Z1860⟩,⟨(R u113 Z2604 113),(R Z6054 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,Z3829,Z7025,Z283⟩,⟨Z1315,(R (R (R Z4765 u8 8) u60 60) u124 124),Z7792,Z1315⟩,⟨Z2136,Z5568,Z2136,Z2136⟩,⟨Z2828,Z6242,Z2828,Z2828⟩⟩,⟨⟨Z495,Z4140,Z7285,Z495⟩,⟨(R u29 Z1477 29),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),(R (R Z5706 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,(R Z6468 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z772 u80 80),Z4374,Z7525,(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5180 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2467,Z5839,Z2467,Z2467⟩,⟨Z3319,Z6640,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,Z6844,(R u1 Z90 1)⟩,⟨Z1131,(R Z4643 u103 103),(R Z7675 u88 88),Z1131⟩,⟨(R u40 Z1936 40),(R Z5483 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6092,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z299,Z3877,Z7092,Z299⟩,⟨Z1348,(R Z4799 u8 8),Z7842,Z1348⟩,⟨Z2179,Z5596,Z2179,Z2179⟩,⟨Z2849,(R Z6354 u88 88),Z2849,Z2849⟩⟩,⟨⟨(R u76 Z539 76),Z4182,Z7330,(R u76 Z539 76)⟩,⟨(R u93 Z1498 93),Z5088,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z5779,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6498,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z894 20),Z4442,Z7553,(R u20 Z894 20)⟩,⟨Z1756,(R (R Z5232 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z5864,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,Z6681,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,Z6871,(R u65 Z128 65)⟩,⟨Z1170,(R (R Z4683 u60 60) u124 124),Z7702,Z1170⟩,⟨(R Z1976 u104 104),Z5505,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2750,Z6134,Z2750,Z2750⟩⟩,⟨⟨Z343,(R Z3991 u8 8),Z7140,Z343⟩,⟨Z1381,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1381,Z1381⟩,⟨Z2215,Z5638,Z2215,Z2215⟩,⟨(R Z2888 u88 88),Z6392,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4224 u103 103),Z7393,(R u76 Z595 76)⟩,⟨(R u93 Z1535 93),Z5120,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z5801,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,Z6542,Z3211,Z3211⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4502 u60 60) u124 124),(R Z7574 u88 88),(R Z985 u84 84)⟩,⟨(R Z1814 u103 103),(R (R Z5274 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2524 49),Z5976,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z6736 u88 88),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,Z6755,(R u1 Z6 1)⟩,⟨(R u20 Z992 20),Z4553,Z7579,(R u20 Z992 20)⟩,⟨Z1820,Z5283,Z1820,Z1820⟩,⟨(R u49 Z2529 49),Z5986,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3729,Z6876,(R (R Z163 u8 8) u12 12)⟩,⟨Z1186,(R (R Z4698 u60 60) u124 124),Z7734,Z1186⟩,⟨(R u40 Z1984 40),(R (R Z5518 u60 60) u124 124),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2773,Z6148,Z2773,Z2773⟩⟩,⟨⟨(R Z351 u103 103),(R Z4011 u8 8),Z7165,(R Z351 u103 103)⟩,⟨Z1388,(R Z4836 u8 8),Z1388,Z1388⟩,⟨Z2236,Z5646,Z2236,Z2236⟩,⟨Z2893,(R Z6402 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z606 76),Z4240,Z7494,(R u76 Z606 76)⟩,⟨(R u29 Z1566 29),Z5131,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z5807,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3235,Z6552,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R Z6806 u88 88),(R u65 Z30 65)⟩,⟨(R u20 Z1008 20),(R Z4591 u103 103),Z7629,(R u20 Z1008 20)⟩,⟨(R u40 Z1836 40),Z5425,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2577 49),Z6022,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3799,(R Z6976 u88 88),Z247⟩,⟨Z1254,(R (R Z4727 u60 60) u124 124),Z7761,Z1254⟩,⟨(R u40 (R Z2053 u8 8) 40),Z5554,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨Z2797,Z6200,Z2797,Z2797⟩⟩,⟨⟨Z455,(R Z4044 u8 8),(R Z7229 u88 88),Z455⟩,⟨Z1412,(R Z4872 u8 8),Z1412,Z1412⟩,⟨Z2269,Z5689,Z2269,Z2269⟩,⟨Z2982,Z6440,Z2982,Z2982⟩⟩,⟨⟨Z696,(R Z4339 u103 103),(R Z7511 u88 88),Z696⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R Z5166 u103 103),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u109 Z2411 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u96 Z3294 96),Z6588,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R Z6826 u88 88),(R u65 Z64 65)⟩,⟨Z1108,Z4619,(R Z7654 u88 88),Z1108⟩,⟨Z1868,Z5467,Z1868,Z1868⟩,⟨(R u113 Z2615 113),Z6064,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z288,Z3852,Z7054,Z288⟩,⟨Z1327,(R Z4771 u8 8),Z7821,Z1327⟩,⟨Z2156,Z5576,Z2156,Z2156⟩,⟨(R Z2838 u103 103),Z6260,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4158 u103 103),Z7309,(R u76 Z500 76)⟩,⟨(R u93 Z1487 93),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z5760,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,(R Z6477 u88 88),Z3043,Z3043⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R Z4390 u103 103),Z7534,(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨Z1730,(R (R Z5187 u60 60) u124 124),Z1730,Z1730⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5847 u60 60) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3326,Z6658,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,Z6850,(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),Z4652,(R Z7681 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,Z5490,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z6108,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,Z3882,Z7101,Z320⟩,⟨Z1356,(R Z4807 u8 8),Z1356,Z1356⟩,⟨Z2186,Z5620,Z2186,Z2186⟩,⟨Z2855,Z6364,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z545 76),Z4194,Z7353,(R u76 Z545 76)⟩,⟨(R u29 Z1507 29),Z5105,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z5788,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3179,Z6512,Z3179,Z3179⟩⟩,⟨⟨(R Z931 u84 84),Z4456,Z7559,(R Z931 u84 84)⟩,⟨Z1763,(R (R Z5244 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2512 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,Z6692,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,Z6774,(R u1 Z18 1)⟩,⟨(R u20 Z996 20),(R Z4559 u103 103),Z7594,(R u20 Z996 20)⟩,⟨(R u40 Z1824 40),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2549 113),Z5994,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3737,Z6887,(R u76 Z178 76)⟩,⟨Z1193,Z4707,Z7738,Z1193⟩,⟨(R u40 Z2031 40),Z5527,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2777,Z6156,Z2777,Z2777⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4016 u8 8),Z7185,(R (R Z401 u80 80) u104 104)⟩,⟨Z1393,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1393,Z1393⟩,⟨Z2240,(R (R Z5651 u60 60) u124 124),Z2240,Z2240⟩,⟨(R u113 Z2933 113),Z6410,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4246,Z7498,(R (R u76 Z613 76) u80 80)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5148,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2382,(R (R Z5811 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3246,Z6560,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z6811,Z35⟩,⟨(R u29 Z1057 29),Z4599,(R Z7636 u88 88),(R u29 Z1057 29)⟩,⟨Z1847,(R Z5435 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z6030,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3813,Z6987,(R Z269 u8 8)⟩,⟨(R u93 Z1281 93),(R Z4753 u8 8),Z7778,(R u93 Z1281 93)⟩,⟨Z2107,(R Z5559 u103 103),Z2107,Z2107⟩,⟨Z2810,Z6214,Z2810,Z2810⟩⟩,⟨⟨(R Z481 u12 12),Z4130,Z7239,(R Z481 u12 12)⟩,⟨(R u76 Z1442 76),(R (R Z4876 u8 8) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u76 Z2275 76),Z5694,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z2995 u124 124),(R Z6450 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4350,Z7516,(R Z720 u80 80)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R Z5171 u103 103),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u109 Z2424 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3304,Z6596,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,Z6830,(R u65 Z68 65)⟩,⟨Z1117,(R Z4633 u103 103),(R Z7667 u88 88),Z1117⟩,⟨(R u45 Z1873 45),Z5475,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u20 Z2647 20),Z6076,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z292,Z3861,(R Z7083 u88 88),Z292⟩,⟨Z1332,(R Z4777 u8 8),Z7834,Z1332⟩,⟨Z2164,Z5580,Z2164,Z2164⟩,⟨Z2842,Z6274,Z2842,Z2842⟩⟩,⟨⟨Z510,Z4164,Z7314,Z510⟩,⟨(R u93 Z1491 93),(R Z4899 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3048 u124 124),(R Z6484 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4411 u60 60) u124 124),Z7538,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,Z5213,Z1736,Z1736⟩,⟨(R u49 Z2491 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3337,Z6666,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,Z6854,(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),(R (R Z4662 u60 60) u124 124),(R Z7686 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,(R (R Z5496 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2731,(R Z6122 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z325 u8 8),Z3886,(R Z7114 u88 88),(R Z325 u8 8)⟩,⟨Z1360,(R Z4811 u8 8),Z1360,Z1360⟩,⟨Z2197,(R Z5626 u103 103),Z2197,Z2197⟩,⟨(R u40 Z2859 40),Z6376,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z550,Z4202,Z7365,Z550⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5110,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u45 Z2335 45),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3183,Z6520,Z3183,Z3183⟩⟩,⟨⟨Z936,Z4462,Z7565,Z936⟩,⟨Z1787,Z5253,Z1787,Z1787⟩,⟨(R u113 Z2516 113),Z5954,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,Z6708,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,Z6796,(R u65 Z22 65)⟩,⟨(R u20 Z1000 20),Z4568,Z7614,(R u20 Z1000 20)⟩,⟨Z1828,(R (R Z5300 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z6006,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3765,Z6949,(R Z190 u84 84)⟩,⟨(R Z1198 u88 88),Z4714,Z7749,(R Z1198 u88 88)⟩,⟨(R u40 Z2036 40),(R Z5543 u103 103),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2782,Z6178,Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4025 u8 8),Z7205,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1400,(R Z4862 u8 8),Z1400,Z1400⟩,⟨Z2244,Z5673,Z2244,Z2244⟩,⟨Z2946,Z6422,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4318,(R Z7502 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3261,Z6568,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z6817,(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z4608,(R Z7642 u88 88),(R u93 Z1082 93)⟩,⟨Z1854,(R (R Z5440 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z6048,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z277,Z3821,Z7007,Z277⟩,⟨(R u93 Z1299 93),(R Z4759 u8 8),Z7785,(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2818,Z6232,Z2818,Z2818⟩⟩,⟨⟨(R u76 Z489 76),Z4136,Z7259,(R u76 Z489 76)⟩,⟨(R u29 Z1473 29),(R (R Z4881 u8 8) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u76 Z2283 76),Z5701,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3012,(R Z6458 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4358 u60 60) u124 124),Z7520,(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5177,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨(R Z3311 u124 124),Z6632,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3645,Z6841,Z87⟩,⟨Z1121,(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z7672 u88 88),Z1121⟩,⟨(R Z1920 u103 103),Z5480,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2675 u124 124),Z6084,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z296,Z3874,Z7088,Z296⟩,⟨Z1343,(R (R (R Z4781 u8 8) u60 60) u124 124),Z7839,Z1343⟩,⟨Z2176,(R Z5590 u103 103),Z2176,Z2176⟩,⟨(R u40 Z2846 40),Z6292,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4178 u60 60) u124 124),Z7318,(R Z533 u12 12)⟩,⟨(R u93 Z1495 93),(R Z4903 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6492 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4432,Z7550,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1752,Z5221,Z1752,Z1752⟩,⟨(R u49 Z2499 49),(R (R Z5861 u60 60) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3355,Z6676,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,Z6868,(R u65 Z125 65)⟩,⟨Z1158,Z4668,Z7698,Z1158⟩,⟨(R Z1973 u104 104),Z5501,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2742,Z6130,Z2742,Z2742⟩⟩,⟨⟨Z332,(R Z3981 u8 8),Z7135,Z332⟩,⟨Z1370,(R Z4817 u8 8),Z1370,Z1370⟩,⟨Z2210,(R Z5630 u103 103),Z2210,Z2210⟩,⟨Z2868,Z6384,Z2868,Z2868⟩⟩,⟨⟨Z564,Z4219,Z7386,Z564⟩,⟨(R u93 Z1531 93),Z5117,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),Z5798,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3207,Z6534,Z3207,Z3207⟩⟩,⟨⟨Z980,Z4487,(R Z7571 u88 88),Z980⟩,⟨Z1800,Z5270,Z1800,Z1800⟩,⟨(R u113 Z2521 113),Z5962,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3427,Z6726,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,Z6801,(R u65 Z26 65)⟩,⟨(R u20 Z1004 20),(R (R Z4580 u60 60) u124 124),Z7620,(R u20 Z1004 20)⟩,⟨Z1832,(R (R Z5310 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2557 113),Z6014,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,Z6956,(R u65 Z226 65)⟩,⟨Z1205,(R (R Z4722 u60 60) u124 124),Z7756,Z1205⟩,⟨(R u40 Z2044 40),(R (R Z5548 u60 60) u124 124),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2786,(R Z6186 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4039 u8 8) u60 60) u124 124),Z7211,(R u65 Z440 65)⟩,⟨Z1408,(R (R Z4868 u8 8) u103 103),Z1408,Z1408⟩,⟨(R Z2264 u12 12),(R Z5681 u103 103),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2965,Z6430,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4333,(R Z7507 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z5160,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2396 45),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3267,Z6580,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R Z6822 u88 88),(R u1 Z44 1)⟩,⟨Z1098,Z4614,(R Z7647 u88 88),Z1098⟩,⟨Z1864,(R (R Z5451 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2605 113),(R Z6056 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z284,Z3830,Z7029,Z284⟩,⟨Z1316,(R Z4766 u8 8),Z7794,Z1316⟩,⟨Z2145,(R (R Z5569 u60 60) u124 124),Z2145,Z2145⟩,⟨(R Z2834 u103 103),(R Z6246 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u76 Z496 76),Z4151,Z7288,(R u76 Z496 76)⟩,⟨(R u29 Z1483 29),(R Z4889 u8 8),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),(R Z5753 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3020 u60 60),(R Z6470 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4382,Z7527,(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5181,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2473,(R (R Z5840 u60 60) u124 124),Z2473,Z2473⟩,⟨Z3320,Z6644,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,Z6845,(R u1 Z91 1)⟩,⟨Z1139,(R Z4644 u103 103),(R Z7677 u88 88),Z1139⟩,⟨(R u40 Z1937 40),(R Z5484 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6094,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z300,Z3878,Z7093,Z300⟩,⟨Z1349,(R Z4801 u8 8),Z7844,Z1349⟩,⟨Z2182,Z5608,Z2182,Z2182⟩,⟨(R u40 Z2850 40),(R Z6355 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u76 Z541 76),Z4183,(R Z7334 u88 88),(R u76 Z541 76)⟩,⟨(R u93 Z1499 93),Z5093,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6500,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z896 20),Z4444,Z7554,(R u20 Z896 20)⟩,⟨Z1759,Z5237,Z1759,Z1759⟩,⟨(R u113 Z2508 113),Z5865,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,Z6682,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z6872,(R u65 Z129 65)⟩,⟨Z1171,(R (R Z4684 u60 60) u124 124),Z7718,Z1171⟩,⟨(R u40 Z1978 40),(R (R Z5506 u60 60) u124 124),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2754,Z6136,Z2754,Z2754⟩⟩,⟨⟨Z347,(R Z3992 u8 8),Z7152,Z347⟩,⟨Z1382,(R Z4824 u8 8),Z1382,Z1382⟩,⟨Z2223,(R (R Z5640 u60 60) u124 124),Z2223,Z2223⟩,⟨(R (R Z2889 u88 88) u104 104),Z6394,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z599 76),Z4227,(R Z7489 u88 88),(R u76 Z599 76)⟩,⟨(R u93 Z1536 93),Z5121,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),Z5803,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3216,Z6544,Z3216,Z3216⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4503 u60 60) u124 124),(R Z7575 u88 88),(R Z986 u84 84)⟩,⟨Z1815,(R Z5277 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z5978,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3454,Z6742,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37360 ok37360)
