import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s39006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 963882476215304259) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 1144037459110920222) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161895) (lf 8560262102494514708488) (lf 7584161895) (lf 7584161895))) (node (node (lf 900803498022609030) (lf 3309929) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11216124835161333678124) (lf 7527055287578597376016) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750395921) (lf 900815588623450158) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 891795194960723990) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830433718291) (lf 1144003925214478352) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669491) (lf 6641602569237720039448) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332425) (lf 1008906378532257846) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323383) (lf 7969876242132420296752) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10625756967207314849808) (lf 94568939421740) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 8523341871) (lf 783720896249823262) (lf 8523341871) (lf 8523341871)) (node (lf 827459) (lf 90168208523300) (lf 827459) (lf 827459)) (node (lf 3547567) (lf 1071964470836330564) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 15906218155) (lf 1080987066810892384) (lf 15906218155) (lf 15906218155)) (node (lf 119310502125705) (lf 7084369473998944649260) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 792711605111881742) (lf 15906726091) (lf 15906726091))) (node (node (lf 25839664226315) (lf 3252619) (lf 25839664226315) (lf 25839664226315)) (node (lf 106114751766673) (lf 7379517363785671557136) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 7896026217641687826484) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 828752496758816804) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782161559) (lf 918817891968114712) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 7895990173451506008088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374549144) (lf 8265060184905422045248) (lf 119311374549144) (lf 119311374549144)) (node (lf 7047159865) (lf 8560262124484747264048) (lf 7047159865) (lf 7047159865))) (node (node (lf 15369347237) (lf 864790095440904244) (lf 15369347237) (lf 15369347237)) (node (lf 140750441922744) (lf 95663149137950) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 140751984877656) (lf 1925315) (lf 1925315)) (node (lf 3277079) (lf 1062958370958999622) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 684626313834856464) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 918828887621337132) (lf 1663115) (lf 1663115)) (node (lf 15906726093) (lf 8560181040999756775438) (lf 15906726093) (lf 15906726093))) (node (node (lf 783705509597364358) (lf 3539327) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308920467) (lf 7896107262643771342864) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 9371846808334429126708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153054011731804336) (lf 1107975676206120996) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 3825410057) (lf 98966985670686) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719513) (lf 7896026202248525037592) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 963880277192114248) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529086) (lf 882806687403638840) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486322024707295297670) (lf 1008913531129298998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 918834384642424862) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733)) (node (lf 3227943) (lf 1062977062656868432) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8781442908838841073806) (lf 1143993478645268496) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13624729743) (lf 7379508373079091216430) (lf 13624729743) (lf 13624729743)) (node (lf 69826438291503) (lf 792716003158392854) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456905) (lf 900809545336029200) (lf 11879456905) (lf 11879456905)) (node (lf 16443154611) (lf 8855446040869469945872) (lf 16443154611) (lf 16443154611)) (node (lf 135804116066455) (lf 7527136373262611120182) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 972868784883367974) (lf 7852564533) (lf 7852564533))) (node (node (lf 221203) (lf 117653516083230) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 9371846792941266337816) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 9372026965513663807564) (lf 1827031) (lf 1827031)) (node (lf 17249067201) (lf 9003056044246666379320) (lf 17249067201) (lf 17249067201))) (node (node (lf 15637717129) (lf 1008911876090257472) (lf 15637717129) (lf 15637717129)) (node (lf 15503909063) (lf 1008916274136809502) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 7969876220142187741192) (lf 7449927751) (lf 7449927751)) (node (lf 3309873) (lf 9076897092324469669996) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 8633859947400709554314) (lf 1080976068271767619) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 7527055302971760164908) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 1153049057083326472) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1663115) (lf 3162479) (lf 1663115) (lf 1663115)) (node (lf 106114751783085) (lf 8855220860888101011472) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843385361) (lf 918829987132964910) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372026984762366017710) (lf 9002983967960930648086) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830836371475) (lf 83567380250648) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669479) (lf 7527046284777389129752) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 8855401025763917086774) (lf 48933972287513) (lf 48933972287513)) (node (lf 1144050111280365750) (lf 1153029268558086192) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 352291) (lf 1080958476085649452) (lf 352291) (lf 352291)) (node (lf 17114341567) (lf 900814488306286622) (lf 17114341567) (lf 17114341567)) (node (lf 876579) (lf 96765278289968) (lf 876579) (lf 876579)) (node (lf 3260681) (lf 8560262135479863541828) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907620) (lf 1144037459110920259) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595131529) (lf 7379562415175108132908) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 8781442890692871716878) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603750407) (lf 3449251) (lf 25840603750407) (lf 25840603750407)) (node (lf 16174686353) (lf 8264961079325340647440) (lf 16174686353) (lf 16174686353)) (node (lf 64327403610181) (lf 7379562419573154644020) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312604388730732592) (lf 882795692287361060) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 963853893275631750) (lf 1008889885857701912) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655861) (lf 6715425574329711493144) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 1008911876090396736) (lf 761939) (lf 761939)) (node (lf 13872483031964266987576) (lf 8707908134668730171440) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 10846928735012479320070) (lf 918833285130903604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 581699) (lf 1144009971319816222) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 7969633025762309292040) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 140750776565830) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 97318524510375) (lf 9371630615761105649680) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162629) (lf 9371864818334892130348) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 1071934784022380558) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898505) (lf 89619861585936) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 918813494458548240) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 8855355988668131672116) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896947) (lf 6789194543922755797030) (lf 7986896947) (lf 7986896947))) (node (node (lf 10330573028832560988168) (lf 107214597963806) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416622745) (lf 7379562404179991855128) (lf 12416622745) (lf 12416622745)) (node (lf 6510321741) (lf 9371909869724328706120) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953199) (lf 9002893914660080746552) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15637733541) (lf 900825489529700416) (lf 15637733541) (lf 15637733541)) (node (lf 125357748953282) (lf 1080963973643681822) (lf 125357748953282) (lf 125357748953282)) (node (lf 16443613413) (lf 7969786148149640167432) (lf 16443613413) (lf 16443613413)) (node (lf 3375405) (lf 140753058463824) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205143287027277830) (lf 3473761) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450033) (lf 7084324422609508073488) (lf 1450033) (lf 1450033)) (node (lf 16040648847) (lf 8264952088618760306734) (lf 16040648847) (lf 16040648847)) (node (lf 13503584177088541573166) (lf 8781442895090918227990) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 5570224147) (lf 918841536031588368) (lf 5570224147) (lf 5570224147)) (node (lf 1098979476296319140) (lf 783709901133430808) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 8855301946572114755638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706416615604) (lf 9076861025044543668262) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 4362330137) (lf 123151745310750) (lf 4362330137) (lf 4362330137)) (node (lf 4362575925) (lf 8855355973274968883224) (lf 4362575925) (lf 4362575925)) (node (lf 6510338129) (lf 1144037459110920276) (lf 6510338129) (lf 6510338129)) (node (lf 17248952545) (lf 9076897063737167347768) (lf 17248952545) (lf 17248952545))) (node (node (lf 15637880969) (lf 1144019869408149568) (lf 15637880969) (lf 15637880969)) (node (lf 1646665) (lf 963882476215304222) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1153029265873731592) (lf 6912794663) (lf 6912794663)) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3506497) (lf 548883) (lf 548883)) (node (lf 59926403964965) (lf 117653516222531) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745161) (lf 7084360466799689891884) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388489) (lf 9076473702282449567758) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1417355) (lf 3342703) (lf 1417355) (lf 1417355)) (node (lf 11879702673) (lf 7379508356586416799760) (lf 11879702673) (lf 11879702673)) (node (lf 12396716473473078722576) (lf 1080959575597416494) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856946225) (lf 8781695096670051434518) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84023517438318590189256710) (lf 819744752580083736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 8855211858086892765208) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 7527172407557188288576) (lf 5973286937) (lf 5973286937)) (node (lf 7986913385) (lf 1153030368069730352) (lf 7986913385) (lf 7986913385))) (node (node (lf 1400995) (lf 864786796906020910) (lf 1400995) (lf 1400995)) (node (lf 1144019871287656622) (lf 1008900880973791262) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990885) (lf 1107986671322202139) (lf 1990885) (lf 1990885)) (node (lf 3211535) (lf 8707908145663846449220) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3539273) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 684626310210977808) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044945627757707400) (lf 8265006130714777223212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722712109) (lf 7231952417295469838350) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9961448981879765196806) (lf 3219847) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3691421747) (lf 7527136352371890192400) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623812) (lf 8265006135112823734324) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303419363561) (lf 891802891542118436) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870385950048390) (lf 1143997876692082712) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543157) (lf 7896017195049270280216) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 8855401031261475225664) (lf 778315) (lf 778315)) (node (lf 1007723) (lf 1153049059767681072) (lf 1007723) (lf 1007723))) (node (node (lf 11745419399) (lf 1080962877555081268) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 918833285130780702) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 6124994647185017716744) (lf 7047258181) (lf 7047258181)) (node (lf 3244321) (lf 1153040265150922822) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 819734300642754576) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285802504266) (lf 8265105209906579554348) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15906676909) (lf 1153040261392826382) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 783715955024183312) (lf 3288473609) (lf 3288473609)) (node (lf 11363464596172608782372) (lf 9371864802941729341456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122610110881943) (lf 1144013269855010868) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662515) (lf 7969822193439333613606) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280507017) (lf 109962102112286) (lf 119307280507017) (lf 119307280507017)) (node (lf 499763) (lf 8265006119719660945432) (lf 499763) (lf 499763)) (node (lf 8523620447) (lf 963882476215369804) (lf 8523620447) (lf 8523620447)) (node (lf 141304358887615) (lf 972878680488017976) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416508041) (lf 918841539252813888) (lf 12416508041) (lf 12416508041)) (node (lf 12027736542807803314182) (lf 105558753935390) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 9076590792574226530312) (lf 16443547813) (lf 16443547813)) (node (lf 3506477) (lf 9076861052532334362712) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110510650499207) (lf 3162467) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416622097) (lf 7895981161854204739600) (lf 35737416622097) (lf 35737416622097)) (node (lf 130855441318030) (lf 7379562416274619760686) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203907735783) (lf 828744800177422358) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1728659) (lf 963849490866397200) (lf 1728659) (lf 1728659)) (node (lf 65424767508503) (lf 900803493189894168) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 8265042165009354391606) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 8560118009296671146032) (lf 8523800663) (lf 8523800663))) (node (node (lf 6510092319) (lf 131954482479134) (lf 6510092319) (lf 6510092319)) (node (lf 4362592311) (lf 1080947480969510936) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490649) (lf 9372026971011221946454) (lf 141302345490649) (lf 141302345490649)) (node (lf 1157564758318907584) (lf 8560181070686570725444) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1044936279761125512) (lf 963880284506996808) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 40136939708425) (lf 117653516222494) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 9002902895471056437256) (lf 15638257831) (lf 15638257831)) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 11068532859376786292772) (lf 139646433132611) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119310502125765) (lf 7896017206044386557996) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 6494001589552452780046) (lf 1925227) (lf 1925227))) (node (node (lf 13758734481) (lf 3457393) (lf 13758734481) (lf 13758734481)) (node (lf 132503030849681) (lf 8264952072126085890064) (lf 132503030849681) (lf 132503030849681)) (node (lf 5704933395) (lf 9371954891426951331886) (lf 5704933395) (lf 5704933395)) (node (lf 62129722695761) (lf 7231871364596804927524) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615582834835) (lf 864774695835664408) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 7084333434206809341976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622395033) (lf 8855337980866691924032) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986683961) (lf 1071953475720052784) (lf 7986683961) (lf 7986683961))) (node (node (lf 55528894341157) (lf 1008913530592428078) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744825) (lf 819750793317302302) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 972885277557686299) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 8781713136357328388164) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810471) (lf 6715299469142098378768) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 900814489111822380) (lf 1663051) (lf 1663051)) (node (lf 59930162339885) (lf 882783597659455502) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9731956871) (lf 3408255) (lf 9731956871) (lf 9731956871)) (node (lf 12148170899) (lf 8855301925681393827856) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 900818887158333492) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057856689) (lf 1044925280483409956) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893719) (lf 107213926793246) (lf 5972893719) (lf 5972893719)) (node (lf 106115288719541) (lf 7084369463003828371480) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007699) (lf 9372026958916594040896) (lf 1007699) (lf 1007699)) (node (lf 2097388) (lf 9076870037741356564528) (lf 2097388) (lf 2097388))) (node (node (lf 15503515783) (lf 900819991971561526) (lf 15503515783) (lf 15503515783)) (node (lf 46734412161093) (lf 1080962874132037662) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 738665111048454152) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 1062968266563715152) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 79170474590224) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906480331) (lf 9371954890327439704108) (lf 15906480331) (lf 15906480331)) (node (lf 69826572574827) (lf 9003083042754686468110) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10035389090457605750792) (lf 819734301515366416) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11363716799950764785700) (lf 1143993478645710864) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116164807) (lf 8855446060660679245876) (lf 135804116164807) (lf 135804116164807)) (node (lf 1108019665060905138) (lf 8560172046994641551398) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 14564139161) (lf 112163272884254) (lf 14564139161) (lf 14564139161)) (node (lf 516123) (lf 900803493995544600) (lf 516123) (lf 516123)) (node (lf 8523603999) (lf 8855401037858544992332) (lf 8523603999) (lf 8523603999)) (node (lf 1153061708313116862) (lf 8560262128882793775160) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 11879620745) (lf 963875884313002048) (lf 11879620745) (lf 11879620745)) (node (lf 15503794375) (lf 1144019866924613662) (lf 15503794375) (lf 15503794375)) (node (lf 7986815079) (lf 828737103596027912) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 1153056759033544792) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10268844169) (lf 3342691) (lf 10268844169) (lf 10268844169)) (node (lf 62126769446957) (lf 6641611572038928285712) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 8265006131814288850990) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735727) (lf 882787995705966614) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1482899) (lf 1008913528579162128) (lf 1482899) (lf 1482899)) (node (lf 93696104730989123407855638) (lf 1008889885857398808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 7896125297933001785398) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421719) (lf 9076626843361478115376) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6510092305) (lf 783720904101576748) (lf 6510092305) (lf 6510092305)) (node (lf 4228309039) (lf 9371909843336049639448) (lf 4228309039) (lf 4228309039)) (node (lf 17181712606) (lf 972852292208517128) (lf 17181712606) (lf 17181712606)) (node (lf 3293443) (lf 1153030369411907652) (lf 3293443) (lf 3293443))) (node (node (lf 3154485291) (lf 1144024267454660680) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 1008923970718318622) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1071931485487497224) (lf 16577781959) (lf 16577781959)) (lf 3522871))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 90117) (lf 90117)) (node (lf 15772000427) (lf 1008918477656555596) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 1144046255204073502) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274569) (lf 1153040260990173192) (lf 7047274569) (lf 7047274569))) (node (node (lf 2885804043) (lf 3342697) (lf 2885804043) (lf 2885804043)) (node (lf 11216124826914795126800) (lf 783705505637187600) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418129) (lf 8265042160611307880494) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 8560181045397803286550) (lf 17114718439) (lf 17114718439))) (node (node (lf 30238650343447) (lf 1143993478645571600) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 6715389545532692463640) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1080963973643927606) (lf 6510288981) (lf 6510288981)) (node (lf 140204310192311) (lf 8560172052492199690288) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1297089473536000016) (lf 1008900885470511148) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 8523341855) (lf 810742494416699422) (lf 8523341855) (lf 8523341855)) (node (lf 827427) (lf 828759092217905179) (lf 827427) (lf 827427)) (node (lf 3178761) (lf 1098986069003206724) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 11879686309) (lf 1080987063388209219) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147913) (lf 7379517379178834346028) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 7969786151448175050766) (lf 15906726059) (lf 15906726059))) (node (node (lf 25839664226311) (lf 3375481) (lf 25839664226311) (lf 25839664226311)) (node (lf 132504104607917) (lf 7527091316375616405520) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309182611) (lf 8264961099116549947444) (lf 16309182611) (lf 16309182611)) (node (lf 13577312605488510992432) (lf 9076626836764408348708) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118209782145171) (lf 83568521404440) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 8264925054926368129048) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 8855355995265201438784) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1693418338862825560) (lf 9002983982254581809200) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 125906229502117) (lf 878307492533633076) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922736) (lf 963865983540641822) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925283) (lf 1108015258624950299) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 1071965570347958342) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3342673) (lf 4765048839) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 7895891089861657165840) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679437) (lf 7896125292435443646508) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 972855590743834638) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 734170311808974864) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 8265042144118633463824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 918833285667848244) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153054011597586608) (lf 140748494864420) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5972893705) (lf 98960543219742) (lf 5972893705) (lf 5972893705)) (node (lf 12416639129) (lf 8264961083723387158552) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 1008916274136907848) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 7969876246530466807864) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879637157) (lf 1080963977066709046) (lf 11879637157) (lf 11879637157)) (node (lf 1026932878649893058) (lf 100061195714590) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443580645) (lf 7231916385199915925512) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 1071984262045827152) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8781505959783715651726) (lf 6420241635954756255760) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040681615) (lf 7527082325669036064814) (lf 16040681615) (lf 16040681615)) (node (lf 13503584177088541573222) (lf 7969786155846221561878) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 96766755192968) (lf 900827137522073616) (lf 96766755192968) (lf 96766755192968)) (node (lf 12416622757) (lf 9371954874934276915216) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002144061571270) (lf 864791189650931766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 1044926379995037734) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080563215) (lf 117660831105054) (lf 2080563215) (lf 2080563215)) (node (lf 1564843) (lf 918817892505059352) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 1080981565829988436) (lf 17114587351) (lf 17114587351)) (node (lf 141304358904033) (lf 9076843020541638803512) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12416589961) (lf 1008913531800387648) (lf 12416589961) (lf 12416589961)) (node (lf 14430036103) (lf 1080973869248479262) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 8560172030501967134728) (lf 7449927719) (lf 7449927719)) (node (lf 3195187) (lf 1153056760375722092) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 1080976073842098252) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 783720898799976492) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404873) (lf 9076861008551869251592) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187979) (lf 3244399) (lf 1187979) (lf 1187979)) (node (lf 97318524526737) (lf 9371729694952907980816) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192721) (lf 8265060175009817395246) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 9076770944255903072278) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371463) (lf 107212584501272) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669463) (lf 774702704428941336) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385241) (lf 8855446061760190873654) (lf 5973385241) (lf 5973385241)) (node (lf 1144050111280234678) (lf 891809488611885104) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 417827) (lf 1144008874291871788) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 918828887084204062) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 1062946277337956400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 8707836088069808390212) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1144037463741677664) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 7527136367765052981292) (lf 128107668906121) (lf 128107668906121)) (node (lf 1071986469458493610) (lf 9002803819577788989454) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9961376916589078724614) (lf 3506553) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 132504104607889) (lf 8855256889685120040976) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974726248130400632900) (lf 7527136372163099492404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 7969876235535350530084) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386017198226) (lf 1008913529116033048) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 35737953558553) (lf 7084360455804573614104) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 1080969471202066496) (lf 761931) (lf 761931)) (node (lf 1693418338057388088) (lf 8781695110963702595632) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10847144907794593103878) (lf 1008905283517022260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614467) (lf 819754091852234782) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 8559928836122088685576) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 8560262136579375169606) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221931) (lf 774698303697960976) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947140) (lf 1008900880974118956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177933) (lf 1098956382189256718) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473615) (lf 79169333739536) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 7896125277042280857616) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415315) (lf 9371864822732938641460) (lf 135804250415315) (lf 135804250415315)) (node (lf 111830139851395719213236274) (lf 7231916401692590342182) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10268893321) (lf 105564055535646) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 7527136356769936703512) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 8855446071655795523656) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953183) (lf 891813886658396216) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12416589991) (lf 900825483422752832) (lf 12416589991) (lf 12416589991)) (node (lf 125358017388738) (lf 1144014369366392862) (lf 125358017388738) (lf 125358017388738)) (node (lf 15906676933) (lf 8560081958509419560968) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 1071986461069115472) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205143287027277828) (lf 3490145) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 35737416622125) (lf 7379472327789397770256) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845455) (lf 8855247898978539700270) (lf 16040845455) (lf 16040845455)) (node (lf 13503584177088541540398) (lf 9076590800270807924758) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10109185075051814371347) (lf 89619862028304) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1499191) (lf 810731499300306968) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 9371810780636921724982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 7231952435987167510576) (lf 2023543) (lf 2023543))) (node (node (lf 6509813785) (lf 123158389325854) (lf 6509813785) (lf 6509813785)) (node (lf 4362575917) (lf 9371864807339775852568) (lf 4362575917) (lf 4362575917)) (node (lf 6510321745) (lf 1144046255204073556) (lf 6510321745) (lf 6510321745)) (node (lf 17248952513) (lf 1153056756886061112) (lf 17248952513) (lf 17248952513))) (node (node (lf 828759099600830600) (lf 1144019866924638272) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453701) (lf 1008918473160097822) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 891787498379329544) (lf 16040927463) (lf 16040927463)) (lf 3473717)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 123151745450051) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877828) (lf 7379508371979579588652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241481) (lf 6789140487533087719438) (lf 15638241481) (lf 15638241481))) (node (node (lf 1679499) (lf 3375473) (lf 1679499) (lf 1679499)) (node (lf 16174686383) (lf 7527082309176361648144) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 8265105211006091182126) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 8781713111068560949270) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546404981246148614) (lf 819738699561877528) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 9371720692151699734552) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 900825484228100160) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913337) (lf 972874282441506864) (lf 7986913337) (lf 7986913337))) (node (node (lf 1466531) (lf 918829986596020270) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 1080958476085461022) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 140749837393976) (lf 1876163) (lf 1876163)) (node (lf 3244303) (lf 9003056050843736145988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 1543577607) (lf 1543577607)) (node (lf 61027123601455) (lf 6346364587667236257808) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262138234951729288) (lf 8855301941074556616748) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 59930564993069) (lf 828740402130911246) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 96216999387275) (lf 3416479) (lf 96216999387275) (lf 96216999387275)) (node (lf 3557187603) (lf 864770298930003984) (lf 3557187603) (lf 3557187603)) (node (lf 12544308438262509879364) (lf 8855301945472603127860) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192074417) (lf 7969885242734605287460) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 1144021517937393688) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 8264952076524132401176) (lf 3825639449) (lf 3825639449)) (node (lf 1007711) (lf 9371909865326282195008) (lf 1007711) (lf 1007711)) (node (lf 17248985325) (lf 8781713125362212110384) (lf 17248985325) (lf 17248985325))) (node (node (lf 15503581351) (lf 1080962874132160564) (lf 15503581351) (lf 15503581351)) (node (lf 1663171) (lf 98961684070430) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 7305586267904576503816) (lf 7047258149) (lf 7047258149)) (node (lf 3326241) (lf 8707908146763358076998) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11208417415) (lf 11208417415)) (node (lf 105015240155279) (lf 864770297587548176) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124504285601153092) (lf 8855401020266358947884) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906480301) (lf 8707908115977032499214) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 878297594512916496) (lf 5435957257) (lf 5435957257)) (node (lf 93091568025198314593337380) (lf 963849490866536464) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 8265105214304626065460) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 7305793449980110340134) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007063) (lf 109955995164702) (lf 119309428007063) (lf 119309428007063)) (node (lf 499755) (lf 8855301930079440338968) (lf 499755) (lf 499755)) (node (lf 6510338079) (lf 1008918473160163404) (lf 6510338079) (lf 6510338079)) (node (lf 1153061708850118878) (lf 1044936275599687736) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 15637880999) (lf 105564055699520) (lf 15637880999) (lf 15637880999)) (node (lf 98531217821732469624815622) (lf 963875879145439262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 1153018270757289992) (lf 15369543845) (lf 15369543845)) (node (lf 3522861) (lf 9076870059731589120088) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10268778631) (lf 3195235) (lf 10268778631) (lf 10268778631)) (node (lf 62126769446959) (lf 8264916043329066860560) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783528078) (lf 7527136368864564609070) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194343) (lf 7969822184643240591382) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 918817891967811608) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 8855337975369133785142) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800631) (lf 8707691961886615994416) (lf 8523800631) (lf 8523800631))) (node (node (lf 4362280977) (lf 139648916504606) (lf 4362280977) (lf 4362280977)) (node (lf 4362592303) (lf 1143997876692221976) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 9372026976508780085344) (lf 140752589668568) (lf 140752589668568)) (node (lf 3187075) (lf 8707755023276515573828) (lf 3187075) (lf 3187075))) (node (node (lf 1044936280432230536) (lf 1008916278633300040) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 48933703852103) (lf 123151745450014) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 972852292208951304) (lf 16577847527) (lf 16577847527)) (lf 3408183)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 11068532865974057410602) (lf 1008923970718318659) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 128106595147973) (lf 8264952087519248678956) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 747675608838094862) (lf 7449976939) (lf 7449976939))) (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (node (lf 12953460909) (lf 8855247882485865283600) (lf 12953460909) (lf 12953460909)) (node (lf 7718232147) (lf 7084369478396991160372) (lf 7718232147) (lf 7718232147)) (node (lf 62129722695729) (lf 747687703466000420) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118207768879251) (lf 878307490654584856) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 7379481339386699038744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687688) (lf 9371846814931498893376) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852597337) (lf 1098975073886928944) (lf 7852597337) (lf 7852597337))) (node (node (lf 10773348923200854310916) (lf 1144009973803499566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744817) (lf 864786790262095902) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892547) (lf 140750642249755) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 9076861041537218084932) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 2617368583) (lf 2617368583)) (node (lf 34637770711055) (lf 7084234350616960499728) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679563) (lf 8265042159511796252716) (lf 1679563) (lf 1679563)) (node (lf 16175177963) (lf 8560172033800502018062) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745239183) (lf 3441023) (lf 11745239183) (lf 11745239183)) (node (lf 16308936883) (lf 9371810759746200797200) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 7896107282434980642868) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347121) (lf 1062939679261327396) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 31337759301641) (lf 95668450738206) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639157) (lf 7379517368183718068248) (lf 12416639157) (lf 12416639157)) (node (lf 679963) (lf 8265060189303468556360) (lf 679963) (lf 679963)) (node (lf 1999084) (lf 9076897059339120836656) (lf 1999084) (lf 1999084))) (node (node (lf 100617059360903) (lf 918834384642531382) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 1144013269854748702) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 7231871349203642138632) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 1071975465952673872) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 963849490866094096) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480325) (lf 9372026947921477763116) (lf 15906480325) (lf 15906480325)) (node (lf 62129856929839) (lf 7231862349700968775702) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731956873) (lf 864780748316999696) (lf 9731956873) (lf 9731956873)) (node (lf 11363716799950966136868) (lf 8265105194513416765456) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 118211661586583) (lf 9371954894725486215220) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 891803991053746214) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007049) (lf 10939432990) (lf 119309428007049) (lf 119309428007049)) (node (lf 417835) (lf 7896107267041817853976) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 9371909871923351961676) (lf 15101321431) (lf 15101321431)) (node (lf 1148553160883421374) (lf 9076770962947600744504) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15637815461) (lf 963875879145463872) (lf 15637815461) (lf 15637815461)) (node (lf 13490512007) (lf 918844280247222302) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 8560117987306438590472) (lf 7047274567) (lf 7047274567)) (node (lf 3178801) (lf 8781713156148537688168) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 110511187435657) (lf 110511187435657)) (node (lf 62125695672337) (lf 6715398548333900709904) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 8855301942174068244526) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 7969876227838769135638) (lf 16175194287) (lf 16175194287))) (node (node (lf 1482905) (lf 1080953530431176720) (lf 1482905) (lf 1482905)) (node (lf 93696104703966975552176150) (lf 1080947480969068568) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 8265060179407863906358) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310421687) (lf 1153022671488221232) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1297071879068254224) (lf 810742501865848876) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 4228309023) (lf 8855446045267516456984) (lf 4228309023) (lf 4228309023)) (node (lf 17181712600) (lf 882783600545136654) (lf 17181712600) (lf 17181712600)) (node (lf 3326211) (lf 972885277557784644) (lf 3326211) (lf 3326211))) (node (node (lf 3020251147) (lf 1144024269602144328) (lf 3020251147) (lf 3020251147)) (node (lf 48933166964745) (lf 1080981565829988382) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1098953083654373384) (lf 16577781927) (lf 16577781927)) (lf 3309881))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 1008918473160097859) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 7084333445201925619756) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161893) (lf 8707908112678497615880) (lf 7584161893) (lf 7584161893))) (node (node (lf 1171595) (lf 3391851) (lf 1171595) (lf 1171595)) (node (lf 11216124835161333678096) (lf 7895990169053459496976) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192777) (lf 8855337970971087274030) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 1044917583902015510) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836387863) (lf 1144021517400522768) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505339063) (lf 7084324427007554584600) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332377) (lf 1144014369366638646) (lf 53332287332377) (lf 53332287332377)) (node (lf 135805189939383) (lf 8707746005082144538672) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 303139) (lf 1008900880973979692) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 819749693805658142) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 828759096714264624) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 1107993268392165444) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 15906250925) (lf 1080987068958376032) (lf 15906250925) (lf 15906250925)) (node (lf 128107668906181) (lf 7896026213243641315372) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 8560081961807954444302) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603766799) (lf 3408249) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953460881) (lf 819734302656217104) (lf 12953460881) (lf 12953460881)) (node (lf 1089988771729391762) (lf 8855256909476329340980) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577312605488510795824) (lf 1153022670682914852) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782145159) (lf 963853888912908312) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 8855220865286147522584) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866572952) (lf 9371864829330008408128) (lf 123159866572952) (lf 123159866572952)) (node (lf 1693418338862825528) (lf 9076770958549554233392) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1026919682631049378) (lf 900818892459933748) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140750441873584) (lf 1008901980485435422) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990851) (lf 1108015258960576620) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1098987168514834502) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 8264825971336519286800) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388921925) (lf 8265060173910305767468) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177957) (lf 1044913185855504398) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973577) (lf 684626312694005776) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 8855337954478412857360) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 7896125296833490157620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 1153040262869221412) (lf 1990771) (lf 1990771))) (node (node (lf 5973155865) (lf 100066497314846) (lf 5973155865) (lf 5973155865)) (node (lf 12953526453) (lf 8855256894083166552088) (lf 12953526453) (lf 12953526453)) (node (lf 14899888330) (lf 1080973869248577608) (lf 14899888330) (lf 14899888330)) (node (lf 14093884496544365527102) (lf 8560172056890246201400) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416508069) (lf 1144014371850010678) (lf 12416508069) (lf 12416508069)) (node (lf 112163609419970) (lf 963870381587218462) (lf 112163609419970) (lf 112163609419970)) (node (lf 15638241477) (lf 7305703361494888349704) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 1099005860212703312) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205138888510980100) (lf 3408225) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715618958) (lf 6641602564839673528336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845511) (lf 810743596075876398) (lf 16040845511) (lf 16040845511)) (node (lf 110621361578709332567834670) (lf 8560081966206000955414) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1204243) (lf 918823943845543952) (lf 1204243) (lf 1204243)) (node (lf 16443187381) (lf 9372026932528314974224) (lf 16443187381) (lf 16443187381)) (node (lf 8191327264458147414166) (lf 7896071254737473241142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662517) (lf 1071947978161913894) (lf 16443662517) (lf 16443662517))) (node (node (lf 86441664369572064459407374) (lf 123151745048606) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 7896125281440327368728) (lf 1466539) (lf 1466539)) (node (lf 2089183) (lf 1144031961552699476) (lf 2089183) (lf 2089183)) (node (lf 141304358904001) (lf 9076861034940148318264) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15637881009) (lf 1080969474624847936) (lf 15637881009) (lf 15637881009)) (node (lf 15503777927) (lf 1144024264971190302) (lf 15503777927) (lf 15503777927)) (node (lf 7986798663) (lf 8707745983091911983112) (lf 7986798663) (lf 7986798663)) (node (lf 3375413) (lf 1153056760509939822) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 26941055131685) (lf 1144026463994478659) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 8264925065921484406828) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145191) (lf 1153056753664835592) (lf 16175145191) (lf 16175145191))) (node (node (lf 11611021451) (lf 3285391) (lf 11611021451) (lf 11611021451)) (node (lf 132503030849709) (lf 6715425569931664982032) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396644407632368042000) (lf 963865983540953134) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856946281) (lf 1153040261929697302) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 774708756306296856) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 7895981166252251250712) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 9371954895824997842998) (lf 6510288969) (lf 6510288969)) (node (lf 1112522164304265398) (lf 7969885249331675054128) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351843) (lf 810743601377476654) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 94563637493790) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 1107982273275625499) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 8781623064364780814404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349415) (lf 1144046257687216240) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044953874296258756) (lf 864785692092792876) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 9076590795872761413646) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 3539321) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8855301943827497320592) (lf 9371765723749927010320) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544200349672429731908) (lf 864790090139303988) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 141303419363565) (lf 8560172045895129923620) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026202252887867526) (lf 1080947480969109528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 7379508360984463310872) (lf 4362543159) (lf 4362543159)) (node (lf 761883) (lf 1144019866924777536) (lf 761883) (lf 761883)) (node (lf 1693417238545760312) (lf 9003056039848619868208) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10847144912192639614982) (lf 1008905279020490804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 680003) (lf 864790088797028382) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 9076437670186895654920) (lf 7315726437) (lf 7315726437)) (node (lf 3178785) (lf 8707836089169320017990) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155303) (lf 783705503086919696) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249052440094493458500) (lf 1080958476085788716) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175177901) (lf 1107963581578215438) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957263) (lf 107212047630352) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864357) (lf 8265060158517142978576) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 1008905279020630068) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896691) (lf 792724799251415078) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393367) (lf 105557613084702) (lf 12416393367) (lf 12416393367)) (node (lf 864792845495992472) (lf 864774696976515096) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826911) (lf 9371954905720602493000) (lf 1826911) (lf 1826911)) (node (lf 141304358953151) (lf 7969885253729721565240) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11879637129) (lf 900827140743299136) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 900825483422728222) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 8707655911099364409352) (lf 15906676901) (lf 15906676901)) (node (lf 3440941) (lf 1108015258624950352) (lf 3440941) (lf 3440941)))) (node (node (node (lf 84122371432583) (lf 3514795) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189365777) (lf 7527046280379342618640) (lf 26941189365777) (lf 26941189365777)) (node (lf 130856783528134) (lf 9371756733043346669614) (lf 130856783528134) (lf 130856783528134)) (node (lf 13503584176538450182190) (lf 1153018271696814102) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1237139) (lf 79170474893328) (lf 1237139) (lf 1237139)) (node (lf 31339772698647) (lf 819738698689265688) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 7527172402059630149686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800691) (lf 828759093828583472) (lf 8523800691) (lf 8523800691))) (node (node (lf 4362330129) (lf 131952334995486) (lf 4362330129) (lf 4362330129)) (node (lf 4094074925) (lf 963853888913047576) (lf 4094074925) (lf 4094074925)) (node (lf 6510288977) (lf 8855446079352376918102) (lf 6510288977) (lf 6510288977)) (node (lf 17248821441) (lf 891820483728162884) (lf 17248821441) (lf 17248821441))) (node (node (lf 1044936280432230564) (lf 1144021520621748288) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 48933166964805) (lf 1080976068271767582) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 7969885227341442498568) (lf 16577798375) (lf 16577798375)) (lf 3506485)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 11068316686594672508964) (lf 123158389325908) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 99135754527523827993837576) (lf 7527082324569524437036) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175145161) (lf 7231862345302922264590) (lf 16175145161) (lf 16175145161))) (node (node (lf 1417361) (lf 3408241) (lf 1417361) (lf 1417361)) (node (lf 106114751783057) (lf 810727103401459728) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 8855401021365870575662) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 9076861016248450646038) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546408279848181766) (lf 864774695634100248) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 6641611576436974796824) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 7896107289032050409536) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986815065) (lf 1044931877553176624) (lf 7986815065) (lf 7986815065))) (node (node (lf 1351717) (lf 1008901984982138926) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 1144008871808172062) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 891820483057057819) (lf 1876131) (lf 1876131)) (node (lf 3293455) (lf 9076843027138708570180) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060943) (lf 6420151563962208682000) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874296258696) (lf 9371810775139363586092) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722662957) (lf 8707691943194918322190) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731956875) (lf 3359103) (lf 9731956875) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 7896071233846752313360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262711230532) (lf 9371810779537410097204) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 141303419363505) (lf 8560181053094384680996) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677910025) (lf 94568939094046) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 8855247886883911794712) (lf 4362543129) (lf 4362543129)) (node (lf 778267) (lf 8855446067257749012544) (lf 778267) (lf 778267)) (node (lf 17181868268) (lf 9076861030542101807152) (lf 17181868268) (lf 17181868268))) (node (node (lf 12282290311) (lf 1144013272338382900) (lf 12282290311) (lf 12282290311)) (node (lf 1728707) (lf 963869282075574302) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 675614716265152520) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 9076861042636729712710) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 131404458762415) (lf 900799095143383056) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124504285802504260) (lf 9371909854331165917228) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8855504637150434525356) (lf 8781695092272004923406) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44533509398537) (lf 810737552788455440) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716799950966136882) (lf 1008885487811330064) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311441649815) (lf 8855401024664405458996) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 882796791798988838) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393353) (lf 109964249595934) (lf 12416393353) (lf 12416393353)) (node (lf 516147) (lf 9371810764144247308312) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 1080976068271833164) (lf 8523604055) (lf 8523604055)) (node (lf 1153061708850118846) (lf 1098979471933440056) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 15637733513) (lf 105558753960000) (lf 15637733513) (lf 15637733513)) (node (lf 12027736550504384708614) (lf 1008911876090232862) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 7231952413996934955016) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 1153052360986968152) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110511187370119) (lf 3228003) (lf 110511187370119) (lf 110511187370119)) (node (lf 62125695688721) (lf 8855211853688846254096) (lf 62125695688721) (lf 62125695688721)) (node (lf 130856783495310) (lf 864786791604420654) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192058031) (lf 8707691947592964833302) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 83568521101336) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 9371846809433940754486) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 8781478938181588418608) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509764625) (lf 139646432993310) (lf 6509764625) (lf 6509764625)) (node (lf 4362592287) (lf 8265105198911463276568) (lf 4362592287) (lf 4362592287)) (node (lf 15101313240) (lf 882780298318929928) (lf 15101313240) (lf 15101313240)) (node (lf 3195139) (lf 8781541999571487998020) (lf 3195139) (lf 3195139))) (node (node (lf 1044936280432214152) (lf 1008916274136809539) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874311) (lf 131948912214046) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 1044909887320621064) (lf 16040911047) (lf 16040911047)) (lf 3424567)))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 11068532865974057410596) (lf 1080981565829988419) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 110514274869385) (lf 8855247897879028072492) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261412394) (lf 6789194530728616263694) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112161729937546) (lf 3506545) (lf 112161729937546) (lf 112161729937546)) (node (lf 11879686289) (lf 9371756716550672252944) (lf 11879686289) (lf 11879686289)) (node (lf 5839151123) (lf 7379517383576880857140) (lf 5839151123) (lf 5839151123)) (node (lf 62129722499121) (lf 792723699739787300) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 100615582834823) (lf 900809545872900120) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 7527055291976643887128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905540248) (lf 918839882737614912) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852597305) (lf 1107982273275887664) (lf 7852597305) (lf 7852597305))) (node (node (lf 10773348927598900822020) (lf 819754099167117364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197695665) (lf 900815587817930782) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892515) (lf 972886377069330459) (lf 1892515) (lf 1892515)) (node (lf 3391763) (lf 972886377069412422) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4764852231) (lf 3539277) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 7379382255796850196496) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 8855337969871575646252) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 8707745986390446866446) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745222795) (lf 3473791) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 7527172381168909221904) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 8265042163909842763828) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419314353) (lf 1071946878650286116) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 48929945346057) (lf 95662008287262) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 7527091320773662916632) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825608356753915930) (lf 8855355999663247949896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 1153056756349190192) (lf 2089087) (lf 2089087))) (node (node (lf 127005875364007) (lf 1008906383028650038) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 864791188308672542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 7305658325498614562824) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 1108004263508508752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133315338245) (lf 3440987) (lf 40133315338245) (lf 40133315338245)) (node (lf 7010555477762724118670) (lf 1008885487810887696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 129756131049668) (lf 6715425586424339398702) (lf 129756131049668) (lf 129756131049668)) (node (lf 69826572574823) (lf 738672807629848598) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456911) (lf 864770297789153296) (lf 11879456911) (lf 11879456911)) (node (lf 12416622771) (lf 8855401004873196158992) (lf 12416622771) (lf 12416622771)) (node (lf 135804653068487) (lf 9372026952319524274228) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852679221) (lf 7969885243834116915238) (lf 7852679221) (lf 7852679221))) (node (node (lf 972878684850667656) (lf 5637693470) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417819) (lf 8265042148516679974936) (lf 417819) (lf 417819)) (node (lf 1843423) (lf 8855446073854818779212) (lf 1843423) (lf 1843423)) (node (lf 17249067249) (lf 1153040264211398712) (lf 17249067249) (lf 17249067249))) (node (node (lf 12416491657) (lf 963877535526600768) (lf 12416491657) (lf 12416491657)) (node (lf 127008023060679) (lf 109956800512030) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 9076861061328427384936) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13490069641) (lf 3211625) (lf 13490069641) (lf 13490069641)) (node (lf 62126769446929) (lf 7084333429808762830864) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388905489) (lf 9371810776238875213870) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718443) (lf 8560172038198548529174) (lf 17114718443) (lf 17114718443))) (node (node (lf 12080840850) (lf 1080943082922860560) (lf 12080840850) (lf 12080840850)) (node (lf 93696104730989123407757334) (lf 1143997876691779608) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401673) (lf 8855355989767643299894) (lf 5973401673) (lf 5973401673)) (node (lf 135805995245751) (lf 7305793455477668479024) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1297089471254298640) (lf 864785690951942188) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 8523341879) (lf 9371954879332323426328) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 828744803063103510) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 1044942872669454404) (lf 3449251) (lf 3449251))) (node (node (lf 7181017131) (lf 112155823800387) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 1144031961552699422) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1107960283043332104) (lf 15503777959) (lf 15503777959)) (lf 3359035))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 15772016811) (lf 1008918479804039244) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 7379481350381815316524) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161865) (lf 8781695088973470040072) (lf 7584161865) (lf 7584161865))) (node (node (lf 1400971) (lf 3457387) (lf 1400971) (lf 1400971)) (node (lf 11879702701) (lf 8264925050528321617936) (lf 11879702701) (lf 11879702701)) (node (lf 53331750363153) (lf 9371846805035894243374) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718383) (lf 1062931982679932950) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447000599) (lf 89620398456856) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 7379472332187444281368) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 8265105215404137693238) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280365782) (lf 8781532981377116962864) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 319523) (lf 1008913530458210348) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 864785690750451742) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 96762392346651) (lf 843843) (lf 843843)) (node (lf 3227913) (lf 140750642348100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 873787397950750854) (lf 3342663) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15906218149) (lf 1144037461594194016) (lf 15906218149) (lf 15906218149)) (node (lf 119310502109321) (lf 8264961094718503436332) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 8707655914397899292686) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750411) (lf 3424633) (lf 25840603750411) (lf 25840603750411)) (node (lf 16174817457) (lf 7896026197850478526480) (lf 16174817457) (lf 16174817457)) (node (lf 64327135158341) (lf 9371765743541136310324) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577312605488242360368) (lf 7305793448880598712356) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 819738705199775878) (lf 1008895936929988632) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772813337) (lf 9371729699350954491928) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 963875879145603136) (lf 778333) (lf 778333)) (node (lf 1693418338862694456) (lf 1153040263674527792) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1368103) (lf 900827139937992756) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1080959575597105182) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 7231763262812585050120) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 1107994367903793222) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 8855121781696298680336) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710789) (lf 8855355984270085161004) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 1062927584633421838) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175854089) (lf 878285499884830736) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638579237) (lf 9371846788543219826704) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215052822) (lf 8265060178308352278580) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913395) (lf 9076861023945032040484) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846089) (lf 100060054863902) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703129) (lf 9371765728147973521432) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 1144024264971288648) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 8707746009480191049784) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11208532105) (lf 900825483422728227) (lf 11208532105) (lf 11208532105)) (node (lf 1026932878649893058) (lf 1008906378532012062) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241445) (lf 792708306576998408) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 1108013059601662032) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205143286557491204) (lf 3440993) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959233624260750) (lf 6715389541134645952528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966907023) (lf 7896017207143898185774) (lf 14966907023) (lf 14966907023)) (node (lf 13503521126143666995246) (lf 8707655918795945803798) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3422740499) (lf 918813493921603600) (lf 3422740499) (lf 3422740499)) (node (lf 16443154597) (lf 774702701744472088) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002144061571222) (lf 8265006136212335362102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 1153040263003439142) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080579601) (lf 123156241842206) (lf 2080579601) (lf 2080579601)) (node (lf 12752142506) (lf 8265060162915189489688) (lf 12752142506) (lf 12752142506)) (node (lf 1843297) (lf 1080987063388209236) (lf 1843297) (lf 1843297)) (node (lf 141304358772929) (lf 9003083065844430651448) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15637815433) (lf 1080969471201927232) (lf 15637815433) (lf 15637815433)) (node (lf 8486466154191170060422) (lf 112155823800350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 9002893888271801679880) (lf 7986798631) (lf 7986798631)) (node (lf 3391797) (lf 1153056760912593012) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 286739) (lf 286739)) (node (lf 59926672416811) (lf 1144026468625399884) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874249) (lf 8855220876281263800364) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 6493929531958414721038) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758505099) (lf 3309935) (lf 13758505099) (lf 13758505099)) (node (lf 12953460911) (lf 7084360451406527102992) (lf 12953460911) (lf 12953460911)) (node (lf 12396716465226405969936) (lf 1008901980485746734) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856946257) (lf 8707908120375079010326) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84022336846697872777953286) (lf 783715955561054232) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418983) (lf 8264916047727113371672) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 9372026953419035902006) (lf 6510288921) (lf 6510288921)) (node (lf 1144050110474928310) (lf 8560181059691454447664) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1368227) (lf 819750800632234030) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 963864884028997662) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1062950675384467512) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 1153040265016705092) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3490121) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 1144046255204073539) (lf 26941189316623) (lf 26941189316623)) (node (lf 972888033719779464) (lf 7896071249239915102252) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722712141) (lf 1153018271159943182) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961448981879765196810) (lf 3187075) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1466419) (lf 7379562399781945344016) (lf 1466419) (lf 1466419)) (node (lf 12544308438262711230546) (lf 7896071253637961613364) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507192107185) (lf 8781532974780047196196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870386017198214) (lf 1080947480969371672) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825655833) (lf 7527082313574408159256) (lf 3825655833) (lf 3825655833)) (node (lf 778323) (lf 8265105220901695832128) (lf 778323) (lf 778323)) (node (lf 1040507) (lf 9076843016143592292400) (lf 1040507) (lf 1040507))) (node (node (lf 12282355879) (lf 1008913530995081268) (lf 12282355879) (lf 12282355879)) (node (lf 1614019) (lf 900818886352863262) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1152999579059339272) (lf 7852597349) (lf 7852597349)) (node (lf 3211553) (lf 8781623065464292442182) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 810727101253795856) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531386436) (lf 1144008871808499756) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676941) (lf 140747018469390) (lf 15906676941) (lf 15906676941))) (node (node (lf 44533509398543) (lf 774708755769425936) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325524299813) (lf 8855355968876922372112) (lf 64325524299813) (lf 64325524299813)) (node (lf 122610110881991) (lf 1080962874132299828) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662547) (lf 9076590809066900946982) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563877015) (lf 107215269134366) (lf 14563877015) (lf 14563877015)) (node (lf 516157) (lf 7896071238244798824472) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 9372026963314640552008) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887647) (lf 8560181064089500958776) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15637815463) (lf 918839882200670272) (lf 15637815463) (lf 15637815463)) (node (lf 12027664485213765386246) (lf 918839882200645662) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 8781442887394336833544) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 1153049062452035672) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9731907719) (lf 3539297) (lf 9731907719) (lf 9731907719)) (node (lf 62125695688749) (lf 774698306382430224) (lf 62125695688749) (lf 62125695688749)) (node (lf 122059348295822) (lf 8264961095818015064110) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194347) (lf 7231952421693516349462) (lf 16175194347) (lf 16175194347))) (node (node (lf 1466515) (lf 107212048072720) (lf 1466515) (lf 1466515)) (node (lf 65424767508519) (lf 864774695634059288) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 7896107283534492270646) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 7969822198936891752496) (lf 8523800679) (lf 8523800679))) (node (node (lf 6509813777) (lf 131948912074782) (lf 6509813777) (lf 6509813777)) (node (lf 1564735) (lf 1008889885857841176) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 9371954913417183887446) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303419248833) (lf 7969885260326791331908) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1044931881714614408) (lf 963880282359513160) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259987013) (lf 1144026463994478622) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 8560181037701221892104) (lf 15638257863) (lf 15638257863)) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 131948912214083) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 99135754527527676485861384) (lf 810742496564248620) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 738668409583337486) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1679505) (lf 3441009) (lf 1679505) (lf 1679505)) (node (lf 132504104607919) (lf 7896017190651223769104) (lf 132504104607919) (lf 132504104607919)) (node (lf 7718215763) (lf 8855446057362144362542) (lf 7718215763) (lf 7718215763)) (node (lf 62129856716849) (lf 1153056754604359702) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517546408279781031942) (lf 864780748853870616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 6715398552731947221016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441666201) (lf 8265042170506912530496) (lf 119311441666201) (lf 119311441666201)) (node (lf 7986815033) (lf 1062946276331094064) (lf 7986815033) (lf 7986815033))) (node (node (lf 29140078338053) (lf 1008901980485607470) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806208975238779568176) (lf 810743593928343582) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 891820486613844036) (lf 1925351) (lf 1925351)) (node (lf 3326223) (lf 1153049061109858372) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 6641512492847125954576) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874296242312) (lf 7527172396562072010796) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129722466349) (lf 7305793436785970806798) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 8265006115321614434320) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 7527172400960118521908) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 972867685371740196) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410071) (lf 94562496643102) (lf 3825410071) (lf 3825410071)) (node (lf 11511056563710617616408) (lf 9371756720948718764056) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 680011) (lf 9371954901322555981888) (lf 680011) (lf 680011)) (node (lf 2097396) (lf 9003083061446384140336) (lf 2097396) (lf 2097396))) (node (node (lf 15503646887) (lf 864791194952532022) (lf 15503646887) (lf 15503646887)) (node (lf 1613893) (lf 1008905279020367902) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 7231862342004387381256) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 1044953867785797712) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 918813493921300496) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980293) (lf 8855446056262632734764) (lf 13758980293) (lf 13758980293)) (node (lf 1957999) (lf 9076861011850404134926) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 819744752043212816) (lf 5436219409) (lf 5436219409)) (node (lf 11363716797751741530148) (lf 1080943082922999824) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804250415255) (lf 9371909858729212428340) (lf 135804250415255) (lf 135804250415255)) (node (lf 16309182643) (lf 7969876236634862157862) (lf 16309182643) (lf 16309182643))) (node (node (lf 14563877001) (lf 112155286855710) (lf 14563877001) (lf 14563877001)) (node (lf 516139) (lf 7527172385566955733016) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1144026463994544204) (lf 6376054815) (lf 6376054815)) (node (lf 1153061708849987774) (lf 1107986671322398776) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12416589989) (lf 107215269298240) (lf 12416589989) (lf 12416589989)) (node (lf 14430052551) (lf 1080969471201902622) (lf 14430052551) (lf 14430052551)) (node (lf 7449944167) (lf 7305739390291907379208) (lf 7449944167) (lf 7449944167)) (node (lf 3408175) (lf 9076897081329353392216) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13490004103) (lf 3309923) (lf 13490004103) (lf 13490004103)) (node (lf 35737416605713) (lf 9371720687753653223440) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071978770662473870) (lf 7896071250339426730030) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114734831) (lf 7305793441184017317910) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253523) (lf 1008885487811190800) (lf 1253523) (lf 1253523)) (node (lf 93696104730989123407855654) (lf 963853888912605208) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 918834385179476022) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975031351) (lf 9002839867066505691184) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6510092313) (lf 139651063988254) (lf 6510092313) (lf 6510092313)) (node (lf 8523358271) (lf 8855401009271242670104) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668568) (lf 891787497707888648) (lf 140752589668568) (lf 140752589668568)) (node (lf 3219847) (lf 9002902928456405270596) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 1008916280780783688) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 139646433132574) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1062924286098538504) (lf 16040911015) (lf 16040911015)) (lf 3506487)))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 11879686315) (lf 1144031961552699459) (lf 11879686315) (lf 11879686315)) (node (lf 128107668906183) (lf 9371756731943835041836) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 7231916388498450808846) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3391859) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 7084369458605781860368) (lf 16174686381) (lf 16174686381)) (node (lf 16309215443) (lf 7527091336166825705524) (lf 16309215443) (lf 16309215443)) (node (lf 62129454063665) (lf 7231952429390097743908) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118207768879239) (lf 900827138058944536) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 783709903683698712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687640) (lf 7896125303430559924288) (lf 123159866687640) (lf 123159866687640)) (node (lf 7852466233) (lf 140749300170800) (lf 7852466233) (lf 7852466233))) (node (node (lf 12148121765) (lf 864790088797028387) (lf 12148121765) (lf 12148121765)) (node (lf 106115624272048) (lf 918829986595848222) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990891) (lf 140751984590875) (lf 1990891) (lf 1990891)) (node (lf 3162391) (lf 1044943972181082182) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3178833) (lf 2617434119) (lf 2617434119)) (node (lf 91276186993368266130636814) (lf 7526956208386795044880) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925323) (lf 9371846803936382615596) (lf 1925323) (lf 1925323)) (node (lf 132507057873069) (lf 891790796914212878) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222791) (lf 3506559) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 900799095949033488) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 8855337974269622157364) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919587504) (lf 1098968476817162276) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 48932092846103) (lf 107214061027358) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526455) (lf 819738700702728216) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 9371864833728054919240) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529118) (lf 7305793459875714990136) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005875298439) (lf 1008906378532118582) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 900819985864507422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 747672310303211528) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 140751984590928) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959783715651750) (lf 1080943082922557456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040681671) (lf 7084360467899201519662) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 7305658333195195957270) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316511015049) (lf 878307490117713936) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148170917) (lf 9371909838938003128336) (lf 12148170917) (lf 12148170917)) (node (lf 122609976533143) (lf 7379562420672666271798) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 8560181054193896308774) (lf 7852564565) (lf 7852564565))) (node (node (lf 253979) (lf 13086916638) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 8855337958876459368472) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 9371954907919625748556) (lf 17114603743) (lf 17114603743)) (node (lf 17249067233) (lf 8781695115361749106744) (lf 17249067233) (lf 17249067233))) (node (node (lf 15637880997) (lf 1008911880586788928) (lf 15637880997) (lf 15637880997)) (node (lf 118210990497927) (lf 963880277192015902) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 882780299124572168) (lf 7986864231) (lf 7986864231)) (node (lf 3244337) (lf 9076870070726705397868) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13490135177) (lf 3228009) (lf 13490135177) (lf 13490135177)) (node (lf 11215908654132681342992) (lf 7379481334988652527632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192781) (lf 7527172397661583638574) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 8707745990788493377558) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 1080971122617221136) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 6420241640352802766872) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 9371864823832450269238) (lf 5973401625) (lf 5973401625)) (node (lf 140204310323415) (lf 882802289357127728) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1297089473536049176) (lf 918828887084392492) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4228243487) (lf 9372026936926361485336) (lf 4228243487) (lf 4228243487)) (node (lf 876645) (lf 882787998591647766) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 1062957271447371844) (lf 3482023) (lf 3482023))) (node (node (lf 3154468875) (lf 112163272949836) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852101) (lf 1080987063388209182) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 140746615816200) (lf 1908841) (lf 1908841)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p39006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ae0978017025543e621d846ea1ef1da42bc47cf91361f3a3e9c8150fa543d643d88af103a42a2879c1f9048943c62e981a4a1df0c5418581ec860b187c3444301860a0c041b350ed8cae11b2871d0e316a605b457d50eb804e024c1e54455884e41c422a50e5a1ca245c0b68906a1cb059c0b9894aa1c7059c0b98bd69e370e2c18b479b81da04a2387c58d0b1e1a2222acf1b083a01dc03e807f00b61c3c13483b721760a3c1538f5721b21e6c1cd845508b61ce23cdd0d91eae0edc8718455a1d2027404490ed21ca11540b780a521c22d9c06c86370f36113c40a883c88ab43b45798af915ce152431b90eb08a943b60b3817517d643842418637089e43ae41a88b3112a1a9432b8470a1d343a40b38175174943a659190e782de2ba2871c3af08ae024c238902721c6009a872c0cd0916438457c8b2308de159423881f906fe15345be86571ff709143978ffaa1c703bc1b386270411437640388828f9743743e550db8bb6177476d4e2b81da03f2387cf1b084e10a403b807d00fe38ac38750bf9c42391c34d8e449c5742ec1c2838707123d5c715818d0b4e063c2ca859d03da1c241a290be9eaf02140604e2b875e436c04e80270782115c22d80f101f2151471586e90e721b341cc8f569c570e241c28e2b0ac21c2a86dc389070a024c04490c31c561c2c86d90df8ac2151286dc3af0da61c242c683ca8e1f3c6c2138429075e01dc03e807f21b61c3a863c08501391c3e38783a321751c3e85d870f1fe6398e82480fc8e1f0ebc0c88087004e02741e0845701e21514387819121b21afc313867b04111c3e076839f067e3fcc387874f0e761ba436685611cc605d40b78aed218e2bda387c5610e1d432636686e88e1f43243a5870b8e16166438750c9a192159473150c982ea437a731d0e104f6432457c8b4316de2dd408684f51cc543260b390c917f1438658781671721437e2458f1704f62c348638b029e2f3c5c78c868d1e29437645988b8a1b7172c22d83caa1b343645bd816f15f543660b3817517fd435e0c790d58bf60702869c29b07454346460880586be205440250cf85f2433645d87f591521fd2863c4f90dea431a865c6f50de22d1a864c4ff218e1bd43788d0ca18f3ef406b8f24a18b17cc3a48708a1870ebc2e783caa17f1ba47154f1b9e3642fa860c3af0ba60f2a85fc09b217b0ebc1e585cf0e7542ee72590bb02f205bc57750bb9c962be40b68b509c97059c0ba817317a938ae72580cd01ae38ac71287111c5941863a883870d113c6e2e583af01360f2a725cf1b01963914721871b1c953c6e78d8f149eaf3d5c06b8f21a0c23c8285cc7490ee142de3a48688a16b0f448478068a12300dc84850b385de06b2858c387073d42be01b802921211dce3c18773215b20741e850ab803216a2854c5e907a30ea41e843c3875e0f0a7ebc2550ea21a227adcfd70e3a1c6c7ad4fd79ed21c847eb50a7856e0d9a852c18f0bee16a2851c187026a0bd403090a1835a427e8018782a13b1574237509b88d615123dbc7b711621e123efc8a10fbd426630481ab212f400c43d5095915e1f6a846d083211a0192849d07d107d42461d483d100ca423e40e908d915e1e0a45ac8b5116e2112845c20104b9212645488489e373c6c3888f1ca1131a1c060846ea10f0ebc21383c8a10b16a43698544a1070ea40c387bd103a06b437a83d2a103109430b48a786e60e5a3bec77d114d41fe1d383bca0fb22bc40e507b9a322f8c0b48b5e833706140cd5079808e020283bc3db086141d65218a39021a28c2839c16914bd41c62ae8574a0df1b3c2a2506d8ac61c0c3ab506b8e5e1bc439f50678abe419a227c44f0a561152834c5470a0215ba833c76720cb0e243ac47a9a0721ea23bbc7370e721b342e485a88eeb004c3bb8774a0c73fd44314f2f85120e7a3d1c8a90f453c867908ef10e323cba830d0611dde1c5c79250618e421c5477c505f871e1d6a82ec5b30335416e1c68754a0b3134c1f350578bf21b34185870ca0ab0afc1b34fc7856e0c627abcfc71ea23d4c38a8f569f8f41547db87191f8d415639087171f79414e076812ca0a30ebc0c68026911322bc444504f8ba60f1a826c8b10f6d412e366870ca09303bc1b34249849a09241b35047838217dc2fd875aa08b063c0e0504381da049a820c34b05360e7a81fc5650d0e1d623f7c18f0bfa07023c0c7810fdd40f6458881890a322dc428503b91661f2a42bc86d10ad40e63be88549037215c43687f68f77206c43087baa06f0a3c816503591321a92819c8b5116e1f92818c20104bd40be2f68616913322d445b88928eff1dfc44c502d86960e7a815c32120530d9413350278322064c1b3502586623302811c6530e7540861b8900aa03f202c3f3c8b30fcd40761d983b50a89406e19482b105a9406627a8495095d405e24a84c4a02b0adc1008366a027124c2a25011894a1512807c33506622cb2806caf101f62eba805c2b105f140261a1815ca00f173c1e450058f6a400e45787bca00323041cb88138f02204a438c77310e2162a7fdcffb0e893ffe039811d02b93ff61228ffb917a1f6644d87d88fab22dc3ea4ff981da009a3d2c8b70f493fde45f87ab90da1eaa7fac8b711693fce1a2839e9fe322d445b88089fdf0d5c10d4fed8b3e163c39d8feb81f61ba27f4c43f08d9) (ReplayFast.packedGroup 6 0x18aa073c02b0951004601584a91d7e170c864400f85d6177c75b8147031e17bc1d887190e3e3b0c7608ebf062a0c3c18985c30d9a39740e785a900663a7403487850f1a1e0c4588807115e21cc40c88910f3e003c2c38011022612dc8b783e70056454a008c0e50022136426e85450c520d9a008c6cd07621c1c3a5843f2021003e30c8ec11d7e1b3476185ef22ea12dc26c84dd022a044c00780e901ce15143128ebd00221a446c0858b0d96227c45988b90cce198c11985590e8545d6383873d0e923af43488662a2df17bc1d884b709ea0f9c1df915388363aa22efc5ef0762107c1f384d509a63974760803322d61e143c6878b0f0622c44038861115e21cc44887c50f3e177c74d81870bce0bd40d645df8bde0ec420f83e709a63b0426a8e5d0bbe0bc42f245df8bde0ec420f83e709a63b0426a8e5d096e177c2f2c1d31d41177e019813b0e26044c75f8ec30022003c2e186170d161ac475e861b0bbe198c376858a84b73aec75c8eb122a63ae401b916900ca1e2c43087c504b60bac8b08e9b0be21e3440388270752179472e91151d8245bc2f08ebd1d861d2435881af07521a242cf83cf096e1c1a8b7ceb922db45a48484337872a0cda2f2c03722d201943c588610f8a096c17591611d361e34403889122da3b042f29090a2c3061c2f481ac84b700dc8b480650f1a201c44888270752016c12d8e5d222a3b048b7908284b71e2c43087e10f1a201c4488785116220644398783115e096c750915122c1420e8548e9a84b70ea48ba8ec10bca420c3898e9b1d7e170c0e78e9d072a17c40c781cf1d3a0704115828504fe1a2c31b861704b60ef47545175875217b48b684d71d361c2c38681870bd21b142c5861b22e73af48b8c7491d8545be2f8818f075207040e7822b1d3a3b0c8b785e11d7a1d2438584b7079d45be1d483d3096e1c2c39e87491d7a186c3488664a2db17c40c7831509ae070438581cf04561cf474e8ec30e923af430d86910bc219928b5c06522d300ac8b3cea922cb0ebc2e29163884a0f22850c18702760bb48508068a2a73ac475b862f1d42454c8b0c1d31d35454e75b91531d61457e3588ec2a2bb08bc0d5462f806e0ea40a387190e3e01a47618ec11d7e1e343c585ed0d9a201c43088270f8a456474d915b062a18bc72e515b87521c3486284b71d7a17841e951598752061c2f481ad07a60bac25b870ca2a700dc0a19152a2673ac475b80371d8212e440e88af0f0644ca8abc7490bd2061c1d490c50e16167c25b868907a608ac8aac825228a06aa8a9c06922a31e348a7c807104e42a28a0ceb11d6e436e1d4862f89760f3a25cc3a90bca12e41e9410f821e18bc86d8db9009601147588e1707f2032c75b914f1d39436e06283fd1c2e0144758462f821e00bc8a08db90096011c02480451d62397474d90db1c2e032c74e862f1d6e453e8918ebf0e3a45228a0cebb005e031470b804f00a2013474d90db1d62397485688af10f61824345868d1d7a3b0c889c67f228118be0c383a909760f4c41288610f8a22040d58609047a1a2c31750078036401a317cebd22823b0a087cebb005e3aa40878db9005610240628e17009e01440268e9b21b63ac472e862f026a444a8a6c5dd027a019c761878d0f16201c43088830f8a1824345868d22823af28a5c21f06cd43d68258ebe821f00bc02580470092011486d8e5d1d36385c87a80050196058c74e810f2293078c750467f8cfe1f1a8a3c01722030b9407e410f830e04dc176810f220206b287acea900963ac40248e9b008e397486d8ebb005e43d28a2c8610f89450e2a0845ca1eb0fbc87a862f830e0fbc1d386090d161a3475e8ec322821efc3e388b1100e21cc40c8827077a0f4c88a862f096e3b042c585f30e921b143835141830e06b488d81ab05d63b04115913f8be61d2489ed0c52277167c3445139844a0274221845b1d5200ac1de50b5802a16b475d85b1044a3aa422d809c89a3014c74d80551d6217a40238db907f6013470b802f0286031485a44cd89a213342a251379122199a004d07d10f5001e0298e9b00aa3ac42f4804d1c2e00040038009045e06ac3e38807104e0f4c25b84b902560c2c760513580563aa42128eb707d2094c899c14300d1094e06180ed00563aa41d780d1018a3a7470b8085004e064c0c8836704a63d5a2c4c5890b0a44c611881aaa25f061c2ee858a89530e9c2dd84a9077d096e74e8db907d2106c2128eb11d6e00dc0a3825b1d7a178406890b48cff201c41383d084b736e475b8147006e0ebc74e818f04b6385c06380690f1a201c4138db9006e0ea41e78eb709723b0433f86cd225b1c7c75f467f8e1219fc2d4512b8752208c1e744eb876210741e444e989d214fc27551298d9a173c2d451278266052c72e8111019600e40b1800d0155449629283d70a3d448e2e79086a2430ebc803511f8066044c0028066a23b04d4033511b85ea440a88cc2e51d7d445e09e84bb16b544562f284bf07a5444e4408067222321843c5431f8bf2012c1f3431d863a0d8418f510f81b6431a088c03902c60442886c04b0bea133c1f35103830e440a885c7c1221322843c9510789aa0f9a882c1870356427c03351038bba00fc0d651018f8643fe44687a089c715841eb84e2a1fb156c2ba50fb8aba15e281fc5650cee1d4a097c38f207d)) (q (ReplayFast.packedGroup 6 0x148c2158eb70e321c7c7608ec31d7e1b3433f916103560bac11890c51d7919fe2f480430cfd148e0f38e9d1d420e54291815100f23adc55787190e3e0e947608ebf0bda170c36686170eca1c2409087068a473a8474e83951d3628f45a480db1c2e08bc8588b1a83033a6c2f480431d420ea417691610f8e1ef440388af104e1eb41e984b709763adc2158e9b1d420bb40f38e9d072a06045578aa1070a0e7a0c0c07901b6148c70b856702c606028bac7191d6d45b68af8ebc866f22bc3cf400f9d720cdc007515185da06b21e3c3af078d447626b830b0255423e16e8366897312e488c87e09b034544033489f887611ca3f0c1870fc10bbe17782ed113e3b022c1c13b028e39748838eb6866f0cdc01a85831d350cde8478eb122c6360476085831d36179c0c3911d1cba441c75b8143066e019a88ec5e7030e0bd40d687bd115e1e0c88e51078bde0ec48835163876245ea883c41f220d456e1d89178a2b31284273514587520bd488a91612233451441243c788b60f1a6c0c5831d3600d48478eb10ff63adc8ac8d811d42050c88c8066a2b30ec42f6802b1d52171420d83e7078e136426e913588ae15126c0c7fb1d6e00d40a38d8100cd44ce2e2915aa25713642a2512989ae04b2847c5831d3600d40688e9d03ca3a848a8908f1d6e051c03380052252094c72e5129828e00d417684bb02261e84446912aa11f160c74d803501a23a748a881e51d4245a40a08066a0b317a41d482eb0616458472e87c70976201c41383d28ff70ec42f6841f20b1179675e85df8bc20f422c1c1cf01cf034474e400f9d72039c007427f8242057212dd08f00d1039e2c1857d04b6039c760827f1d3600d48be83378f1621843e2916284ff039c76085ab04fe096c19b91591d6d16de368836681cf15f42d5827f04b60cdc75b85830b6e3a6c01a917d0f0a1e2c458886110321f140d681ab05d645d40738ea109c2428472e45b78bca16ac13f825b066e3adc0a380690bbe1e144588819031e16ac13f825b066e3adc2f783b10c2e106c75485bb1d7e1b342d4861f0c4616d43f780e70e1213741c787330eb116d6187831306cd0cde2f7841f066d096e2be8eb104b617b48b6913284b73ac412d85b52265096e758827f0b6a3adc12d8ea9075e00dc2d585b700d2019409e8e5d08b644d41e345b78afa1dca12dc037005616ec032825b1d7d16d62be916c84ff16ac2c1857d1d7616d42db8ebf1d521fec13f8eb722523b048bf803522b23a6a8bfd17d0f1621843e291591d36458e0d681ab05de45d4750515983a61c6475051298bde0ebc20d83e70ac2185c75d86cd09c2136472e803322fa1e343c5880710c222443e290b31d3642840d68ea105d60794384917f1d3942ce1d7818f2252423621f85448ff715f475880370ff617c42f68e9b1d8244cc8b4908c8ff700dc75d85b71d5216d475f85ab04fe3adc2c0878d100e209c25c8ec104b71b3412d4581828601a212dc5810afa1e343c5880710c2209c3e283d322b212dc25d825b1d3518be45888730b15162617286e883831af4761400f9d72003c0e085891d8218bc75081d31d36061c01a85e722fa1e2c43087c523091f862f390b28c5f18bc75b858900d71c64760406980d2000403545898c5e3adc2f785c10ff63a6c01a917d0f0a1e343c588b1100e218440c88910f8a1f8475080111d52106c30b868b0d561ae475e8e9d0bc616241188666a2b7106c30b47fb8bca18bc75b87e18e3e454a317c5ef083e170419b43bd829a414a0e0ceb90382003a19bc5df0c2d09fe1d7916283833ac401b81c11d42074c74d81870bd209fc8b081ab05d60cdc8b491330bda3b0c35b915723050cde2f4909084ff00dc1d487c70f7a201c45788270f060f4c034806509fe45a475b41c1806e18bc75b916900ca1e344038827210600dc3178eb722d201943c588610fc21fec3c68807104e1e144588819075217040c785f1066e0bac19681c1039e08ac74e827f050a082c34590811d520ef422186550b3e187c75e85e107a63b0c37a915b1d810cde19b8ec10e26454e75f87331d850cde2f885df039e3a748b483a922a60cdc099813b1cba135c8294337875217048408ea9066e0efa8a9d1690b8217c48408ea9077e073c74e83151cba04ec19bcec30e663afc37183368bbf1adc761425b8e1a0c5472e400f9d723aec12d85df1d6e003c74d803522a63a848be91198f1621843e287851162206488c918108363aa401584a900223afc76082e505ea39740a68e2aa30300d40c385ef23023b042f39185835645d68ba91839d7a07941188e9ca30300d40c380111d52171430b81e51d3a3b0c3588ebd0bc644c28bfc68b0e7a19dc75e861b046219a28bec3b100ca45ee0158ea922f3106c8bbc5c50791137e26f8544a23300d40c3878b10c21f140d681a90bc645d475e4011805612a488c8010a2eb11a470b822f22df079474e51538bbe3adc01a814700d236063c288b110321e2c43087c5006a1c6438f8ec31d823afc36685c30e960bac17680e7113f138472e474b830e17bc0d685e31d7a1ac43a486170b0f0f5c383400f8bca063c75d800f0b0e1fba365c0bb01c5198e103836681cf17bc1d883e70e1a106c3668ea901ce3afa2c3cebb0bbe3adc2f783b10e321c7c7618ec11d7e170c36690c50b5208ce10380e9887e) (q (ReplayFast.packedGroup 6 0x11470b822f0bd2061c00c801b075200141f48eb90c2e186436286cd1d7e16ec8c9c58b1d86223e35886b7111d186634585a90c32199c8b651918022001475883f11d523ae41f485c500360f2288ec0d100c111d621d854488e311c42a0847480233ac40028eb90022447475b83fb231f07a46dc518d815a45e6457878e91172284445511d9d7207a40028eb9231a36e285cc1532239004675880051d7242e475b83fb1b72079c7508eb71d7245e400283e91d723adc1f68ea90b8a185c34580111d363a741e38ebb22da46062f48043030e08c48c05095830e425285cceb11d7242e48c781e71b71463e75880051d7246361f89166a303186c0d5916f8cce45063e38807112142e600890b91b7245bc0a88e9b1d3a17a402181870752450470b822f03561f1c403882723020f528c5c0c30101462625b83d4a30f1d8c8c2c55f0af145be00890b91b723a6c7508e9d008600141f48e5d03021f0445087930e32030c06d8e17045e45ae0b180b0a2bf3b0425f83d4a2bb1a2c8abc3950509450600283e9002242e46dc913381b61c6285cc05b03d542862e1917c9b033aa41d780050ffb0fa41e444b9916e1ff41af40119d72075475c800507d236e41f88ea9001f0ebc8bb40059d72003c00284b900a2385c0258db900aa397402b8e9b005e45bc6c08eb7027a031c003806905ea1e143c58ec11162218440c87c509a2178c0088ebd1d52457c8414d81a2de107c0c385ef018e08bc8b5878b10c21f1426881a90bce178c1758ec11d7a134c385870d0cee164430b44b980aa012c02b8db9005e014470b8e9b1d42397409d82ed000e3a7425c85e70bc63b0475e86b31b023adc8418ea90056019c3c2878b1162218440c87c509523afc76185c30d9a1d2a841c5ef226536062f7841f09a6185c2c891710e0d12e606290a0800f061c063822f00d2427c0d44005801e3ae400281e9000d04461c487650745039e8438ea8800f3ae400780051b72044474d8eb10bd212e4073916f009a385c01780c709a21ef4457878300ca45a40038eb6911f3af430d8eba89a3061c8ae40e79b72397409a81111cba3ac474d85e91b72001401784d11d6e12ec07345738aba15ca3c4c0d100d1039e1d483d3103a22bc3c180e689a336e48b4802f00ce1e34403882709a1148e366870689a300bc7588111210512e6002814d1d62044474d85e91b7200141d4802f1cba12e475b84bb07a6207445787830266039e0f280e700d112e609991691b0104460e98005800a01cc0248ea1008e397402284b91d6e04fc03b8110897301cc0248045008e3974750842b026e044674d8ea11cba0bb470b8b3b03ce3a741178523163500167508eb1005e36e485c8eb7000a3a6c0888e5d09a23ada088c4bb111d00166dc84b91d6236e485c8eb700a6397425d804f1c2e3a840a39141000a04443d0888d0f1201a28a0ceb11b7242e475b80531cba3a840a3802f00c61e344038827228142e6750802f2172014c74d91690282360285cd1691d4200bc72e915721723a6a8abc13b22ad42e67508e5d027645a41d4802f009e385c062816300c61e343c388071142209c3d891150bbe3b0475e817b02fa0e4c1ca85671d3a3b0c35990b8a2ff170430f86ab0ca90f3e1d483ce911f0ea4447517582c60e540bd515780ce427c0c0488f8bd245fc0c044b9809e073c70b80c71d3906061769160801f3ae40078db9030212e40f485ef0762108c1f38ea122ea3a8472e80c3111e3adc09f85ef0762108c1f384b703aa079c74d8e9d05de397474d803f030e0ec406180cb1c2e02142348ebd0462178c0d587c3111a1e8408980e5004e3d5c0c98f1b1371223e211871982ae020225cc181001e36e475c81e91d621c64750888f1cba0ea406181d503ce3a6c74e8187008617a4040842b0c1e185475b84b91d8246041e9882510c21f148b081ab05d608c475e91571d85460625b879a911f01041d481d51d3617a417691610f8e201c41383d3096e12ec75b842b0a411c66758807f0e3239740a88eb71d420ea406181d503ce3a6c74e80430bd212e40658ec11c2e17b4042914f05d646042e186cd0c2e1c34384868b096e1cf41e980c1104a19ec11588611d7a223c3355181a25a3a828a7c043229e458238ccea10082075474d81870bd20bb48a781ac8303003c6dc8eb903021c640f48ea08e3317bc1d8842307ce1c648bac4e11d82441c8ba471983d239742f783b108463a848c091851d6e04fc48e871f0e323afc7608ec30b861b3430b85a903aa079c35b86b1087e3a6c74e8ebd0c5608c41038b1aa30b460421187fb1cba3a8476082f103aa0c748c1c137167546067508e5d0bde0ec421183e703aa3a6c176803f03ce01e474e88e115420c743fd86fd1d6e1c7c75f8ec30b86185c2d4874b0d161ac430c91378f8e3af440385e3046244da25cc0430971453e8a787c68303003c6dc8eb903d20602894c3af0791060675881811d42075474d91290856051475b517fa2320f4a894cea1008604cc09b8e5d028a3adc076917f22c21f8417591291d8145fe2f4804307521f1c403882707a612dc2905153a2a63aea8bec7131d7d45ee3998ebaa2f317b403545239e360e2c1b2825c822b22340b187a10229060675881d50302148c72e509583560a1433fd0950f79148e74d85e90086061c75081e71d3a) (ReplayFast.packedGroup 6 0x1e3e75c9053000a36e400882690bfe07bc02b878f1cba0c1c1de478f80ae0014208813d0f121e34403878f21071c54760478f91221e3a05ec0bd004d094e034825300cd414e0028db9002213bc13485ff1d6210d475c81ef000a104484191171cba014c1839052a10700dc00285db07521044099814d0b063974808c4bb07a53ae600280111b031c84750488f830e44c242ac3e7002e10ec2ae90108ffb130429e8855115221723fdc4191d511f6e2ee84d08f3f1c5c760401180223ada3c9c7111d8119b636685d98b9e16222d6c0050c121c742d69152802309a400285ff03ea07bc0088e5d02a60c1c2ec84d50255176613480050bfe07d40088e5d03de014c0c78db91d62176421883af0cda03b40138089099919b6183815300a6414a2ecc037000a0ff42ed83a9060e014c0c785d9096e0f4c40e88af0f0603b4068806500563aa41d783c50126009a2ecc15320a500466dc81351b7200cc13480050bfe07d40f7801107d219b402b84191d5200ac033878d100e220c44885d91d82134c3c745d9800a106475485b107d2176430487110d36454a3c7c18f000a0c2486a870b04561a1c39e8ebd0bae1a54335466d80220fa46dc803304d200142ff81f503de3ac421883a90bb6160c88a83d31d8212dc2fd83090e1a1c2c2c886d3000a176c1d4858307a612dc1d781590a3e0f2c2af9134850b1e3486e8608802336e413480050bfe07d40f7801105d619b475883b100ae17f43f783e70ac2134c2648ec10d8e00140ac82850de62d82363c68720bd19b601980050752176c1fe858307a612dc0ac85208b0700141fe881d115e1e0c3c4425b8d361822008c15900223ac402b85fd076200141f385610992096c142c4091d5211d41e2425b82b22cec19f81af16922c6c761827300d72d7c3b48524802300cc00283a907fa2cec184833f035e3b045a48b1b222a09c412d400580d63ae48c78eb900220ec400283e9050a397402a91071d6e101c8b342ef89ba44aa142ceb9002200142c182ef05ea3b041428eb7080e3aa42e286c6850b160c17582ef006a061c0358eb9002217bc00283e90ff6134c028870d0e16385c2c8861703ca1a2c33b8e9d050a3af411785e30355160e0358011000a3ae40f28e9d0b06171475484071d6e19b472e874b80aa441a336ceb900d6079474e85830b8a3aa401582ef006a061c008866d00a2385c063822f03521ef44578783026a0182336c0051d72160c2e28ea9080e3adc1778035030e00443fd8ec10bce19b40d6458380220ec400283e90b063adc20383c91d511b1e1d887fc8b77119c2a2458385de061c01a85831d82179c0d687bd115e1e0c3df88b110e600141f48eb9002217bc30b806b22d21d2c0288e17018e0184099914722ca3afc75486c70b760e9c8c9474b85de061c01a85831d82179c0d68eb90022441c72e866d826a3ae48b487bd115e1e0c17780352239160e00283e91d7200442f786170d1619b42c18eb68cdb0bbc01a818700223ae43fd828500a219b40d44583880e3602142c7c111421e4c3de88af0fb61e0c17780351d7200443fd916900a2385c063822f050a01840b480b085df3ae474d81d300d71e3c75b8ea100d644b20e0c03f030e08bc0d487c10f86228444687930f42449c089918b001a02b2035c78f1d6e3a840358eb90b861b3476185831d36004475c85ef000a0fa41d881c100960f9c2708e5d007e079c74e86170d163a84177874b0d62223c89b478f9d7200440e0804b0ff63b04750917d0b063a6c75c80110382012c8838e5d007e1fec76085ef000a0fa475085c30c2e079c3f08e9d0f7a1c6445780c30fb6457406d866d845e385a0e0c5831d3636e401a80111d72070402a80511cba385c3c785c51d5200ac3368ec10bce0314851466d800a3ae42e28ea9080e3adc2e08ebb0b223a8472e85831d360bb470b8035002217bc26987070e7a45cc0c385e3047a186c0d691410cd91e3e7508db90022070402a8e5d0b063a6c17680511c2e00d40c38eb90bde00141f4861703d61a2c35986b91d7a3aec2f1823d0c3645bc0d641c18b063a846dc8eb9002200143c78ebf0e263b043fd8eb7080e3aa40e090828f1f004400283e91d7217bc2c185c30c2e07060e081ea8b073ae40ea8ea11b72160c6dc8eb700d63adc00883b11d7200142038ea907d217bc02b83e70ac21364859912c8b073ae42c181cf1d39160e75c801100ae3a843fd8ec1214200141f48eb9002217bc30b8ea100ae441c72e80330ff63b0417891630b060ec41f384b72322385c06380610f0622bc3c7879f02260034056823522d9464600283e91d7200442f7805723130ec41f39177899215848afc4610a89004675c91911b7207a400846198f8222843c9916a80233ac400891911b72012474d85e9008e397401783a91d723a840c087c7100e209c8bb8eb70c3217b48af51778022006c758800507d23ae41f69167a2ee3aa230cd1891d3a3ae430c9166a31346446dc81e71d71186600891911b72012474d80471cba3a8475885e9005e0ea40c087c7100e209c8af8011005e3ac48c88db9008e39740248e9b03021f1c4038891104e011470b822f0bd23ae430c85c11d76465475e91710b220ea48c48706a32b186c34886668c3300448c88db9005e3ac40238e5d00923a6c0c087c7100e22443df88b110e6)))) (q (q (ReplayFast.packedGroup 6 0x1a360f180108bcb001475085e50f1512f61d884bd0021179672e8e9b1d42001401f80e7002215fe1df879e897b12dc25e831f1d810f1e210804b076217d488683e70992117c2a243bf88420ec4269831e8627001439083131d6d0ef600880050e42452212dc5cb078d06b61c59014825b0b1407e40e79d62004400280e71d6e0fe439087150e363a847608ebf1d8607443668e9b20b215fa073ceb1002200140ab80e707d20fbc75483af22460f1475f85210a4a1c442ad8ec1099611d2073c0e700223ac40d68e9b025a3a8412d8e5d1d861b14457887b102e00142ed87930c123af434591128617201c3e3425b8022055c002804701da440475f87111d820c2c26b83bc825b039c00285db07521c7438b8ebf1d823b0c36687331d7604b472e90a30f8e201c413888307a6182425b868d05e23af2096c0e70022055c00285db008e03b426b812d05e222bc75e887b077d06b600881ad03a23a820d6c01101ce001475885db0e3a3afc76181ad104a218444087331d76096c0e68e9c835b001438b8ec10e3a3afc3668ec30bb60ea41e984b705e21792096c18707521ef440e81ad07a60bac25b812c8ccb0bfc1b340e7802200142d585b101cd15fe0088005218a3af440b81870bb60ea434a82310f2606ac2bf87c7100e209c44883d30ff6199240bc1e31d391fee25b90a085e317cc1784793830e08c434a90988f1f187c7f4478b8e423ada362c0050bb642b2189c79f0022073400285ff09ae43bc2fd831280130024304466d8a8613b21e4c56109cd094e21d846c802336e4002801108123aa41d784111d6e0ff475883e904a605641e283c90b2216342e78ebf0cda134c3c9466d90aa14722d6c4d50a41094e00883e91b7200142048ea907fa3ac42088eb704a63a82187c865061322cc4234253875e001438e87171d7e3b0480384d30bf20f9a008cdb90b5a3a6c01a85ad1d360c3c129830900223adc6dc80050e2a1c6c7608ebf1d86138472e866d1d5216c4015914d22f516b62d68252877f1a34304430f84a60c2425b80111d6e36e40028eb10752176c01b83d3103e207445888af10321e0c38d8ebf000a1c54760866d1d5216c401580670a160efa184c25300223adc6dc80050e2a1c6c7608ebf1d861b341848e9b0bba00d41878e5d0616412c86285f91d7a3ac440b8e17009a0ef2187c0050e2a3b0438d8ebf06123a6c01a813d061e019c015866d1d510c3e00283091d3617743c6878b100e218441387c522060bac82585f91d620ea480843098bf60c2482542538022360475b410fa2761c1a008c0051b72043c25b825309a63b0426a8e5d0e2e3a840088e9d03963a6c88d82f50f7a1f0c457888d0f061e8409a911e821f004474e8db9061e043c01a88228cb7061c11e81aa821f043c72e830f000a196c76087111d7e054c829465b84a6043c72e8055061e0c2c1de4315874e0efa087c65b1d8236e41878315000a1c4475f8135021e16642c685888cb736e418a82530bf204d4087431584a60ec400287850f1a1e2c458880710c221cc44187c5062a3a6c0c385dd223606ac8818ec105d617e4825870b0e1a3afc36285af0c1245c475e823d0cb6385c8978051074e1fec1f343158b5a0c3e0028ea10f3e004474e8db9061e00d401980311d36397470b824f21050c3e12985f9061e36e40a0810f84a60ec40088e9d1b7200140348067018600ac7548419078a0f9c22d90b5021d0c3e0088e9d1b7200141878035006600c474d8e5d1c2e093c841879e861f094c002878b10c21f143c7879f0bf20014189830f05d60c5475e8e9b0bae42ce0c381ac8f1f094c3c78e5ca147061c2ee91508f1f1e2c43087c50f1a201c44183b1000a1c7438b8ebf1d823b0c2fc8313061e0bac75e91030bae3a6c02b83e708323aa42d8878f0c113ae6172834c8b5b00440e58e9c84a73ac41298eb91cba054c2d68ec1000a1c4475f905385ca38aa75cc5ad1d823ac41298db9006e004474e91451047072c74d45ad9d6216b485c8252902f061c2ef823d22a916b67588e5d1b7204d475c82531b7200dc00285db0752004474e806900ce030c0158ea90cda3afc2d780c51c2e42b404288af102e44e439d430f800a1c7475f8ec30d9a0bc63a4870684a73a846dc8037000a176c1d485ff03e20c3c25b83d3103a22bc3c182f11cba014c12942f1800a176c1d48db9006e0f4c411888d0f4220744578783104a2184440881f116220640c780111d3a04ec034911f05d60bc48298ec121aa094438e8ebd0b5a3afc761878f8d1a45ea187c0050bfe07c47508db9006e0c3c029878f100e1e34129c141006e094a850c73d0e15420e029818f062a4352187c0050bfe07c47508db91cba04ec75c80690f3e004474e85fb061e0c4a829c0c300223a746dc8005002a42d489c810e8627001438e90f4861f17ec06181af06260c3c8a580050e3a3afc76186cd0e0e1d843ae82ac9d7336e401b878d100e1e3e41380050b07176c1e840119d7236e4008878f096e160c758800504d217fc0f790531cba13848418004a0a70014208813d0f12001484184b70b063ac402b800508221e3440390530fde08ac44888830bfa001438d8ebf1d861b3486287091d7a1cf42eb86950cca15fc3045053a0a600126c0cd810009160e00284110752176c01b83d30286160a829c3092105) (ReplayFast.packedGroup 6 0x3a547e880e5022604fe77481d103aa415a089c07f07d2077476381131f6a10742118f9b1fba40ac2ee90468227069c0ee8ec70bd204fc6c081e910f63f742d9860911423f32072cfd1008a02047eb8045010204cc0428e9501be3cd419187210e3e3f747f08fe303aa170c774831d007e0bb481087c30f8a43fc3f1889b1fbe178c7e6906b1f6a0ec441684b7022607040728f9b004e414c4dc506b89760fcc1e9489b8bd6226a810c1a90afe08c48108fb4a0b3075477441dd83ba078482b50078d3e3f32750c0cd1d41207e20e900686170e747f141d9833a3b1a06fd0591fa2037c7da804b0842038438c40df81c241647e88157039a3ba406f871903c6011c0f38f65063a3a547ee81d907ea3f320ecc2ed2305037e82c8fd1084e3e6c2158fdd01be395c01e85db07d20f4440f8827061641342d881e303b23d942bf8ec7065200b40ce505d839e3f7209fc4ef01fe0f3427484bb1dd23d9418e813f05da2d0282cc1e703c6415e7978fdca0a70ffc7e6504f8e423f7206fc1e701be3f727adc7211fa1037e06f8fcd114207340f181d91dd23b1c2ee8f5b1f3610048234f5b9eca3d6c2058fd122461c747f04f5b8b661774022860910f636047da841d22421c647ad5047805a16cc304887d207a413483f819b0886082c88750158e423f5e0aa8f649143036c02286930d3e3f7c79a81cd1dd211a47da83f5202a02040f18fd71eca3f4445081511d29405634f8f35202a3e6c2138fd71fa1405634f8f350d263f7c0e68ee908d23ed41fa9014a0573f34349902188d23f7a80acfcd0b621a4c34f8fdf1e6a078c0ec8f651d8e11a40168fb5229e360419490118f6a0672803cfcd1f363f4472b88771e6a3f5e0f18f2f8e423d92096c02d025a067243bc5dd10ed3afe38d8fe0860f0c1c75f81169d871794760c7f305f120ee2f48043046220ea75fc1af02553af61a0839e9d770d9c75bc2210163188c75540af8a7e150c239400b8162002c05748b7916e0f42758c6271d57021c1044ea9807245aa753c38907453a862b684909d3b13e42818ad2891b12f4849848c9d370e341b34e5d8da60bc270bc50f09f2290a43bc7db0d3e21da004c3d10d2600226dcc87b1b0341f425e48b7a126123a459c04b010122c62e29086909b08bc42648af819e2172454c16315d92286176914e91371ac430b488d8bda148a443caab021a2b72430c04b10c122161c5902a91070d941904879808e04a243bd09710d521d627c850f16b521ce22084728fb700ec3ed486d8bba06aa435c5b10c1121861f3858d2251217e2ed869f07a2424c248485d807608bc0d5910b0161211e01e8846907720ec25e43c38b960f0a42dc53f0a8611ba42cc08b004d21563b783a4909b02b488581aa908f12f42f48841845e20ee413830b035520e641c8eb307d63aaa41cc3ff07e63a9a41ac55d21f120be2fe83e6905b17bc1f34825806a4412087c5f3021d208e0c79046903b0564880481980621f6a40bc03509a106060218180902b1ad47eb4807830a4172401c55520d520062e29080833b06140ce47ff864a40820b2c15f02c906a60c381a887a70ea41e941ab830e06aa3a0c72f0e811d1e39787468e871cbc3a1473f8e5e1cfa1eac3a907a91d1639787448ff320543fc46c590da1b123fdc86d10d51fc6436884c8fdf21b441d47e990da20ba2efc8070bbd1ece40387b28f2f201c3cb478d900e1e32009c86100251f8e43088248f2b21843ca461d913618723e3c89b10711e6644d87988f7b22a441647b191521fa23c5c8b30f151a36459868c8bcb22cc2f240eb916603aa3d0c8b310691b1e45b86c68f3f22dc3f8479d914221023c9c8a10f610ad645882b48c3b221c30e478b910a18722c5c8790b151dee43b858a8ef321d42c5453d90ba14f2363c8590a791b1642f853c8d1b216c29e435f90060d7a30cc80106bd17963ff835e856b1f8c15a40eb8f3a03aa009c7790025177e3bd80128b0f00f42ef457f80864582270c18d21e112f602190a8894b0e1c7974209832208220d2c18d03490f161d783c487970ebc1e543e787620f9a161c19305850ef61da84a4863f15943634313871a41b208bc0570fdd039e1d7904e80230d941b18318800b001475880e700863a6c08b801103a20c4c75040058022045c18f80051d6e05442d6431f8022108475b8005822e001439087150e363a847608ebf09c2415a08bc1171d42004472e8005077a010418f8eb0877b039c00881171d42001418fc31f0afe3ada18fc1171b0107062e784ea822f00440e88e5d1d36179408b8eb70272397474d85e5022e3adc01f80e7000a177400881c107d2107475485b1063e3a743c98ebd0bea1c5438d8ec11d7e3b0c36687490b0d0c7e72e8e9b0bca045c1de8eb6838300440aa8011007e039c1d881c105ea3b0418f84dd09b21a3474e84bd22be385a25ec005002200fc073804b0bba061c8c5822f0c3206aa0e0c03f01ce045c75b84bd0022012c1d8800503c6440c74e87c3111a1e8408980e50102070470b8469016a02ec75e80270462243a08bc011007e039c0258421022e44cc70b41178022001401f80e7077e3b0417a868d1d3a440c3e3880711221b143888ebf0f8622343d0815b220203940b181168d8b001400883bf1d82108402583b10bba12dc1f385f51d7a1a5411886f10cd5)) (q (ReplayFast.packedGroup 6 0x182443f879d091e124422180e7083215b47e840998ba60b9c1e58099034917867e680391c1600dc7ef800b1fba175c349800901a60f442d585b110423e6c3ce80df891e110c1e5403d83ae071c7b240098bae0022005c0391c16037c79a80d100163ed401e8fdf00163ed406f8f350bc220ec77445e19fbe002c7da85e10072382c0e490af1d8d161e01590908017002c01c8e0b0b0e00cc01a8e951dd2063c02883b10cd702147fc466983923b1a315c1d31ec9161e7e680391c16056c2c3802900563b1c7cd85c70b77106c894415b8072056c70545878072382c032878320063f7c06f8f3500d63ba40c7800b00a20ec404280270b0b03c4215c4610b7501ae2f1888e8017037c79a8fdf0072382c72b800b1eca01ac801842b03a63ba2035c00b1eca14f401c8e0b01be3cd406380310f06019403080391c1601ac7cd91650b0a3f42035c03d1f6a00e470584071fa21d2c035453d8072382c01481df1d8d002e01c8e0b01be3cd40638fdf0016000c0158f9b22ca3f440a3853d0f0601a42c2c40d1f9914f601c8e0b018e08d4018918c801700e470580df1e6a031c7ef8235006210f43c28783209a400c83e888908563ba42f885871f6a1614005853d0d160724763808305963f822c3c03d0b0d10ae2f1881685970b3421540838b86185a005c0df1e6a3f7c6d28da3046a00e470580c7006210f43c287830f0e1f7c8bc800b015a020c8ab9003209a15641c1865d0e86134445c8ee903923b1c8ad8f9b0b7e067416582c70bc9161601c8e0b0062037c79a80c7087a3f7c3c3879d07d2107c7e68fd10d2e3a8229ec6690b0a19aa21ec0391c160194030814702763f4474a874b22ca3ed41f88f9a885716f40ce43c7887a18aa0eec2b70635037e01c8e0b1f9a037c0adc3e90806207a06fcfdf039e3ba42f180391c1600d40ed8ec7005207947b28fcd01be395c06e808502b6071c0338783200614f474a804d0181071e01c81411c15056e01c8e0b04560504412413f81a6019206fc5e3006a032411e8065213e06aa035c1351d2900f601c8e0b07ee3f3201cc039007a3ed4025806b1eca056c210808103d23f7406f8f3503a23ba406d8e570fb61f04884822f01863aa474a84d50f3500f60358f65007a176c38f403d80d63d9438f80df1e6a077401e8049008a3ba472b87db200621ec1e3403d807201ac7b2815b01be3cd401e808103a2036c7748fcd1cae0fd4423403d83ba00e406f8f3507d2109c7e68f9b038e00f409f887a878f3f340e3c69f07ea1822035c1c7007201ac215885f1d2a0f1c4588f9a90bf054483c43c780d60784763802d0b7e071c01c81d51dd23f341e3832301be3cd407f82ed0a7a0c743df904d033a0ccc0ab80d71471071e03581d51dd2071c06d8e568f870e147f941c781863f3401c806b078e037c79a803b045e22bc1ca8163212a3a543e1874b0b8a3ed47cd83eb108d01ae7ee8fcd00721c747f091231f36037c79a83c70d3e1004435887b00d610847da803d027f3604774403d8802037c79a869f10d621ec83e83d1007a04fc72b406b80d63b1c42f81c71dd1217e06f8f3500721c747f091231f360f1c200869f10d621ec80188770a7a395c74a804501b60544040406b878e037c79a80390e3a3f848918f9b08021a7c435887d209a3f8c0ee802d033a0ccc0ab806a878f00e442f8fdd0bae176c7ef83c71f69217e7e6803901be3cd442f81d51dd217a42f18fb51fbe1d2c2348e951cae00fc176822f0351217e3e0910920b200e406f8f350bd2178c7da8fdf0e9611a474a8e57045e033c75447c3807210ac06f8f350d2e3f7c44d8fe28a7b00fc17690b283bb00e42d885af1f36448c7f0413fa08e071c7634139909214f201cc03903ba3b1a089c3871fe500e601c80db1f9a395c09c8fd10ada3f44089803b027d044e01c80c30f86044c0078fdc822700e40618fd101be3cd4205869f092220fc80187db02251f0e06f8f3507d210742148fb510be3f7209cc03900f21f0c74a8fd11f9a04e47cd8fd107fe1f0c74a803901b6395c0b1807d15e11f0e7cd803901863f4406f8f3501b6395c7e6856d11423d943e187af02291f0e01685bf209a067416287c291433e6c7e88fcd07fe22840e88ee89143037c79a88770e3f07a47ee4115872a05140c140399fa204547da81dd0e3e3f7401c83e907da207e0078f9a80733f4401c81151f6a077438f8fdd1d8e207c2df85bd1f363f842149120903f207c3e1c0ed0f85207e38f8fdd1d8e0b140a5881e9083010c2f4888e903f011c04081d508523ba47cd802d033a36043da47c3829603f238fcec71e5e16cc1fc85db01be3cd40e88ee91f9a1a7c6dc860883bb07747e8411580723f4408a8e570762011c06f8f350e3e3ba407283e9083a108c7cd8fdd1f9a177434f8085208e3b1c0c68ff889bf136c26f471f81be3cd438f81d51f9a3f74234869f08161afc06b8ac48e3f07447b28423209d045601c8fd1013e03942118fdd103e044a072c0470296020201cc0df1e6a3a540728e5700721c7c7da804b10823f7421181d5105a020477484b7026607a41178f6505da06a408a87c28227044c77448418e3e3ed402580e51fa22104774881f202a020240fc3e9103d21060898fd08e3f3a540728e571fa204fc01c80df1e6a17a4420906b1f99044e0e88f2e81cb) (q (ReplayFast.packedGroup 6 0x67440c886d21660ac41b682370476056e25c87c90435000e0308ee901be3f448b28fdd0bba00e47058e570062174c86084652252110c7da83e91f9a12f40648821104e424424691090f1a000c055816b00d1037e72b80391c16075c7ee8fcd0192056c06f41d78072382c72b8411018a037e06f80390b02382a06fc0611dd200e47058e570f06400c12b8fdd1032075c79a80df1e5d095e3c1907d00c23ba42e28fcd02b612f42dd8fb483af444444087832006018477480391c16395c01880010bba1044436860904561c8438d868b1eca3f847f185cf0bb20f2c2cc859f08ae1a243a7906e82f71d441c8413d855a076c105819b1d8d04b60318e5681bf16cc0eb8ec6815b206c262409981320192031c039018a382a030c0df1fba18ac06f8fdd0072382c72b80ad1e6a031c01880631d8e00a421e87870f26018474a813b22e9018602980df1fba00e470580ad1e6a018c76380291cae00c4063843d0f0a41341658fe10b8601840c780ed059a3e6c073c5bf0259018e06f81c91fb9018606f8fdd1cae02b479a80611d2a018c7cd81d31eca19a401c8e0b0b8a031c0188029087a1e0c8b2907d1fa244a41f4841b21b63ed2031c0df1fba00e47058e57015a3cd4063803100c63f8431580391c1600ac21e8785209a0b2c33440638072382c0158e57006202b479a80c7026600042fb813d01be3f740bd80630f0e1e4c073417b8b860fa430b40e7815a3cd401c8e0b01be3f740308e950266395c063816302f60e5431540618266037c7ee813d0072382c72b80ad1e6a031c00085f70062014c0e98f6501ce41140e4825904ae3b1c01480610f0a41341658fe1050a0b140768367061b1b4416142cd875e43aa142c0391c1600a4063803100c21e1482682cb1fc2170c3c1907d033a15f42df8f9b0c2e00e470580310509039e01c8e0b015a3cd406f8fdd026604f472b80c7000217dc07386690072382c018802900c21e143c1904d20fa06742be85ab0b7e3e6c30b828588360fa414240e7861a0c4401c8e0b015a3cd406f8fdd03a63d94099813d1cae031c00085f700620d9c12b81c91d8e00a416680611fc21e143c18083209a41f41f480e70afa16fc1e88f9b08363ed2073c0391c1600a400086270336082c75540df866e3ed407380391c16395c01880ad1e6a031c06f8f9b005601947e6869f0b621e1481e907f088a0c542a587870f3a04f46d18da50922140c24780e3158a0f5c56e448f8a9e12543fe40df80020cdc7da80570072382c72b80ad1e6a031c01880df1fa2106441781c588be002a06fc0e70072382c0e28065200e1e1c3ce871b1fc23f342e780de838b00e470580291d8e07142e98f651eb6119620c9128866f00e470580ad1e6a395c06384651f36401c19b44658bb600e470583fd015a3cd472b80c70b0d04f601c8e0b1cae02b479a80c700621a2c2678583027a3ed419bc0391c1600c41278ec70bb60ff48608443116e3f3209ec583027a0cdc7e8841907890cde09e85830e36430c7f0413d81ce160c1d7844308ae3f3409e83c108323f4400084650cde151485286cf1d7d04f602b868b000200e4705882f08ca19ec25b800b091e151408b8fd1107e210c26d82eb066e1e3474a813d223d160e34580391c163e6c204802b0b6201943c28787222240f43ce8881062a21ac2ed8fb500023f8c7cd80391c1610242ff85831d8e07147b2871d1fc217441d884650cde117c83790a48b0700047e680390d1606540fa87690b0610dc33d91250686045a2c1c057000220bc22f84910016140c7e844cf80023f743588fe2849f176c1fe80290b66093a183c20906cd070e3138208815b417472b80391c160c1c04c80391c1600c40e18ec7005202b2183c30703863b1a183c0010072382c72b803100521e1482681cb1eca0b2c7f083071f6a119422f8f5b0a8a002c83780f107790c1e3c1907d00720c1c70544c98b3e163c374430787fa160a142c3d11f69093e14280648287174c89440e780720264705400b899e13242a2400180163f7401c8e0b000202662078fcc80033f7c0058fdd0bae00e470580991d8e16cc0738001006a3ba40a181cb1e6a1a54304888122221e220a1c039001602640fa80391c1600040188e57010a00d4774802f01ba093c060400181ce002c7ee80991d8e16cc0008fdf0bae00e4705830700cd039e0058fdd01323b1c2d98fdf0bae050c0738307a222220430486931f99050e09985e11f6a00e47058033006a3a54774814302823f447b284d5060d039e00080391c16039c032458581a23cd204cc5e11f6a0ec40c680991cae0144042802701e217842158fb481cf039c7e640998002161404c8f348b0b00e470580311fbe002c7ee85d70d2a08d406380650f0e44443ef8881050621ac304820b1f3616bc27082e71fc1026601c8e0b0062000404c80ad818a019204cc0391c1600c40058fdd1fbe1e0c80181c31dd208f443640018bc23ed40058fdd1fbe00e47058001000600a40158ec71f363f3404c80e70b0a395c38f81c31dd208f4056910b10d91c7e7ef800b1fba3f3434985d70072382c79a86bf046a213456280ad1dd2106488481c51fa21e1c7b2814700d1161604280510b0a4142073c03901a6382a04ccfcd00163f7401c8e0b00523b1c0158f9b01323f842d780c30bc23ed47ef85d70d26) (ReplayFast.packedGroup 6 0x2d5c04a8a3d09061db451e83a3070e2c6c13a8f1e850b0f4404a8a3d02de0a145ae44578c9a1ce221ec7fb0add10960e9813e87a302541e8441b8de60be21e9d0350e890f460b3816b158605a455783cf8aba0c5219bc76d07450c563b6857886231bcc74b430b8f421142142c76f21f5095e12b816d02d228f212bcaf102e6295212ac7d90481070e39786f70562070a11dc38107062e7211bc3650451076e1c48767074507663798fe483af32441dc8c8483a71c9c0e4c77d1175071e3f788be838743443a341ab852a06061c383a282fb1bdc3a14147820e0be209fc37d00d31bcc3a1406786960a941d2404190ae22fa01fc1af04b900f61c28341074100e61c5866504cd00ae0158039008601046d84039805636f401f8db2805700cc01a80371cbd001e076814f01f9000e0268ff88003019c01e80391c160004014802b1d8e3e6c2e39128800301a4000800308d23ed401c8e0b1f9a0fdc003813e80d3000400184691f6a00e47058fcd07ee118c235878320fa12f4774818f009e021480e854501e2009a033c007007a000c1f48067075e106c2128fb51fa201a43c1907d097a0f3c77484bb031e013c3358e9480d33f341f480070072382c09f803d00ce3f342128fd107d200e470580290a7a3b1c7b281db028e3cd406a806882f717a40d5413da14e1ba2096c8450965019e1f480391c163e6c015812d1e6a00f40f28f650006073c7748007000200e470584691f6a12f4413878d038e019a096c0391c163e6c015803d0c260fa40038003000211ac23484631f9a3ed406a806521221e142be85e9209a3ba40e481d31d8e3d940ce82cb058a3f8404cd06f0dd1001e00080030072001c705403d8006000401c8e0b007a001e01b8006807b000c000803d000d018607782c2807b00e4705803d00563e6c0308ec70ba60264171812d218102660308ec70ba63f74001800100723d9438e8fe105ce069411181f3009e0262096c09b0349026604283af031a009c07890c108ae426a01ec0391c163f741fe85db00c23b1c3b9803c80c7070c1b3403d8072382c0328067007a1612030c0391c163f740318fb507fa176c014806080c7000c234800080c33f340699090800f11a47da40038072382c0018f9b0056018c72b8031025a01943c2903d000e01840ac8fd104760c540a68e9502c604cc04c413b897204563f282d481331e1c3c9850302f9018600380630072382c72b803100063e6c015812d00ca1e0c80180611dd2026426890b31e6a0bac08a8fdd0b6204ec185834c8277001c03180391c16395c01880031f3600ac09680650f0a413416282e303b104560308ee90072382c72b803100c6000c7cd802b025a01943c190030132134479a81e5000d026600380630072382c72b803100063e6c015812d00ca1e14826903d00c23ba42be85dd20fe3f7422181df1d8e066c10581e501ce0074071809c800f018408a809905d60c7418c82bd000e0adc07e4099827608dc09d8f650266053c7e88007025a018c01c8e0b1cae00c40018f9b005601943c387930f0a40f411d83150a060cb40c1400780c600e47058e570062000c7cd802b025a01943c2814f1fa208ec09980ed022a02647b28783200641340308ee9000215fc0d480070e423ed41158f351fba0ec402a86b3027a409c42c413b9eca018c01c8e0b1cae00c40018f9b005604b40328783200601847748e9503020bb48518fb51fba05ec7b280611dd23a5417680391c1604ec4548e56822b3d9401c8e0b1cae018477481150282075c12a8e9505da22a212ac115046e075e01c8e0b1eca050408a80631cae00c40018f9b005604b4032878320060184774800105d60c741c5838d216615fc00380ed0baa17747da8f351fba015435981290d120f5c2c78616822b3d9403180391c16395c01880031f3600ac09680650f06400c0308ee9022a3a5418e818105da428c7da8fdd02f7058c0ae841f177d045604c8f6500c600e47058e570062000c7cd802b025a01943c387930f06400c3c2903d00c23ba4000814f1fa212a47f081d704ae045479a8fe304aa1ad40bd875105d642cc39085d51fba1a242e182598b3e1ba20bdc001022a3cd47f1825502f508de07680630072382c72b803100063e6c015812d00ca1e0c83e80611dd2049c0958055096e3ed42f483d283af08ec03180391c16395c01880031f3600ac09680650f0a41340eb40998072382c7b281410726018c72b803100063e6c015812d00ca1e1c3c982370132159c0c141d7858a075a11bc039054a038a06fc2a5073d026601c8e0b1eca05040318e570062000c7cd802b025a01943c1907d00c23ba404c80ed01be28f425e8fb507b60f5c09440df825a026401c8e0b1eca018c72b803100063e6c01580650f0a40f40a78fd104760c5411b80de84af15b47e6423b80c600e47058e570062000c7cd802b025a01943c1900300c23ba42be85bf0b6213447638fdd03b63cd211bc0391c16000c7cd802b00c6395c018812d00ca1e1481e84a91fc2413428183291532075e0ce82e71d8d037e28184f51552048456d40999eca01847748e571d2a0c74176816314a1018e01c8e0b00063e6c2018fcc8007018477480391c16395c0188da31b4a037c7e891651fba000c763802903ae018c04c41d78b6600a42ee80310f0a1e0c8269003100e))))) (q (q (q (ReplayFast.packedGroup 6 0x192409988af17c22f74281900d012e022c19886e301ee2f6c013806d11c226e46d1c8a110160e5c1ab83551b03086c5efc2d50f621f32450d03b0fce22824dcc54706d618b431b873917c61d745f283770aa20e5c40588110612238e3fd84b5089215ba470c26904d61dbc5ce48b786aa0b52458c1f9173922be87d8649045a2e24457875f17c922be099836b06ee41c428a8bdf0aaa1bc43a188c110261da45f18279072e0cc4806487b892a13d42624649845a2bc40bb8be10c922bc419a809717b62e241b5874f0ed21d7c5f18be50c6e0ddc1cb880b2076086c0fc8b9d052221ea454c55b0af1228610d835b05a921ee578887b1712025c5ed8be30c6e022c1b5895512a243ec3af8be5066a0ddc1cb880b20761f9c10d835b03f22e7405d80e300de009c07c8baf05aa223e3718bdc90f71da43a7c5790af6156c290464987262bc40bb8be1045a2e2413c907b0c131da487d422d8c121d3c304822d0266192404a8a5502f22f845ee900d06d22954191871b10f62f8c13e839710161b8c3f382d505620d0c5df48898f0222b2324c0950c91220642484ae90ff09cc77d4649845a18243248be3026625544a88a5504fa05e45f0878d17ba40341b483310dc621ec1cb880910163fd43ea87e705aa0d6c15782b1177e1c8408e8be510fa2e7432f82410e82069c375831c90fb06ec78d487b92aa25441bb837117ca1c845df46498c1208b438d8be102f2025452a463f8c9218fc2d4487786ee21b62aa866a90d70ddc3a1484d870a3af2423c8a30e55210e05d825c8c1308b45e6822d0c122bc404a882594aa05d41e78be0900f0104262430b87a61a94298830b11291e1619f839e8c13026c5ed895512a22f742a5860901f62ebc2d98be5012a024452a80f7004e1e145f084810aa21b8c281856f10ca0c2425784950cd22f7a3c2c76d0ae5182607d86088c4f154409f4609812a29545d7809b17b605642528b9d05360e7c1d283850eda1dac5df8be117c60ca424082751dd916ee151811087a31fec257852f0add08b61e8822d0c1216ec5a48785139227343c6809b1a22344c2a588250f3a346c1c18559100e189c68a883f892a20ea313c11f0c4d20ee27a86f1095e22d43a1482581363444689854b09de14544128d15108a125440384ae904f157c3af8578904b145468a8557139a27247fa88510fb6337c3908d1b070619aa390c55f0ebe0e3439c87570eb2190c390481f84020a2c05d8687071e098a3ffc5f10c2d1e0e32f8744811b023401345bb82da182404d85bb012a095c47088e3157a207c3c68abf06d2152c371882515420ac4192878305aa03fc08f87e515821e7c37a87fe904b05b430485bb012a095c40f8abf0dc6026c55e854b11c2238c3c68369023a2094277851502ae2b0424a8331095e213c1848781114a0b6c0ca81b5063a07c437585ff0e5120967ff82568f07189c1b484ef0a2a2b0424a86e3066212bc16a8781109d16ee0b681710b7518263c1817102da16ec3c186090e9f025412b46098f0605b4304874f0562207a410c559027d207e04a80fb15211d3e1a480950c121e0c0b6837b06462a441b48abf02b21b8c16a87e51fea15cc3af874f158d206617c90cd0e85205e39b875f00d2346a403cd1301f61b8c65447db89de145468a8d130aae043437a90168f3b157c3af85768f1b024407b80268f1305642bb4783845a1e0c3c2cd1702de02545574783845a0f445a4877382b241c23b7c0b701c51d3e2ac80688e971bcc3a181c90e49182611683d10e9618245a4474b812a095c0b6834315411c862f987768e3f1fc4455471d902622b238dc76908ad1ace3b4857a8cd71bc43a146098686337a142c9cd02e227da116c095045a0a14304876d0e721cdc01e81810c9a15cc28a866b158e33d46438d4f1a921c2c13a810d0dea0a840a78e6a8cd7419c1c4855f0eae17cc8254669823e18ae1a5862780e60572304c48f071241022f0c34b074116ce1c4876121a5123e6a6816f158d0a861128738845b16cc25282a1091e0a1414d839f070a08b40b78c8319e2026c13a8d3b090603ec7768329197908b62d9848f0542129414d839f070a0d8c1b083a50ab20e0c14286270de61d0c45d87f50bb2178419482b1045a0be417b85ff02c6069c0f681f300f201cc561809b157a089c7ab847f217d17660cf82cf0e6608a2116c2a10b66129414d83a50d161cf41cf8363070a189c304865f0ab20e0c3798743117a1dfc2ec88bb0efa1fd445c83610e5e0a14395872509de1b6c16785e1045a3d8c7af85f322790b3e0cf82e8845b057c15882f905ee03fc0b1822d02ba179403c81e100e60b3c7ab8e128bb31a8c3168229033e06842f083291dea226c77845b386960a120c0c28903010a8624782850b661764150857c8c4f02545504609812a29fa2f0c09515211766142848f0b661dac04a8ac48ba71b8c39345c587c216a22ddc095158516ce0b78d4b05461dac2be45b1833e08a2150c2a305422b122c3c34b0b0116162ad85150aed160e27787268b030a6c1d2457d86960e9229ec51520e1136e1a584a4899f013c01344bb8cbe0f4a247c76d091d12a61f28470892301cc0fa448f850a123614d83a502b215ca142c3d1050a0a8451e816f16ba0894232c76d0e710a161e8828516ba05bc04a8a3c850b0f441428b5f0136) (ReplayFast.packedGroup 6 0xabc18b476781be0db41a5815f074a09a4153828f190a0dfc0fc8767007a353c679872f056223840ad40df94fe05bc1a58be515422b1406f8d4e97cb0e0c53f8f2f0aa605bc1b6815f15422b1464282a503f2213479a8cf295430d2c4474a7f8696057c6a582a7074a1d946a683830ab20db4797884d190633c40fc8f34891f044411d822d180e0f3c247816f187609ec1a58f2f1902320c6a6837f03f2029432f8be4891f2b0c535855301f62a447da862d0c6e238455e876101263fb42478f2f07061cbc535836d02be29fc10481f90cbe3cd46118aa111720e142f282af06cd3ed607d8a911f6a1f247fa834b1e5e320453f8c61091d3ed61b68da514fe3cbe1c390369d4315841f190f89d1f06bc18e4ced8eda00f264ec0a51b4a09143ea87c897cb09143ec88bd18451e262ac83830dee2f923b3c3890ece157c3c483a0980f044411d822d180d0d1e1a383a0980f019c3b68c0698ff3a3c0b18e5298c3197c6114c3782420c6a611c3830ab21d12603cc611876025c61c8c370a96395c4318ff506963d94603837f054a21341cf8c23071201a461f4c618696318431b862d18fe368c69d4c7f9eca318431b862d02be154c04b8c7f06fe07e46408fed011634fc10480fb0e5e197c65b874506da3cd445c85e519da0abc1c2836698c331841a58f2f0aa63d9404b8c7f06fe09bc0fc80df1a7e197c3a288bd0fb21dfc12086a3034e17fc03c82a503e5037e1c480de99030e243b083a098c3110c64080fb197232f42a5847f1cae218c4328ff50f420c2422885371b621b6c39b876119823a841c1806918c23274779c3411ec9395e2a9847f1cad32061b68fb519020dfc1378da50f921f4481d8ff50ff622547798d430aa611fc2a4856f1c261a9427c8d470cae35043b0856320c93bce137837f0dc60d2c15283a5109a0e7c1c48ef3065233d477bc5590f053bce77987331ded3ed61a58f649903320c640855308fe152428186e30ade21947cdc7a10612114429b8db09ecb0e1c14a839e9ec711fc1e94ea186fe32f46608cb70aa611fc7094be38eda096639b87390227172412c8654822308b411d811117c6059c0b583cf022520662cc913a82273a8461d8ac3012e34ec31b8c3b0ab20e0c7b18f9b10320d6c1a88f6519e21bcc3a188b92076369410d8c8304d2044a7cdc32f1f35206640c8f9b99e23d9615287c2903315641c186f3020620627b1c559070632f41998f5f19e21bcc08182b110313d7e1528b889eb707e40ad4f358e5e1bcc15890d10e853cbe04b8d3a9d430f3c7504ee981e23b1e36983bc9d432b0c75f8d4c97c72f8c5ae816f1d4228f2761c50316b13a8604b8b5708fe2c1c31b8ea116c23afe1c487611d7b0a941d14ea18aa62c1c0af872f0706384c58d8387052a0e7c1918ea1067e0d1459d8b2d00d20db415888b911822014168c7e7041a0b42750cb071c262c6c1c38295073e0c8c1e986570176098c13281f7034e3a8419f8b3a9d4301a43798e95917222ec81d87f504360d4417b4e1384de12ea705c6d500c1360e39381c90e852f9608687471fee0592088c22d047604445f1c76d0e9d2efe3b3918482232efc6a58b5d1876059c56182ab022235341c1872f02be1dac39b81ab074a0e8c641832305ca0e140fc8cbd19e20db4379810305623b0a5dfc15f02de05ac51e8b0716be0aac0888b610e5e0e0c3b5873703560e941d18b1b05ca0e140fc8b2d16760db403482b121a12e261c2878491630a9c42a482588a214c42b746498cbe1d0211dc649179a08b45c4823b06da2ebc80680fb068a223c5f18e1311620a9441248b197ba1f0c1d28bbf0eda2f842928505065e3bba447c76b054e0e9211dc649179a22c4447876d17c2382c80688b10c922f34447876d17c2382c578876117ca15443b58be3045a2e241a58e131b060a3c1528b9d0476295432f848b0e8a22fc3fd8bdd1cbf151c72bc5030add360e397839f109a0dbc1c38bbf173a01a4158832903f222e46c185e49c2709a4137839f070e2e72447c8b10c922f3487d8be11c162bc44478be507121782447c649179a22c487d8be11c162bc401e888f177d382e0ba809714a9223e3248bcd06fa223c6de8b9c911f43ec5f088b10e72192c5f1862d0e6e154432f8745111e22e26dec387051e0e8a458c64917b622c45f083cf179936e61c38297074536ce1c2833f074122c64588865117219245e6854917ba36cc5f285510a0615bc240847f14aa2f8c3b582ab03560e8c11d838500d22efa29dc2d50fca1fb425c87f10a7612ba6d9c649179a1d841c483a1069619245e6876107120e8c5788175054a2952034c55100d122c61168b890c922f3481d88b10eda1dac5f186371b4a2e746d98649179a0e1c5f08bdd0dc62ebc806817514aa0a547f94db3845a2e2418488b10c922f343b68be10a921dac5f1863708fe1e84228853717ba36c628184ae9b4b07e4137821a916322c4470c62d0e7122c639b888f8db61f9c81d8649179a08b45c488b106460b944478bae91630e941d08269070e22c410d488f91420b5413482b107460e145df4649845a192412b8a55026605e45f0900d06622e2452a8277111e22bc31688e117b6368e39d89b9a242255621d845c91c32f7447089518dc622ba470c62d0c6e1ce43b48be2915f0dac6d14649845a2e241b5895512a2)) (q (ReplayFast.packedGroup 6 0x6bc78d81f306ca1ac412f421d8a8615042734219843a0d4c10c4499852612622efc5610cda11da12bc5510aa62f6211dcf7d1bea0fc47cf422d82e2242a088c4030802382206fcf871bd2103c7cb40a7822208ec053816904ae037c04b8b5681bf08ec088822d096e037c108820f0a4241c2116c8e30476029c0b48111045a2d6224cc1af04c10a1605c83e308e109960da831c845b08ec05381690222037c108820f16b6095c13290710ab6247c48e822d160e057c3af876901162d8483d872f0ab20a143718b2d01f2009c05c83e318fe11c432b8c23117210e43d0854b0d1a129c229428584f20dac48f891d050a03e401383e3077602e42388b1b0cae36943e58c22877702ec69d4285965a403c4574265822208b411d80a702d22c1c06f8211041e18dc3b4907a814f037c088823b1692059c557826501be08ec0888211041e43ec11d80df0222084410787690476037c0888211041e41c406f811104762d240b38aaf0422083c1168c2913e641ec1428d1b0ae2344c2a584ef0c6e15641c1872f138e272c0af881718e209bc0fc865f1c26308c45c88bd117e1e8418487d90efe30dc12286a30d8a187422980a70152180430284970932162c1dd85de902f1484277808b0ab20e0c5a489cd139202ec63f8439197a33c43a18c23102e1bac32b8cdf08e20e2c1f184d5004e34fe07781af064133c631b89cd139222e445d87a10efa114c22884a719e232a407c80271a7701bc67ac29101c533c61b6833311421a7c3964cbd8ab21cbc4e689c902be1b1c3628845117e12bc61186e30cae32a423880f907c6009a63fc00b08dd30ee24a84c293e7037c11d81110422083c3af88e38476037c088821121f6083a142c28501be08b411d81110422083c5a48167155e022c04b8d111392273407c80270dce1b94614855d20e243ec05c88270a421da43998d1b07c641ec237885b08e218dc21f85a90be6000427686f3024a337a3a7c49509ee12ba142c0df047604445a48167155e025c6888ca906660a141168211041e30a4413874f1a361da4399907b0c6e1574838800701fa03c42a288e31876038c4f981631cce39d434f81e918fd30ee05d846318e209bc32f8f3293e7038c7138e3503d21a7c72948e38ab20e0c7098e8718e2058c05d8e46850b08b406f8111047608441078b4902ce2abc6148ca906da025c68882a9052241ec638863706fe36943e48ff5104e3bdc68d421182d605c45a4420f9a2e05a45ae411181be08ec1168111050a08440b8816d1586238c61d8cf501f632f436d89f3011633bc07b802700da057c1ba833106d60aa465d8cf105620b543f587e70f9e202c69d862d0e721d741cb8d4d041e156479a4d3b97ca1dbc6414cf5812e33d407d8cbc99eb30ec6a58d3b0c6e09e436d8cc1866222ba471c21102e205b4561828511c630ec6a58279012e34ec31b80fb197a350c65cc33112a1238e0b88c3b02da2b0c04588e319712f961b5826b17c932e64f980fb0e6e1cec07b8cbd0c5a1aec013806d0662038c45780b704d6320a471c17101f632f43718d428423345c0b78aaf0422099604b8d10842330a465c8d1702de2abc2a989c9050a057c132862d0c6e346407d873b0e72022c07b8ca90db61d740138d1b00da0e0c1088cef00d2330216cc5490fe2238a034c2b100d240cc16c4cef8ba20692108c06d032a084479a8cc199be0aa465d4cb986da03ec65442659a2e05bc55789c918520a1404580f7004e32e41324cbb868606d40f54cb982de2abc65bc06d01720aa40714c378a6e111425642659a2e05bc55789c9050a022c07b80271a26346461b8439017232dc6388da50fa21fec1324cb79a2632dc68d8565063e1a1c2a286d3190e0ef265bc553070609944318ff518461d0c32b8c870de23452643c56107c611da61bcd171a3211fc2a48c3708a132163438260986f1e8443282658a92395a130c26506c609825f2c1f904351f6e325845c82231dcc06f823b02221f6a41dc557070612542a586e310751f6e4138d1b0ab20e0c07d8ca9139a272407b8d130dc614f468a86f1092a1574838814f10761d0c2a588bb1a2240e4049843b0fb6009c2a28cdf036a0ef4369831c93f341bc1de47638ec619ae33c8be4822308ec0b681110cd6209c563466b845a08ec3b9853d022205b407d8c37104e30fc4fd89f9198235241b5866b011603dc69f8d47004e152c371849509ea01b4257884f10261e0416d82d5032a0abc1588cf5023a06d443e81eb190e09a44534c3781f6209c8124ac18e0630da4f8c6db115d27be08f815c8223044483849a58b8e0692088c1110476057c1ba816d0ab226942778515134e1bac37886f319de08ec0b6851515821dcc4f789f101ee053c045831d036a009a4d3c7430392174a088c22d0476057c1ba816d0ab226941b483310e7a41c42778515187204446a088bb11821bc43be88130e4e0e5c36d82791a8a1da439b49a581f62a4465c907101f6269c4d2872f09de145465d84950de21d0c45c88bb207213041e68097011603dc65b80270a961a3421c855d017211ba2e9c3310ba5301e378887a97cb0e3c3ac466b812e2b1a247c3971fe21d0a088cd470cd6350206fc23b045a044424780de8ecf195c0d3838704bd037e1a580df111e30f206fc34b01be223c07d8cbe81bf037c3b6876694ff) (q (ReplayFast.packedGroup 6 0x46e615891b8a3830f5c21a51bf877212d28dec18d031e07b28cad05704ea34d21adc35b055e46528ddc107231d0c6e15e831aa3731cbc3798238a36f0dc41bb8d0c8e4b181c39251b58e060c7a8d9ccef03d946c6198833316a146be1988bd4a35b22e443651ab8db61cea8bed17d1df11e1614783870f0942be36687088dc30e34857458b8dba1b842c551a98dc60b528d3c4950959469665883351665468e27a85d2a3430cb4651519f9fea1e0a8cec373070234da8cdc6cd0c3a1c2230cc7b10c3144be8978c6f06fa32628ccc03f06ca3c6a24cc67b0931465e15e8f1a83870de432f85550385465618c9193834e09028c8c35b058e08528c7c37d0dee433c0be4247857a0d9a121c24706ae090a8c6c2b11172462e3f382d4a30b456c1d05183a2fa4404686517d8de61bd46b7502b8d0e40aa14bc387052e3f328bdc6f303a545e61b5821aa2eb40ec10d51738c4211da8b8c1031cd9005600a809ca2db182c1ec8430a17f42fc8b64d43a2e214442858d42a2e32dbc2838b5ca17f417485f516da0ba339a8b5c3d7216b158485a516983760c82807d00f186209ec69a48ad820e040c5fc47f98ff222b22fdc5fb0e19459e2fd81f284bf06440c7825ea2bf02f48af51638efe1a8a0d9c1b304c1458634086850b5144ae8958260a2bf098448f81bb004d40ae8158476a2bb110404e515b85ca1cda0a3c6f5028d455e02084c0a2ab12842a2515387ae10c28a8c6370a960c2a8a6c093206d45260c6819305d1451e36d874e8b8b11cc238843f0b89281e5018a07004d13de2aa86f702fa13dc24a8107100d451621f8472a02b40548a28c78809307b40fa8049208902c60588366a28b09c41368c30a283192c39d42f387021f54179423986f23fd43cf8239097141b61c4906ca27b14dc262513b8ed60e827fec65f07023ff43c15139870244de32f8244a263181c354512f86f20e04686512d8dea125427a810d098944ae2fd8708a24f0adc43a512386fe0e04600506d8eca41b2835c091044a41ac013511f8a5e0c24257511d84020a1c114430b890609d41c0865f0615442e33e910aa23717fc0f8511785ca1cea88ac2250e75444e022804904b921f608e887ca2231bcc393464986f219222fbc5f70d1144362b287590eae19f4806510b8d06238a883c6f31ed544161ec847081d318fc07485a884cf1a1c13351018de2341a87fc3ef1bd543d615b8316a1e33fd40be50ef808e049a875c3d721bb15842364e118e16384286dc0a517a943561de8544a1a70e0443642df85be0d9a860c5f310321c2285fc32f16a108de1c283a08347068c11b501789ee405a85cc10305f142d642d84e4a15f1c0c3ad50ad8a6a1d0a855c6f31df119263798648847308e43a050a98c5a086a254c685004e02f425450a38aca1a0c0dc875b0bda07c2850c7dd17c9427e28b909b87ae10ba84cd01d0eed425e3168733042e065417450958dd60c7a849c38d20db19dc83650878eba04ba841c64b0e7142062b286771ce941fe1eb8470a0f7047c1ef84e885e70bcc1205079865a3bea82cd059192d41b62b2875884730d6c11c82f6817b02fc05e506b83da01240fa506798de02945e3505d866a0cb45a15059814a2ffa82bc27104fa325a829c1f706cd41465ba810d15f1413e5a18d07020a2f1a825c2bb0db1411e5108a250b5140f621d8e74a01b1c04806503781f2009a815d05f0a8a17e436984d90e194096157836505ee069c133502186ea0dc45e3501584e209dc6064cf1876633c2411c0531045403e13e827718ad403637d85a8a00f01fc21b4fff8a8611727fcc3db08e13fde33786730b513f5e0cf81f49f6b15842394e13840208a26d8c3811c251d2e1be874a859b173c1664c3785263f5a107c211041d14ae2958c369977151c6d8400987ea00223c1c3810f0531c62a78fb4958309c46384875871a2b023c5c07319751cc6286887489a300ec26842b58e621e2a075c16101d5062e0c582b49fbf15647ef417d86fa05f27f2c55d113d05ee021817a85fb173417e4e5385c2394a417c057105d3f8e39d864f0c82151424f85a89fc306cc8184fdf87061d0a78dc1af1e3505f62aa817c9fbb157c1c687569faf06c40f681eb0d56011413042f39fea1d143a0853505e612e27e8c273114d3f363b583a29f6b13c480b403f871600fa7cbc3770cbe09cc1e944cf84be098c04284ce846f08dc1744e759cea11ca77bc6530e71344e2818d129ceb3d5c028846c9caf0e3c33c875485fb089c0d242fb85fa0d5417d4e5381de0c32073d04d01cd391e1a581ea8f7716fc3dd4e358802029a3ddc02d0f75389e01685bf0335382600d90aa8f7741fc3dd819a9bd3172c22d83ca9a9b05ac0b489e29a931ae42e086549a8f0fa40324d458812029a6a0c3f1014d1f763e7880e85071f741414d3b880a029a678c3b108d932f61f780a6985330a46388a6904de2ae2638c26b04e629d2614ca63151209e453e48f38b8219542cb861691df23cc27888ee849f00dc1274b5b8b9243225acc3eb014d1f8e3f183d48fbb41343ee4b2d806a01aa58dc07d0c2a10c2583c1af068607ca31ec63d0c8e16a24f9c7f5101927263128544938f0b9c677491f840a098a48ec6450c7616a2471c6e50dce16a240bc54f0aa234ca30ec5990b1a1ba2302c3cb2186191439d45418526) (ReplayFast.packedGroup 6 0x1fc440850d58c2a483421890d50d7d483e1c28387022d48362b386150d7e435421b920b81f64492904c4f90a062fc2903ca6102d629224ffc5490a8e27fa6b2c4f90a06359215dc8e30e750ae615c82baa1ab191432583ca85770aec86a49f98a8a27e439d51ff831a47fa902c50d1a29480e03e80e2a3ff063c0f545cba24a10c42e583caa3f30f2c2174319871a1bec18c504f8a1e13e48274e9b856e3a6a74ece9d02f247de27c85031a4d47d61f38599077947ce21681e9085d47be026804f21e9476e1a49058a363140c2868abea35f031c0678df2a34b03ec82c46118c220f2a8cfc50f0a062bd248bc16b122d458e7898dc908063c02898c17702e22b9c1358ae8a1b7143405350cd8a062962833c50f20cd344e2868d12a10b140c5f350598ace42ec82c816b02ee294a833c5031699416651881711475415e2a18476a09f140c5b650018a1e1caa798c32d14713c462a784c09e130cbc54f470d8b4a166c3864ebd8aae04340b24ea788f644c267ac377200221b25adc5a50b261ba23ddc7bb1b49210e03c8cf49003458c45e46858dd6124c27641bd837a1a1413047bba33e1f2211bc23707123af43dd47cba1720ac48ef87f28f7708dc2b290650d0619f405888f5071242643ab4237846e0cfc1a587bb012e1cdc089c739012a044a3ddc0b115c62a645548a4506fa1bcc52e8fdf219a42e211bc23707490bfe0d78842846f02c4152829b051e2b8c54c8a73150e0db41c081f914ba057c2ac8237067e3cd4554423781620a945718a5d02be0a6c539828f150e07e41c08ae115320db4397823715520ac440288c10c910b4e15891de847f04740dd831c825f0d9c17f825c816302c4134823f025e3a9c82b40b1a34a42ec07d80b1234a3cc439b87390b921b6c11f8565203a04bc06191a116b61d5c3a9836f0cfa1a0c86d8e2f210a419c82c87cb209e16a41588369072e41bc405845f08761f9c7888f1f0caa0b4c400848304160f2c3dd8f08a1b7118c83788e0a09f436c63c4f31847e15941c687570eb21c0433e9027213120061fa83f307d63cc479388011e1122b6456904ea34b02c4753823e816302c411f80c3054204bc15640b18e6e1ce411f838907420a3c14d833f1ca602c28cec607014d441e0b68bb691c3475447085a881030114040508592ce02944ca505192d605b44f148ad915a4142031c01d057a018a81ac3e9229d403e8d891a49e7b007400b80c09c1b407484248e19c12008406047cb976e029463447b183da07ac03f86168a671b54161423f8f9632743e5823f11c2161c5be423f8f9632743e58c591ae609ec4708b7d01f6336c1b687390c5a1cdc36d803d1a1a3004158815f23c23cbc64c81f91b4a02940ad87c90f9a14cc3d287d50f62059411f82ed05a9327669b816d180123860b38c008f971f2c0b690350e6e1ce431680f711c23bdc150809121862ffc13e8f0912ce25ac5f98beb004e0ee42a580a7061601d45d28dd3017a031471748e1a06a1ce431687370db603ec3e5816d193a403c5c88bb7235e22ba3e5cc9d0f961cdc39c82a10b9240d407d8cb111c2339c37486f30d9a441c79e815501a23832897c0bf04c123863e58091193a277c4f1903501ee009c39c822705421e2a0dfc1bf06391f2e64e900f18621cdc39c88e10db61f2c673837d206a03ec658836d234222848f988b923dd1f2e39b87390b92327461888e1201e40d407d8cb106da44bc1c58bd507061ba415f836723e607dc697821b0f9621b2897cc31201e34d463c919d03f236943e48bd50faa029489b5035a176327681a8587206a3cbc81a834b206a00f489787390c5a1cdc07d9203074a09a464e861d215e441c60d91db18d1441e1949106993b309c6378ca3178e197c0fc836d1939476e0fc82750cbe0df490250e186da056a81ad20321c23bdc0c08739054218b41d191f706de0e148fa91ff090609d432f90350ab20f4a870d20323b609ec87051dba40636f439c862d0e6e1b6c903915b0e5e47dc87091f90702476c19f91f4a40f0e941d0826906de0e141c391f723ea197c39c82a10c5a43840fc92058c9222f43ec877f048a033435251db83f20ac41b6815b1b4a057c3e68af90f62476a901c72f21b200f4685837d069600f468583a5074209a41c38bff192e1ce415080fb02be18b462b8cd903f20db4158815aa32f04648cb5201a00205f28ffcbeb02ce2d9a8fec64923f7072439541c383f2070a8c7c10d231d47e65db8167166547de5d28167164547d65e38167168547ce2e485610dd2167c837843b0ca947c61b482d4a3df21b4683882117f117762ee85e30d4547b611282ac84733fd439790ad047147ae1f180588b7b16f40cd51e9813a431c48f51b99fea46e429a813ea3cf0ee47a051e58bf242128f1c851098547861bd83831a19477e0fc836d0bc942e61588327217147762c685cd009140d632f827517d619242419034a3b70c9c16a51d9803a03f2164c8190dd1085e81d85e50592085a8cac6872389415e82b919518f1475e2e786e8a3ab007c00c80c0a3a71bd427a8726a3a30c9c17c51cf8dc61d3a8e6c6071de1472e2b285a9201a1a0c3ad51c98dae128416151a1a392468465851c986620ca46734319857e0c628e3c2b105a5471614381af071640c28e1c4a30db1393e7278f1f018e37fa880c6f32201)))) (q (q (ReplayFast.packedGroup 6 0x23e434b885511fd05161fd807907620fcc1d783fb03d23cfc0f38f6d072a01ac1f4859b0b2615b40a2892b1236215430b43f9875e0ec477e8f6d0b26035c46f889b07490fce1d883af1ef20ebc03583f3246a1adc7bf86b11f021a2c1fd81e71dfe0e540f081d510723b54109867e872b01ac2bf83f307f2066c1d783b107f607a491281e7072a3bfa2bfc3af07f20ec41fd806b0336079c77e81e9072a3cfa1fcc3f900d60ffc20283ed07f60ec40f38f9e87f301ac1f683ff07620fe41ca8f0a87f301ac1ff840507da0fec1d88f9f03d23d2a0cdc3b1075e066c7b8840b1ed9066e1fc83f31ef901ae1fd83b1075e066c7bd81e703aa3c040358ed70afe3de43458f7b0d621adc7c691811f1515fe0cd83af246a3dea035c3af03363dec1f4859b0b26185c0cd83eb00d63ee41d78f7b07621adc7bc406b83360fec1d78f7b03aa0fac770804303d23b740f0883903ce3c041f4859b0b4a389c3da900300d615fc3f08fbb05d63ef491986770e113b767a183eb1ea1389e1098e269d67084c7df428393a20ee44eb419b87f60ec41d78f6f03363b740ea8f1283370ec41d78f6f07f6066c7a681e91e25066e7d583b1075e3dbc91c83fb03363c340f38f1283370c8c1d88eb3034e09a40f6819b01ae3e720cdc3b1075e3dbc2df802d1f621a2c35886b71f5e3eb411882130506066a7d5c3b1075e3dbc1f4859b0b263e7420086171f5548e61d883af1ede0fec0f08f139f5610047ce4f019e260fac780483987620ebc41c80049ef748e47bd83ef1f6d48e61fa83eb1f113e367dd83eb1f1937b607d89a29bc3158c2a243fb87f60ec41d792391bc237b41f58df2a4730ec41d7923907ee100c7b7523987620ebc7bd83f11f3948de2ae8544a46b0fa4919c59b0b26185a918c3b1075e3db42028f9f09de3de41f4859311350fee1fd83b1075e48c287fc40921fd48c69188ddd07e6377a918c3ff07da37aa1fdc40707f548be03d842e96370ec41d78b1aa45b15c480e522b919a12044ac4e238cee11b2332c55f20390fee1d883af081a0fec7b64303860619926e4c58d0b2e19526e1c3e90b8240ba6d4cda91c4603146e442e385c6370a2dcc5b9033548a624a81390e9d488e82c90bb148a2adc0b48a5ca3cb03748635005876247927dfc5e909a24014713419b8426066a7bccfbf1f523de41ff8fb08cff010c118806b0cfe0a027dfd2231f1e0fac7df5223879a0fcc911406580520192912cf4b07da3d02911cf8707da3ea269ecd3d158a11e45674d3d890e120469e4abd890a122c55e51f98eda1cda8ddc2b12375470e14d884ca32f1dfc434516384f20e5a8a4c76b210545161928396a2630cc467a43c78c820f1a896c38310d90c4e3b083129c871cbc0fc90d10f05131e1c18164876b1bc426342e39c8610241fe8efc801f0ed400786bb222d003e1da800f0d6e445a007c00f076a022c19d80e305c602e405d81ef244a411279ac55722593af61bd8ebc99e30d0c8cb42c18582470a119c681046531fe0148004899f097c26749a78ac231fa41fc555107d01a61be806891430db4450467386fa3cd2026c04d0f3515061c585408cdf0ddc4d345cb9d6245121dac00f012a0ed20d1c5c303450ed600785cb0d5a19cc33786b501c6118c23591ff07691cc61c0893e88cf135423345cb801e0aa400785cb0762038c05c80b523fe40da2e5c76b0b9603ec0078471017202d439886b70e6610d48a4825b206e488c67847318d7e025c39d85c308e202d405c80bb23f20f148ff903719e2158439880a722c644c448d922782d6253a912c59b0b3a40da911c5610e6237140534e019bc2100470052218a1e2b9a909d12105d1172e90980fb0ace1adc32585cb0a49487e0bb8906922f05c448b52138d7e03ec2b386150a49483e1b78366a4172ef40be8bd8a3b7189c5e251af8aa2154c2a78bfc9c9b3bfc6e383f11e1536b606980cd1b59372e2a8855314c116c66fe80c51c99003e6e5800f234a0a8c7eb800f1b964694151839f06c61adc2d850578d6211c26e5c00f0c9a445a416c56109c9003e07d800e8a7f14fc82b446780aa0f9a007c00f0d6a1ac43568dcb03ea0b9e173873a801f372c2338471001e416441686bb073e483c0f9482d854e1afa007c4670c2a20b421d800e905b11c48ae80151f6a20b2781c4411f69372e1a291da9b5346bc6e580d51b51375e6ea83ef1bad390e78183f11e1d080e7a283f11e9d03a62d4820301d1372e8d78e429b8b482c6f092131c01370e6e58dc307de371290ed15d08dd486e2a8886aa42b0d841744605803a0272233c4670d6a486c3588fd70c0927e60c692148c0b119c235866f0ce611a4231867b0d621ab479e91d5218e15144fc8605093e10c41d783c10b510ed62a283b50575486e23386ad222d48662b08cf0a42f10247bd4467a42e013c23391a505460d1490c86b703e548661518345073e0d8c2d8521788ce46947ab83450949482e9058f8907e23eaa90ac1910451484e1f78deca4170ff42048f6ea29b15242a38d1c991315242a38c889677102459d50d58a92151c564446788ce431c302d1410c9626e2007c6b7001e1172233c0fb0ace435435d84670e761b9c30a84350862147c875843b0795119e2b3920b21aa0f5c028846708c20ec435d8615086e18144fc80232299484637a8e8aa41b) (q (ReplayFast.packedGroup 6 0x13c42a783b3012e27fc01283b112e21cc42b788631fea078405d8470850708b41d980970b42164c47c80fb012a0a0a1d9c01b11bd0a0e32a893280d7006c0358a1513d901ae035801b004a0ecc4a7828321d61bc44ee42839fbe22ec3be85a5045a01ac03d801b07620ebc48d842f0bfe13bc4eb872301f61b8c4d1406b80d60a0c000406b803619944f689cd00d608b428a859a8507006c11685a513ae025c4e8854b050619944f689cd00d613bc2a884791cbe21941848ded0dc612d2332c6650ac64072332c01b139a01ac332851a918f212441b45a5803627c44f685a520e2282a2d2c01b118e282c2cdc01b13ba1cf4116859b0b4a03ec38389a316b6275c37886e3245a3f9a463c22d00361454505457d804a48621f6c48505961e0a116c01b0cfe08b4000401b9456006a0f0c9770f0624fa010c4f90add006e00d809b0041006e0f088cd0afa23fc010867f000200942d0859b0b260ec41d985a507da23a42a488c70036256447088d308ee3ed42b289050cbe23ba386c275070212ea0f0c67f000207840b7870d01f62d6c010809b0cfe000488a884d1292281a0eec38503b9353619c8fc6828b15443c1401b9e5e00842cd801b028925661c382892061252691589490c4e418c4ac4d3d9d9e08f479c4b1b804a0ec42384abd8596189a515c0950041283e3b0906483bb0ce40ee49fb8c4e261e8318e5e92b325dc4af85511cbd1c36640876106821c32499cb5b0e751d561c08e428e1b00941c487590e1a0fc61c48754825f02ec130402180420fc401285a10b36164c1d885a51e5e04ba485c383107d0fc633f80011216008604b8020825f238423840218cfe00841d98025076211b42b08987014d00861f88021025e0272358c6371b6104be358867f004a0ecc875812e8d63185415386b08e63256423f89708d6300943b586c087e30ebc1d8842f004a443c238428187ea103c6ee41e98806029a012c1e9004a0004916907083d3009487d8000804b1ac40f480250afa08b20f4c1e913fe009433d893307e2154432b8731117e1fec2b789fb09de0a02398cc230e621d124fdc56f014e13bc035428385062732499c6b1004a24cc4e0c4791636029a499c1e9004a15f44fb46b1804a15f446f43f187e2009458d802511f2281a1f8c02511f207a450789fb08f224cc01283b1075e27043588f871f520fc46ff4933804a23e4515893302d625da515c02511f201e450341e983d20092512c761074500960128a158aca4072505c8df00012666152902c88d70a6c7eb4025804a166c2d0868908d6025c4cc80010cff157480e446b812e078680e855d12160002088c11101bd009680e855d0ac20784012812f8b42164c04a86550e7619fc28f40258b361684344901d0aba000423580250b4a008404e820114161dc41c38289094a04bc1b3908f0585282e0c088de940f24140b7897693333cbc46f48ef8aa205bc61188ef0595237e4cc88de83c30784838800107620ebc217807d00fe242a0cdc28903350fb61f688ff0902282a48dc3b1075e10c21f6c47f07d908b6503822d1235281e0bb92269217231c48581751199231e0b7816b118d237e46f816f129d27de4e8817112b127c62b283b100360ecc010908908d9278e69e847f157927061d883af138208ec1f783fd87fa377a4e0c3b1075e3db487f8f9e935f1f1c434499982f205c446649878a3601aa4b5c75d21251c362b1870c92570ce41d048f987620ecc2b28e2290730294717467f81f62d6a2bec76b0e6e1ce432691490b26169401089f1013900064b589e30cfe20e42be800111f220e4058896b054e278a41cc96b13c61dac41c800112d6278c33f8a150b3600942d2802101f602743b089af16b6445451586e30e76213411089c10e120b0c379832906ce0e647b44839944a25ac4f1867f01f6026c4d78b5b130e0db480e87610e761534515862d0f763cbc4cc467f9256000441c88f8800319fc4b589e30ed628943b080250036008404b80951c4e281c4c3863700020a944b58b8913c50006515859b0b4a270438486f3000119fe4b589e30b26169476b87370cfe27c61558589074925ae4f889af072625ac6a680fb12551ee604b80950f7127c61c989f120a223e24f8c3310b42164c012801b0042025404b8987140e27dc512865504f218dc4f8873a93ef0b142c98095034a2c6c15489f700d63c040ab815916b607d439b86b70e753c06495816912d53b8639b86bb0e753b7637190188aff1ce4841864d0139080e2bf82031bb53b5e058873911f2389e2d08593012e025432a4e138ec208da6ebc76b08ad21563268e129073059c4b547df854a1f6e1a283a48f73195439c467f804216fe8a4876b08ae02722bfcdd707fa102479f43fb810607c21fcc77101610fce15b8339070a0c5a1f6c48b11d10e56432856e8597418c2b7428187620ebc91741e987660ebc3ed41e180d6029a0cdc387211505168e1904480d701ac1d8814503360fb420283ff1f3d051603583fb07620ebc0a283ed07fe07840f48839244a16fc0168281059606747d282c516b50a061f483fb00d60e540a283ed07fe078441c83b103ce3c2c1d781d51db6166c2c987b90fbe185c7bc92310d161adc7d18fa10462084c140414587620ebc1f98f6d072a01ac1fd83e903d2079c77e814507f215b406b8f7511be) (ReplayFast.packedGroup 6 0x154438647738186007c3b9890d8e361da450347738ee624341c990e4928b144c8384941a22a0ab2486c77301f625043b9899b11fe243481383930722168c2ce8689066205b44b6893b12e6256c32f86e306863d9a486d02707161dcc07d8941121a05b44ad494182da2502486c77301f624342d3899b11fe1674384873b0c5a1b8c0b6896d128a25cc13e86f31e7622bc88a89348ee7409c2ce85a713021da43b6875f13d2263c07d899b1342274c371898b071626344db870906521dcc7b4498b9296030c2d1859d13224754344898b014a39624c7c9810eda43924c0c7371336263c87290270186168c2ce801f070e0e24150898123aa1a247f2809c931f1cdc011898f074a20742b9498f931e1cda4cdc5950b4e3faa4c7c5950b4e3fac872498d831e064c37586f30de226dc4ec812107160c824c5c9e51322197c4f449818ed2282a4bcc979129623240bc896692f325e40b8816f11b525e64ef816d11e924464008c22921f0cd41968910921b0cc4196899c8f6311ec053476386762702211c55f0ec5106e27f86f50e4d0d7e11e82351d990bb62a88744822b1cbc0fc865f05e5030608a834523fe045465290270326063417483870712168c2ce85950032007c44786890c2e2d6c21180c108e104561af9027070e0e141c4836f05da24d44a08973128a24ec0fc82b106da1ec4483832708361bcc08a87cb8e5e3fd43cf84b905ee14d44ff441b870a2514193838912e61cbc158836f0b3a169c38486f31b1a04ea176d027070e0e141c4818f0032007c20d898b138a266c3e58b1b069626ac0608901014a09b470c8e1d05da052c70747cb804603f220dc35f204e0e1c3d887cb083625e23e5c7b11302008c81383850032049c1c3801f01820e241b7859d0b4e1c243e588d702ce24423e5c18f0f960294487826d02ce2432487ce191c5a0bd470747cb8e5e057c46a88cf11861bcc3e547b18b3a16540c7818d0696223c3d8441b870a0e1c4c7898d05620dbc4878103064e26c43f9841a93630e141c3898f064e0ac41b6918a930316542d389809357019c81383991455260637489ab0e7525ee158875486bf0d7c4bd86e313010d7e36d873b0b4e409c1c483850b3a1c24316835e9357168c2ca8737012e1dac32a435f8db61cdc1c48385070e1b6c8fc89ab06de168c2ce818f0ed60e6483089b1136a2714516897313360db4158832904de057c2a981f91df23b2477a8d8506be08f417a87ab02c926c639785511362270c4ce8945131e09bc3c1836d02be07e410b88b8936315440c686f30c4e22f43ec89b1065236444de49b1831e26344d881f904de34f489b49bd8de60db419486731df2083475149ab944e259c4de899519e626aa687c55906da0ac40af875499e70db40af855903f219ca652c34523792d6e2ce8083068a01f48ff4b1b831e06347234a2b80f247fa4f6c6f713d9285636d82d49417007c38d8a07a10602724ffc2310e8d2156146885493ef1dc439c49f1870a409a4f6c2b123a1277631d873893af198482d49d18dfe1d4a4e6c38b04020d9c15e8091004d19e633c875a938306bc7e349a395c61bcc55449778ac20f5c87c4971821a0ca437a837b201524fe2268537095924165e4893f1a1624140b88ce892c7141c1dc854b096924fe49f8bc892bf0da4898493f927e2aac482816d19d1256613588a6927f24fc5a2890519d205a45e449498a960ee4229493f9a0624fc4138d0e927f24fc29e8d08927f025c67e854b120a33a41bb80fb194a24e6371883e920b24e44ac8bc912be343c1c1893f1a062524555809719fa152c48289c30a0603ec00180f7194a0694371806d107e342408f89631cbe219418484b5077218ac28b8cf292c711e484f8cf292bf1d8449c4949927225244acc76d1a1525260b78bc8927f2d145e4893f1291253e1c3828f1fe524fe3b68939979224fc5a2816b127124fe1a5893e929305ac685493f874a0a945558bc902de24e23abc8e10ead24e687d8d0a92671b8c257491d8dfe1be41d8491b87ae20b2421c0bb10851d4e2b18752920b154c68585571a12241429e8b44920b154c68585591a1e2efc0b48ce891ff1d7c39b47598abe1d5c470875891f31a0c33e83b091df17b436a83b091d302c447a408580ea009a000c0850001238e022913291c317cc39c861f076517d630f85f5076116c66d685b091bf12542a784c291a7159421f867d08e5000e6f490bc8003000400140e9800203a215dc00105752336000903690b300048e5478d8002457a3bbc00122c11cc6000910a8b8b00042e2472180023fda33fc00120d51996000910c817b000405e44a9800212a2330c0012019133e00084ce8c7f00043c6463d800218fa2d4c0011fc51696000891c8b43000431e459b8002238a046c0010119164e00087208afb000485243b380021dda1d8c0010b51009e0008026875f08948f240658532098201ac03500c90a0e20780a6845b17b438341e18b1a1c1a047c001011e009a0d2c00110b101ae6f491d70e75000633f8000804b1bc4337401b8a2e10ba000c00100d605c400d857d12c5006e0f0806b000205c41418977003608b41d9809713ee05e42c980fb012a24e40d28b1b0176036c06e893f138201ac135802507620ebc0028e4d1e323bfc7858dc7005a198484841e1800201ac0b8828312be))) (q (ReplayFast.packedGroup 6 0x227249bc937104e25d249bc9a1119609f4145895308f60e9c1d486071356104c3f4860708f622744558ea70d4e18b431b865f0e7624dc49e86db0e461cb43798331128e06b44a149ab8a0e25724d0c28b12a611ec1d38095126e18dc13c844f1d4e1fbc44e499d8c6e3692294c38f0c790a2e1458827128a14a44ba8961133613d44ae499b86ee263e1d683a9131d2656378915710d9263e378886d0aaa455a4bcc271114d259e34691ac922f245c42984c29277214c18484ac85170f3c294894c80330a2c00c4925817a3f92294c52920e123c64b3890e8a5313bc28985190a52144c277893b061223c40b4892512f2263c5df8169074e0eb447f86db095626462a581671295263e1d389eb23f2260e36d84b092f3155c4898967a07222ec896494b939e025c46e49258a2624ec18488f109de155c4898169207222ec4ea8bbf225a2862478ca1111e2249249dc51309de214c49d852712262844478c54b1402025c0b388f09277144c49d85590aae209c50f493b90a613bc0af83ad0756244c5088925108a1b1c3978a1f177e05a44ed4935871a18f2492c4ef074e0eb42564913875a0ea408284c28a530eb41d489251246155c294885309823cd437586f1122624c43af8fdc8a53057c1d383090a52152c4908097118a05b42588919124f1b6c8fc4529875a0c241d3891709561cbc36d88ff126112c6258852909692476326875d0e71245e1d583ad0d19243e29485270de2130247cc64102212266353889918452386196832f06522caa46dcbbd153e05bc67348d5a42a43d2466c0f70349230e143803e90b30dac8b147b98aa2154c5fb42f59dce0bd4746477786c240a23acc095012e372439c47578aba094a398c61f22e506a6117803b035102362e486210221006600c808c8e4300643ab46b98032236a000c019000119fe00c89d6810b006404245f5803217d2332c01911f1198600c891c8c7f0064470463d80321d622e2c0191399069600c81a4811f006404740e9803203a215dc019057516fe00c8e0c8b6f006446645a9803240122d3c01910b1169600c87768b47006439845a1803217122cec0190e41166e00c867e8b2b006433240bd803202f22c9c0190cc1162600c90988767006431e43b1803216a2166c0190b49099e00c85a083b300642cd41918032164a0c7c0190c7d063600c82cc826300641d9411180320ec2013c019004d03062db8736803f0e047fd40198032044400f80c10261044600c801f01821da40884131a1f60446088894a803300643dc401f803223542ca818f0b4e063400f80fb0dd21cec39b91410d6e027403c81ee8183006446a80c0824f1af435c87388223260c4b3894b122e05a449340df83f244e2011c0df02223f242048dfe8033006413385be8033006404b81d88033076415281d901ba1624813874d0b3a168c40a897903b2099c093873b026206443af802304d2063c0c688c303e211c4041841f003205744a58935121e24ec1b588a7101640ec5f28983144218dc5014983922e487a4a5c94b122e277a0c8c0bb03211626133812700461cec2ce85a3204e20540ec8595031e169c0c6877120e203742c4847103e2107c0414131853a0762093c1d90b46165414e8654804703840ec40198032008c0938130927724ec0b88994926b24d40b8898284cf0aa40ec4191831e06441c7826692f30e3481344019e923d842008f5483b3076430481d9054e25e24c6c1a12239262e0d8912e93031bc443684ff23f525ce02b831c84bb167c32a408d8716080412e81bb048e02321dac5550769097e1c5825e91bf13c446f496d880243fa480c32723750bfe1c582fe91df1d744ee4193832623ba33cc38f0cf123ee1c28d4c898f1564263421786da085a47ac32923190d6e1aa835a85e71cbc179478d86c240920e1c36d0385097e12f878c8b8b15842e240e98e4203a217fc29105fd21661c6885891d717048ee4147865e051a474c351232112a62ce84a8834717040d148e586f642e2332c38d0cc9236e2b1875787121d5a36cc2bf0db11d5e3b08757141d235e3ae90828eb31d7c3ac48d591d21ee2093c561024d23461c78366824f006401183d721d6150c27684e30a2e049a467c51920e11ee60ec85a30b2a1ee2464c2b1231d1ee604a80970caa1ee4461c73b0b2a169c88b86e88f7316742ca91bd23fe01f430b45bf83b2168c2ca87b883b316fc47d85a30b3a169c81388db13e20e241c388d712022344344865f118623d43b6870903b1230e2df88c9119e05ac46148cf8b7e409c1c388d1071224040a288bf0ff622e446485590e5e057c4f888d706de03ec47588d50562477c467809b11ca250623f8e5e91b725e42df88c911b6409c47d8019004625043af88ff071e0e3439c899b11a247b446b8127118609cc8b849418b7e236c464902706de24042ac8169118603ec4cd88d511d61b8c4a088d10716235c379890720661d0a4a0c5bf1202236c47d85a30b3a08ac139865f0d12250479b477386520b522dfc5bf0ee6030c4bc42398de608e2483c325056247c2474c64d13f116fe061801f0b7e1dcc81388e9070e0e241b785950b4e05bc0ba8973127625b448385510cbe122c13a80fb07a618b4374873a91d3030c1c391d50b4616741c486890b2a169c4ca896711d2411c51380a5073609d432f8e2892b7) (q (ReplayFast.packedGroup 6 0x2862390c93711ba1ae4390893102d625d2390c6b9074e25d450c815f0aa605bc1ac8903012e1c8446648dd926e23740bc817102ee232c04b89751212255c466895d083211fc4b786770509237649b88dd129b05ac4a648dd874e0eb41d5891913aa03dc256894d108a057c2a9816f0d8e237404b81a50e43000c08f87211afd251e22f84ec926f0a2c50f87fd13b605c44b048fd87121d9448b48c7813e25da430c11302f2218220cc549074e0eac4a3844c8517044c14588c7083223dc46c8113140a24dc47e89e0926f044c1d383ab1426239c42589370f8e120c2298a230c5a263a47ec11310c1239e08983a7075a12b4509441988320a2c46388fd135e239a47ec4190516231c473854f074e0eac2408549084d239e47388fd126e23b247ec47f11fa26cc55088dc936705c446549af82de255a4bfc6c71066114a4a9c119023a0692463c4190516231c00188d912262574466806d074e0eb41d584ad10961f1c4ab893708a611fc23c862d12de254c05c873907b625f682b843091b3044c49d8a130a962812463c419051625f446c828b0832231c49d83a7075627f400188cd12fe20cc226845308fe18b450b898f8ed61ce24bfc55702be0eb41d483ab10a21b1c39084c292fb231c49d855702be0e9c1d683a90006233425683590e42478c42248d98516106446388d91277151c2a489fc91b3106414588c711b221141d383ad095a05c44ea48d98aae057c1d683a90756214436384c3119a000c390c3a707521c82463c55702be044c1d383ad07520eac5098a050006152c46684ad108a214436384c30e43365c0b180511af50a2e04b841905161c821acc3a7075a0eac2a381388517452407d83590a9e0e4c22183a7075a0ea414588c70a8e12b4422830910a221947888e5f0dea23640b7885291b3240c46c890f86823202463c8ed02de2572145c28b118e151c4ae435982260e9c1d488f70162284c4d6876114521b8c48783588e43044c39089e10226237e47b886182da25a2390c72111ba21844ea48c7875223c414548618a8e21841ac89ea90c3151c2a783a7075a0ea446b89e7091615bc431886510d22144184877f1e2212ac36d873b204618b44be827b0e221aa2390c17102f2232a20cc419022624a4390854712451c861458931022624a42b28721123205c448444278ade26bc22644198832109c0b5895c90531bc4414485392ae253404b91491196122c4b747fd8aca1c82213c4190226284a20cc11310a610644b4441d918e114a20cc97f096e044c1d383a90ffa10646cc8d950a3a108420e8d74883325fc3fe84b702260ea420c851d1b3a218420e8d78883325fc3fe83a9083210762a383a7075a0ea409a893b11bd106620c8d9d084e35da20cc419083a35e23fec5470ff9260e187856e92ff214c08983a7075625a44ba817502ee151c465894d012e255c4a3844d022625a423f906d12dd251e1d383ad128d245e15583a29227044c4b4485382d2155c48988530612245c08983a702d628a44f0876113061cda48bc10502be044c48b816b02ce152c47b8097140924de1d383ad075625fa487c4b1108a21444874113a1f61db4089435989ea0a2e3fe8359131d044e089894d0226209c4f58383051520a61998726851720a44ed828b126e272a4d4c8bb1fbd264e30387228ffb1cbc1d683a90756155437887fc922f1cbc2aa89169323156c18a497f8a96252e2268947918e12b2414c3cf0ab615e441481130516272c3b489e708f612244a54829a1fa1454089891913aa0a2c4e584ef074e0eb41d483ab129a057c87d875f0c1227ac4f3872f0ab2181c209882913221b1a3f4c7e91155250e3b68576922f0eb41d48916906347d42a24113822626cc4a1894710620254473848904fa27f430383a70752141c209882b0f7a0c2444b84b113561aa2418c1131366209c5068943128e0ddc49b8a010c0e0e9c1d6897f1062022c838853d09de27f4490833510b22024405880d1fea0c243be84ad09621cac29386e30dd61bcc3c189a91376264c2db81af0676049418e483192fe0ddc30383a7075a0ea4473848913fa141c2098829105620c47fa8309102612b425888590a4e1c4c3a149b38516250c4a386070d160e9c04d855d20e210ec2a2809701e2024c01389b30a420ef40ac85910b3241bc36991290c2e3d147c987131f2926ce3458393134e002c05f82ad136609f461449b3874e0ea478791651df9262690684b09287250c4d889b31312285a4d9c335066224bc07d89b29313251c2838943013626c44c4809711fa09dc1b58827145e0ddc1d38173072e24bc40580fb061226cc4dac6e3096126c63b490829287044c3048a08926f13f44c7444b8a0e029a089d071126e112c0898609145d044e4a1844b08860a2c29080fb1362461c47e88ff0ebe044a4d8d187089605b44b7499b8cc240fa49bc937128714542258943125e05a44b749438ab643da49bc4ef0896266c3048a1c8e6b156436345cf8b9e1cd209cc1390959112e49b844b1286152c0b49071124613bc28a899b1421250e49b815f0896156439783a7075a0eac3638833128611324d0c7bd106d112e4a38943074e0eb41d483ab13422864303854b0a0e104c41587a10612112c25589ab8c5a46aa4d0c28b074e23fc3af91211f0d251e14580a692870a2c3d8493d8fd2) (ReplayFast.packedGroup 6 0x25be2c485f9218e027404484769117065c0cc888a92d318dc22849618a1624ca4aec6370435255e32886430221251e69986f319c924ee4a3893a929b2e8c13a8bfa8bf716d436a85fa928f09dc13d8d30927730bc13e8c52925f24bc63b827d192924be13882751a6124a60fc865f014a007a492c6371d4d248e28c857489671b6c2594921865a3f4248cc8cf1a2923de01c88f7123205b45fc491991ee05e401c49098aa227ea481c5ff069607c247bc0391a5e05bc5e948ed88760c7c2b288d99d8e1512445c0130ef5076e0ed8bfc8ef3199c445877890ff0f044aa458b86ee0dd45fe41138226162a3bcc1130ef11dee089877a8c5f044c3174871822621c2009c11300251dd6089877490c320bc13044ab8c0e1caa235c29b17110eb61db84aa87530d14235433796ea059c5fc431182de05d457b41db8de62f1201cc1db04d2296c1888337156a05c41ba8adb01f62a5c56980f706d20cc437183a90e36063c150821f15ba1d7c1cb8adf1012202c2ac8ff50fce1d144358c61120e195c3758a85154e08fc05e803887530c4452d8337156a2b4c07d8a970dc60cc41b480f702e22b6c1ba81db04d229c41d48add055a14a4457839715be18dc404855915963fd43a2865712490ea61888a5b066e2ad456980fb152e1b8c198817115b6076c13487690e7218b4457433783b60a6c538833715b61db41d4433794e2296c0ed8553066e2b741d4876107362b7c1478a71062203ec54b836d14b6057c54287bb0eaa18b41578fed07573aac1b343a9866e2b7418880fb152e2b4c371836d03b600f439c8aa70c5a0ac419482d50fd60a3c3e78da515090cde15381da8623296c521816902d62ad456d8bbf15be1db419b8311154d0cde3b68db283b7296c1d68add066e0eac54b81db156a0ea4198886115be1d7c3ce852902b221fc542486183b62ad456983ab152e1b8c4308aa70de6241c8198fde90c30cdc0ed8ab515a60eac54b86e306620dd41d68add06d2218445c88c10fce204c16d8859032a29c43c5818e90c30cdc07b83ad15ba31846118a850cae097a1d6c60907510eae07d833783b62ad4521816914b5076e1d481db07521db41d2834b07521db419b8385154e2b7c52d8a43062304ac081870b062104fe47a813e87532b6c1d583a907120e7c1a583ad15b51cd61c48a2487532b6c1d58adb07522a1479783ad948605ac52d43a995b60ea41d5cab502e2296a1d4cadb15be0ea456e8145117e1fec2a883ab14e2026c565847f1cbe2b4a1d5cadb15be0ea456e814511721f9c2a8826f07562a5c1b687bb0c5a1cec36d8b8920362a9a1d5cadf15b61f0c07d8aa70e16147c70b86f31e490ea656d83a91bae29c21d4c55103f20ea454b836d1f9a0e1452d8aa702be19ca1d4c76b0fb50e9e3ae87368517127c82541398b1215143108738825b0f5c21d90dc82270a2c089812d145204e450984f51436158c28389f50a1624a427786b901f6278407b886111ee01ec0d2811f07be0e9c27286d309d104b6089828b12d204e4509850b09ea24a450d80fb075203dc4d688df0dc6236409643a98516044c09c8a130a0e27d427a8a1b0a1624a44b483830ab213bc07d80f7135a1b8c09688d901361d24465898507be05741b684e906461bac3a188b90fce0e9c16a86fd056226fa1d3c1130516284c4d686e30272141c4fa84ef074e0ea403584331eee214c374412d874e0eb4096815f075a0eac39787348e4333c40398026884f407c4834419843a3ed2145c139051605bc390428b827213bc14584191206109c28188ed0cd22332481c5031205237e08f8748919701d43a4c093004d18fe3a4863e918b198421988538b86170439d47218a062572213c50313a9106627c850314210a2e287828a86b307e400f428b8272140c491413985161c8409c83590aa21cbc1d383ad0756109c0af816b02de231404b89210a921064363876b106624bc23f844c884f154439783a7075624240ba88cb012e255c2a484190ed625bc23f842688330e9c1d683ab0e6e1ce4861862d1b3625fa1acc28b027210641ac425ba242096c39d441982e205dc4844359851604e44a689188517237c39081390aa21cbc145841914220d640af89608833154449d8419074e0eb44ae8547095a0c24432856f0902214a49dc5510e5e0eb41d5815f070605bc1ac88ed012e24ec466868d11721d14489c6570509237e3908139051605e40b889610833154439783a71196025c4ae800312ae0d646cc841908f2107628b80a682731c840898913125204e44f088df02260e9c1d683ab01f6107404a8097119a26b45098a23140a2364256884b109e1f1c3c084530c5a1cec36d8cef120e26fc498c2a90f1504e63908113122624a44b4855902be284c39783a701f626b409c914914461b8c25888451fea3184797899692271cbc089896902be15640b388f7012e04e2473c8e50fea26a209cc113074e0eb41d58a1311b204e220ec11314260e9c1d683ab012a261404b8a0511b212b431b841c8e430a2c0898721143628a448981130d722784498816d02d223dc494809701f6284c46c89ad11ce1b8c4278781120e47c44df82af068621d249bc703128e1b82498c11306460cb41988335137e26b4893892891bb1d7439c863b0c8a266a390c9370e42151c46e89d5120705c44ae48dd8d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e6a034c2a31e5e0cdc15180e90402159c034817115662aec07d88550c9a2a3c0ca873b0dc6174437486d106ce0e2c46d862705620ca445c87e705ad01a619b82a301d2294c52c8a6101f6115c42a80f70122293c0ca802706d21b8c034811f14a201cc1a18540876711e483443379bae05bc0bc82a301d2080404d856717a22f3c2a384810a06095c5ec856f10c63fd407d88550c9a189c39d88db0ba20e2c82a86e881d3158c33c86f90dfe0ecc4c680e8860f046c01342a385460c1c342809b083a0cdc2dd881108fe20b652f816b148d204604d841d0a9216cc6e59207105a05ac5238145102222fa416ca5f1462051428782ca90231fec72f8a408d0b29340b58a348b77375c19b441d947e05ac52b43df946e05ac527430781f60cdc151809b060e154c6eb800301ee0244013811f12820f7c5418a8114f21b8c72f8865061210721efc09b066e375c00180f70122009c4a0811f0b660a8c183855321aa0f7c56b881115b10f7e19b80f70122009c08f85b31bae0a8c1838553013643543428ad1153a16ec28186e310ca0c2465d84b509260ee4053851707be20b2342c09b066e375c00180f70122009c4a082a3060e154c3428919153525064f18517010a24261ef842e8d0b0cdc07b8091004e047c6eb82a3060e154c04d86e31cbe218c4328ff506123184567841d87c610722ddcad112822b921f8c6270de60ca40e943078136435452c8a57149a140c6eb85b314be372c1838a6085470cdc04d856702ea05bc1f880fb15d22bcc57a8481233e0a8c86c85b315fa1a144d5895a85470a8c2dd87c315fa242457643f182de05d419b809b0ace0fc45748af30902375c2d990d915fa15440a288bf0ff6397c57a43f182de0cdc04d8dd70b6602441f88b9f17de2f9c5f68551127724ec0a243f181ee009c08f816f090215241f88bf717ea1ee45d08811828a22fc3fd856f09de18aa1f8c48101ee009c08f816f07e220445dd8b970aa224664c38144902303dc408802687a3145c1e848118a92120408f86e307c6107442583090f8e219472f8531089a0ee405385170c5510762818549197612d424983b9083a20b2342c5490aa20c2c0a282d9117d0fc62408c03174e2ee41c0856107e10f46013808513dd0cde82c80fb01361a1486a891902e2296452b8a4d149e0da428183310dc60cdc48e8a5f08fe3f44405881106120f4219bd0590d0a24640b88a590a0629341b98a4f0136295c6e58a610cde1bac3798a51024203dc04880270ac20f8c19b84e908f2145c52a4919a0b2026c34290d515622acc5478a530aa6140c371800301ee0244013811f1232158c48e8ab908fe397c4328309096212bc1dc8493155e24be28b83df09c9246608f8a7d06fe2ac455d856107c60cdc23c8aaf0a2e021484d4685a0b203ec0bc816f20b21a145ec856301362f3c2a4848117a2159c5d6800301ee0244013811f0a061b8c1f1891906460ca446d870304c9246648c84e509d2124c37584af0e3f1c7c3934919979e145c0ac91e717991a160b7809b02f22f3c2408bd117360e042b080fb175a03dc0488027023e0fc61f183378aa2397c371886310ca3fd418487430d0a32ea183c14508fe0b2a125c6f3219e189a0c0c477066e2a844978477066e00e487d87370e72172407d86e90d9a00f472980b1030224641c383a30182092c1f8830692333adc1b38389128d060601e80fb0b66060448c492f88ee0cdc797833708ee25341a0838501f624bc2cc876b0ec21db407b8039135a1d240138087011241541b383bd055e15142a689af02be05bc6b68cd3192631446b7836d0ea926be5fd8bfd171e2e8c5f8915117d126b6039811d036a0c5c18e81f1045b0afc116494d925e11dc3b587610eda0cdc07d80391e5e251a12ec09d010e0d9c030ce5300c21cec2c8825c928f0c1c6b68cd319262fe46288d6f1a1e341a183d1af02de2fec1838bf11277122c4c3492f88ee0cdc8e18477066e1dac3b0876d01f600e479789198e160d2c14d891902de35b46698c931a0e0ca413a917c92331c2c4a68bc503b62ed41948ef8866f11dc48c876b00720c4487d8336923311dc01c891921f60c4405849198eda0c4419b48f78b26395a418c01701f90c1e8ed8bfc803b007407783068b3333bc17e873a88ef23dc304891911ee00e449d847702da05cc5fd8b8f15ee03ec5da8bf10dc60cc445786370b322fa223bc039123224ec47b8d3117a6059c5a780fb195e349c37188271a6611dc2ccc0f70aba233c87d843b0a8a029c12d8955077a1224303864f0e66166430b8fc488ef00e447b891917a6059c5a78559070603dc61790c7013a005468f8089090618dc1e986570aba233c4188476923323dc01c871b123205b40b98bfb15ee09f407d8bb517e20da4198892f0b160e5c406877d119e029c3038996925f1d7c3ce82a102b23bea48cc09b11ee1c6c01c8d3117a6347c0b38b4f01f632bc693892f0dc62464699855907060ee428384b1108a3fd43a2874318c2195c4a391c518ed24be5e98167169e03ec657871b1a621d7c47f81910f3a14a415087390c3a339428c8159125e172430b8329239a029a4d4c6e503b216748b6910f2209266e22085b6932f141c4c7c6e30e5912ce259873a910b195c37581bb110926162ff843692ff18dc5f24975a07623a2009c0130f89) (ReplayFast.packedGroup 6 0x2b4e287850316152b2e1538b889583143c5004a5b8a1e2bf2282ca0917310d7e28685048463296c1af8e210462386a55ec06f01c52ad61528ff2955f2e741dc8ba0954f2d841dc8b728b131dac2c44a97a2ba3ed2542c50f15d129c60b58ba894b73c64772822f1c91290e287850d1d85289623f8481148d28062818b1e8d9f2fb42428bda85b31b3c16c817713c305c457945098a122892125c37d0495257613d895c85b3110c16c49d39402030c4e945f5903217d24dac69d13c1037e13780de91bf142c4da411b8236237a516c385214d27b61be89ec91870804461476387161d8a3e5c3810f9508e61bc82388b37089c2cd49ed820e27b220dc32f08351f4e326873a8dc32d5c2428b688adb0dcc1ba8b9e85b31f4c367817702e215b42b4856720b22ba4370809506e62bd457e8ae706d6286c0fc826b15da048c45c88bf2076086c31691ab05b128ae1b9837706ea2ea250bc50316e126a60348a6c92fb1d744778a2e8d9f1f4c36780a708f2285a367ca2d20b228ac2b3897d0b130f5c2b087370e7226a430e84c9059a38ac2c486ce92fb0f5c0018561011625f405c800101b616dc0d2843109421adc429895b21921cea4bec3d7000601f44be49a98e7218ec32284570e6e000c4d44a2f83b21cda516ca290fa528ae3e988dd1453289c0b58bcf08fe2f5a513cb4b08fe2d4a512c3b91369288e356873a944315242a38b62943f09ac588413d8ee21ce439b85c90caa167c311813c943318dc50c4a1d8c0e0ee420b47d38fa605dc0b8905915e61524574809515ce1b8457e855106e6159c50d8aed024622fc3fd919f0add286e19686271fe22562370cae90dc22bb404a8ae704d607e41b58af313a20cb43ae895915f6202c31b917492b30dac4ac4a1190263f423e9c7d320b2159c370825720ce286c0b58b9b179e2f642a483811421286e83386e104ae159c5a58b1915de2d542a4837f142315bc502c86310233fd4091c5610e8a1d0c32b86eb050a069409184a11022139a370c0950ac20e34370883d80c63ac474d80fc8fa7284482c8a0502d602545cd8bcf17b2022c5c3850f0a9227443ae8bd70c6e09bc50d856f0a62114441e87a10fa622546d286a506da195c5d682850b6d286e43288690f421dfc22886a51d4e10e432b90eb17992816508905916962c645aa854915de02542a98b0513a21d745a9863704de281443288690f421dfc22886a51d4e10e432b90eb1691274604580950e721cdc2e489d10caa10fc33e84c90b6e02e464349d1a07e1be44e84a1984de1a92508ca110a92285e5a58a1382d62f3a508ca11140f281c59c4a1182d628365de8a0b8a1e28262a88abc940f154431388bf0ff62816833856e94071bcc59c4a01940231ec13d8c04940309d41368c3293ff0cb458b49d384fa2b0413b8c0e88c3158439d88530132150c23089d309d902662b0809893fb005482145f58e1e17d24fdc9d91bc124ae1c2892a906320c482249f990a6185a4fac3d70ac241fc4eec85b13b927c6572847f15a127be88c817a92af255c39c47098e1213a24abc0c112ad17a630f85eb0d561a221eac5e907a9272e1c2905481ab393c4e580d5019e36ba2e2c3410639066e0cd81bb0b890f761ee85ed09d127ae2b186e08e0b0f5c38289cc926f0f5c42d89770ac224da384c49f0e111b6624f86d88dfb045c37e493788e2000c4ee85eb08611c162b0847108de216c27689370e0a27724e6c56108e2216c89f84ec879710bc21a861307951bf64e685ef03e51b6637e86d893d31d8434449cd83e627340f545c783e607ac2e3889a93cf158423889c91c5613b42f990b693cb3c5c4f08fc10d2a3f2a4f0c6910d363f0a4efc11721ae13a24eec9c90d11276e79e80fc93b347241b349d191de198408886710ea5104628b891a880b10442028dde8d071a0c4e849d799c633841dc8cde8cd7158c33549d5a2aa02f2129c59d07c2094a4e9c5ed215d273e2f784e89283127c39b89410e7127362e3861693973c7c71780c91ba514165ee850515e1271657d850517e91b3e36784ec91a3080446849c39e6228ea4e0c3351e1126fe08f811b128d24de2b189368c87190c4dec4c90e75238647089b2936f09f41388ba691c323844db49bb824a048c01349b7866a0cc459449b391c22ce41998c9a935f122c2408d22935b140c2878a4087fb1c1437e8e08847708ec4b683fd1ed925f64be87708b431284160895b0a8a13b422f85a09357214c088498792ae1cea4adc42b09d9253624f84e2860f047c18349478122009a4a0c6510dd124be33d91c49233140c2878b72902344942764685894203f233cc7370e7619343b845bb8a062f4219bc5470a922f9a16bc51720f50a8e8608ef481d306c405e819a80d30a8c0349059094a0e1c100836701de423c07e406985463cbc19b8069013616ec0b8855315722acc558847f1cbe219407d830901ee024454780270dc60b5c0748563157516ee19b80690546080404d8a5314ae297c52c847f01f603dc0488a4f004e0cc437180e914c2158c1c782d706ce213c157878123e10cde1518f2f066d15061f184e8866f05bc0bc80690546080404d8bd717a22f3c24580fb175a1b8c0748bd9071e0d9c18f91b51c150b5e08f85030a8e32ec25a8493077224bc05340e98a8e159c39e85510ee2397c39c88650c5a)) (q (ReplayFast.packedGroup 6 0x5f422f41db97fa143c56e8bc503b6189c19788bb0efa1c9c36d876b0e6d04ee33180650cea04ea500c01d0c7626f24f0c16b21a62e6a4d6c0b914e124660b58bd888bf434c5cc40198032117c48c89e1169524660bb845f0032284a365c4851a21117e00c845f0839128605d920286bf074407142bb86d60da45324211865e0db415891a8827728bc35682ba8033246482c8919094200641af86cb04222bec577813b012a2b9c31b827914021a1c367882515e21b8644e8ea68933195c4f5435f827619ac00cc4a104222464577854902762bf42a8837709322bec23f809515ce18dc13c83d30cae1b3c09d856706be00644d6449995fa467c24c854914121b8248cc13b1232158c3438a0e923304ec10884a10a922bf448c80691462120404e8205233e2d844d6ca0915d92466250821115fa246410884a115f604ec7b284a10422467c23f854914120cfc5764919852e04ea370c2d915d9126623c849915e1084610881710aa6128409d86e10d724164513809520ce2d4c58286370ac615242b788650f421144148843922aa1a1c4c581a48dc308440b884a10a921b8482c8b55144e04ec2b38019140d1b86108816f0942152409d86e100d2289456f809d040a26b45b08a0914711b8609d82110aa612842a48295012a1b845898b7f08fe18dc48c87a108a2113c21c80bb0ac245545538a710349246643289190add1b8609d82950422128405d86e108f211fc071807d16bd1b8609d80bb042212842a48aaf0dc2000c54286371486209456988bf0c4e2cfa521c4ef148645ac84d80ed21dd2b4e2a985490ade209443288bf0f42308c227865707721b3c0534aaf812a15243708b1a950b2d1458f8b70941b480c05342118276283409d866b02e2128409d829716aa2a1423c849904212a1614b81710a920b645034a7180e2038a441c38f11051b2e09d847908fe1b2c5af4a19a2aa03f20d9c2930cea06ca250c4a114321ae482c4a199432128450b816b00d205d423f9059240e152409d8a0b14a202741028b6094b706bc0f84a19894204ec506c29720b128161c590a6894305dc2504a018d960d7a4fac3b9175d207e1b58b828943128422f816b177a152409d850f065e27d45eb847f141a2f6440f831f0d0e1b3c5c386eb014e18dc303882511561caa4fac13b08be05ac250854913ea28348438bd893eb04ec23c84991799279e05d902a8943117c09d85670942006248fc949014d02ce05980b7004d220e48f898b0b6d04f60d78883007d00661c580bb236a006409e49c58e723724517481187160adc1b38205037616da365c6870d9d19ae3ae866a89430b6409d445f82760e1c14a839f068a04ec2b38387052a0e7c71580fd094202ec2b086cb0a8a01f40e8852504c2117c27246e182760a545c446cf817641fa24cc0bb0cf641fa16cc0bb093104ee09d86b905b11b0e31b84608d633a9c053446188fe20943e88da482771184358813b163a05ac5cf46b188c22dac282c16b17dd04ee230813b083b10740b7817515e504ee16c850508c22bcc0af83810aa21cbc04a8b0903f204ec5b481450cbe09bc45f801f0ff6027c5b18e5f0d861b8209dc09516120aac3b58fcd074a1cdc1c2832322b61b6c59e8b2f05620db409d450585b211840b5850517da051445e87d9012a2e2c06f809f0d621b3c361c3d713ea41fc42d87591d62279c382893716c203e487746b1828a22fc3fd85511cbe2f9a282c46102d60b64155876b1bae3f3439b83a517160e1436d832322b62f045d882b106da0b5411c87e488c31ac42308a71164d11863588b5b0d861ac4408847f08c22ba404a8aff0c6e28041c185510a92159c5048825162e22fc091446185b21b0c358881102d602545c0863708fe15442a48a850a0a15bc43287a1089e2d845578eb108c12046592816b174d1ac636189c50d622dfc23f8adf05b2025458986371022227448c8824902309bc31b8a048d6315444e286c3102201a45a486b1142f159c86c882c902315442a48095102211fc0a2865f117a22fc3bf87fb14322b4c2b7481181160b6404a89c50d86152457d8b1102be285c4088479014e118432b8eb118462d8445c8b4505a62cd42db80b900e224da408c3810aa2159c2b78a0910c620445a249c582d627140ba92070d86300c16c8095172a09bc31b847f14b6209444e8a0594323a9c32b8461014d20962a487fb0fde20924e2c55102ea05ac36189c500d220b43588a4a938b15440b58549012a271423f81450cbe22f445f877f0ff62864910856e938b0b6404a83810aa205ac3618549138a281423c80a707ae158423086570e1e3ac43a288bb0efa2d84482832f0de61c9c36d873b173b1e3c32a4b61870a28b473144618ac20f5c0458095050a41fc7f480030b6e009c00080db0862007442983850caa1182502c9c5070215442b38a0b0ade28145e446b188fe1ac25adcb5b21ce28d25adc16b02ea29325a4ca3302de2b9a361c2d90ed62d2403490c70afe1ce439b80890c8a18ec326c561013241bc2a28a2f0b3a0f8429f41df85561dac326822903be1b0a5abd17b0c4d2d2616c876b0ace162258fc50314112c6e5818ad314112b7e903816f15f92b761558b888e7f1544165873e8b131cdc2b08917055616241c283a50a4a0b9407e8e2b23364562169c3810e5e0b4a56dceb1211d) (q (ReplayFast.packedGroup 6 0x3a6100838706ce03bc074894681cf29142418a4504ea0a6c3b08b7d0702197c5c48b430c921bcc45c88bb117a1f9c3fa877d0efe1a94353862d0c0e2d74073836106c60e641148af90bb2065405285590e762ccc00f86db06520d4c16d40e797122d0c1cf8ff306462ccc15882f901fe1cec45686db0d0a160c48d4071812a00d65bd8b67161e18dc340803500e22914058876116fa2be42ac848304f60e0c1e98657070e0a3c8f440718d0200d40388b7d16f62d9c57c855902be02ec14a8387073e0c8c587863701ce098c7af894f16862ccc379836d05623f7c33982d11171098e1c18559070e0f4c32b826304c207dc0d38b8916861bcc74a8fde81cf02ec23d80e300fa2d72038c0350d020a541c3839f01760d7c642403596f62d9c58786370d022c8c01a8a450162120c3b0870d16f900d65878b230d021ff45be8af90ab2022c1c08b7b0cbe1a041c980c303061e4c3c387ad20fa1ebc13781f916ce18dc3c18db10f7622e445e847b06da40ec3ec8b5d1666086412080f90b6e12f401a800301ce01c41ed8ddc8a6714cc3ad46818d022d7a3c6ca1111811a0604a8b1f16a21e345be90bb148a1dc45bd8b67161e18dc13c80bb06ee1ce439b86db0b92330432a8b330c421a0456f8b6f190e152c41f8b748f1b2d7c58f8b7b161e2d9c31b8b7b16a22be41ba838f04f20c7c05d86870dd622ac5a190bf10b22024405879f20761e348299178963f2c7c5afd0bb14892c7e57c8b6716462d44587836b16f618dc58f8b7d167f15643dd4b1f96f62d445918373161e0dac31b808b1b4a40ec405885906464174198838d16662b7c74d91ef11a6082258dc6f116410816102809c95e30eec56fc0f90349259e397849512cd2b4e869804110f50c2e31b830b0f752ad6239847108820f6c2db4aaf89ea469a553d049034a2a1605b86871ff100fe148803e8e1b1c34185c527061529c67fa8c6115e5290e13c827d1465076637280f903b228f61de908c945f144c84d4a2989ca13a424f90c52255101e7be8fb7080e37d2513c6170106194439d499b8ca226320ecc1d90dca03e41ec860f077a10c42a280771335284e23d84831479091e100838b048d283e470834d1df5282e5058b1893ff27fc58c4a0b86622c52503c1db140e279e3fe85048ce31d744778a2f0b1a19c233fc6eb06b519c6338867e8a0b076c28281db13ce281e0bb8a1293cf076c00c8a0b140e15440ed816b13cd282e0ed8f5f0839281e0b58be893cf2f040be81070dee22ec81c901717cd1abe0be81070d5d278645d9039202d25be48e88ef0cee26f481f856512dd147605383c50a3a0ee473d49d3820e04145de481b9036405a4e2c67b04bd26f63ae8677074e1ce481f86cd059a17b42fc86c101ba11c248cc9d3185123de19d90f4902f2e9c13c8b80900f23bc3ae88f70c8a1ce20edc17702ea076a2d4c3cd0981076e0b5881703b6152400c8567137a41645c38bd30a9e13ec04588070b6e2f44001851f0b522f5c51486370ade2094432889d0f4224642288b9b087202dc2b288ab205516a627d854f0a9223bc3ae8a2f0e6e1ce46cf8da11f1e163436d862d245211142d44807902e26f400c816b17a613ec2a78b8720b2076c2a48bad06da201c5eb8a290c6e11842b78b9b10ca1e8422884390aca22ac4f34807803205ac5e984fb03b6159c3ae87370e7217242ca8807069a147c7ae45a98a9215bc43287a108a210e42b28677207e16a423649bd8ffa076a4c2c761230924665eb863704de3a9c3548bcd00fa2612455c0bb052206bc6424817902e05ac04a8a52902f16cc0ed4807866605ac5d64695840a2812167c2b70676451c16741db82ee076a331c6630ee227120edc17503b50f7e47491de83b7076c1ef816b14a50f7e0ed83df02ea481a1efc1db02ea00640c0816b09f6201c00c818102d6205c04e808709f6297c525847f0c6e209445f88ab0fa205f45288a2d0d2a0f7a40bc605002a00640c085670a3e1dac27d812915963a340838a50900f00640c08dd70aa2152452f847f0ade218c7fa817d028a294452683850402066c82480bc8d5f1bdc40342ff920a051453d41db83b60bfc35789188e9f3adc4de46af8a9200648d78f5f0d5e11fc3a784fb0ade218c43288510f4202540b58bcb172a041c31b84510dea44f23a7c16b17f90bfe0ed80190e9e0bfc2a88549102e11fc4f084fb02d615bc5de90f110c50bfe3a781db003215442a48567102e11fc4f084fb02d615bc4318ff5028a2e6c04a87710e6e1ce42e48655040e0bfa4f0c16b17a5205e0b58bd68e9f076c0b58f5f0aa2152400c881708fe1d3c27d856f10c621944338ff520761df40a2817d17320e1c04a8b850c6e1a5455a8baa8e9f00642a4881708fe1d3a40bc90517f605f437b8107117640e46388bf48e9f282c5e2469586da1bc44368803066640041ab869504351abe0b58c0283b700640b581db17a6205c5ec80190d5e1c9e14c80bb0cf6038c032847100fa20ba357c16b09f615244f088b9117e0c243fd856f08f2029c045872707b602e44d684710d5e1ad439c47278b6e2f448e78bac83b7006414b81da88bf02ec50641db82d6076c27d816b0ace2b74385812b08be2f2c08386f50ceb147c745445f825613ec0b585490ace117c45c83090ed61cdc36d851f0e9e3a340838bc288bf) (ReplayFast.packedGroup 6 0x3f7c24b86ef0ef1060e5a9837702be156405d907109de044c0c18b3516e219bc37586f3041e2d120c1cadf16e214844d382850872195c4a481c71845044e2ae894516ee2dc4378886d092a152c0c140e780ca02a403880e702262c620dec4ef0aba25145a78b4d0de221b424a818392ce22ec21c90390b5211ba089c065017641c45778383160a030c0c187b315e22cac2cc856d02260c8c4d981af052207b40de89f882272bbc1c1856d014e181c23d84ef022609a4071805b169a265c3f48a1c82272bbc2ac83830c6e24542b680a708f63a9c1e988950cba196408988a08adb25145a78b4d097b152c49c40e7815201c40738ae715d243ec05d820d04c72bc425e420d8c6e09e41b58377041a2162073c0a900e2039c57f855920e213bc5788b01161619bc37586f3041e2c0a073c0a900e2098c073455f8be227e225ec3230b32238414881af01c607b4130807d0803214c44d42638176077c198832d15e20c8c59482911c5646620efc55d0c6e09e41b5837719ea0e5c404880f1fea1dfc6118fdf1d4e195c37586f3014e251455a820f1681039e39e855d20e2039c4ff8a0b15be000c05c81b500de077c290812523d5077e55a83db086217ac4ee40e78c6e09e41b5837719ea0e5c59081df101d02a603882630152209c5aa40a98152039a131c82716fd039e4138b12815318dc13c8827164e0eec56f8b7319722cda038c22b04c601c45b48b4b16122bcc2b6816d03f20dac0af8a3f104e2dac32f85590eaa29c4630801f0f761f244048845114622f4054862d0c6a08544ac87d90e76065419188e9048241c436d8b2f034e13bc5b18adf096201bc01681f1033a17fc3da872320061f82038c071218e039c2008afb15de2b9c518836b0615100611582ad04c610045a98a3b0906029471044018ab205b45238a330c6e0dac3dd40e784c6027404480e715f62bbc5738afd06d607e431b855f11fe1e7410d85450db62bd427787cd09260b6e2a5888081cf027404490c704560ab413182db02da291c5248a330abe404c0fc863701cd0b6e5aa8a3b0ebe20e2073c16d22f229243e688ff0f3a212436d8a4109de152c257407180e2039c25e426384c6287c5a9426384e609bc58240e784c641c427782db08022d4c588826b0116039c11485b6880318b4630863711720c242008adf0e762c2c4d686db0a9646fc05342db84c6160c5a98b1104d60b6c07345cb901625622c1c55918c222f43ec877f0b062c1413984011d4e029c4d68ade8b0736c406f847b013e2832131d0fb04c612f657d8aef15ce0dac31b8af50f76369429885550fa22bdc3f78945123d098e131822b04d20e0439e9071097a13bc1c8833b0b0618b439d86db0b96318432f863711722c2c184854b15be0b9c07081b503e212d42ff84491131172e39d86e70db60cec5b88adf05ce152c07081b503e220fc5bb894511360a122c1c2690ab2098c2c182db85b62d4c56f8be50f923fd48698c2312262dda25ec263070208ac83884ef097a18b439d86db0b96318431b88b916160c242a584b520320ee45868945014d172e36d8b7115be152c170883f06ce2ddc7588284897b156413484bd0b072c445828c610cbe3e5c45e847b0efe029c56f80030d4601f41ed85ff086112f62ae815f045609a41c0872f03f20b6c5a9836b01ba056c15783670b963aaa16dc1f920e213bc2ac8c610cbe36c445c88bb117a007c23d903b20721dfc0b180a70d4601f428985ff00062f942188b4d169e0f3461d426384d2039e83880e715f62bbc5738aeb0c6e098a073c4ef02be156420080e70c5a18dc16d873b16a62cd44a286db0662029c5b8895907722622200cb11160a2c04630836906621e32073c1f901ce0d4410d87bb20762d4c59a880b0662256216dc63716a62cd45bb836b22610b463ee895884c70dac1988959041b33d44078af703bf1dfc4a286b081cf0e0439781f902b60dac1b68b2a80e3209c1158b7f16aa2c4c51582730c6e0dac6d2903b1016225442c8ea70662029c59b855d20e201f42898adf0452000c05c83db03b22ad442d84310e7627246a4406580ca039c5228af902be01c414b876b1bae431c591857f0e721cdc587837f03f2029404380890c8a18ec13681df168627f4729836707122df4379864d115a38420efc76b0e7218b46eb8b0f070a424c516836716fa2ccc157872f21c1039e032807105561dac7e683a506c6077c032807105562c3c3b583a501ce0d1459940e780ca01c4155873516fa3f341c28b430de60a5c5918af90ed60e94191836f02be0b4c15887f305f21624456406580ca02545af406596be01c4073806505b22d445a1837120ba0a64587836b15f21ce439b815f0db6271c75c8efb1b263a941068c3715be2ccc1588619120d019603280e6841f0e2c07e8e2b1a7d01965a880710eba2df41bb829916ce19ec05d806508e2038c57c85fd00ae069456f80ed16662dbc00191250662152c371883f16ea0b64367841903aa42bc1a68401041d039e5878071137a2df41318b51164609ac154822901ce4174507915b1df5098e5a88b230eba2df4154822901ce2d0c82e86f312b220247fa8fdf15f1039e5a880e706622b7c599422981722af2073cb5104d60dcc1b58cf512b22dd44048ff515f21564091407196ce1a0401a8071148a02c45bd80e71646)))) (q (q (ReplayFast.packedGroup 6 0x13f61cb88a706ee3262255c4fd09551a1649089f312e11a0e2b280bb0c45173e2e789548d03190432785928887025c340844302d22faa340c3930543025c15046238d0e227a221c68117fe1a045c8868307261dc413c863706d6110c15086230d021ce439b85c90caa187c1c98133217e46dc1cb880f0efe3a9c4048ff518022f1c5f086190c922fe43678ba48d070e4c22182a10d0209e431b836b0266188c85f9021072e202c407903b0efe3a9c5f081df04362e940fb838f154d188e34086830c462ffa341c6811721188e31b868307261dc4340844305420cd413c87390e6e1b6c2e4865503be22bc3118ba5140a2eda341c68117fe1a045c886370d020e4c22182a1066a077c4558ba483bf0dac0ef46818726110c0b482a0827b0e2c09e467d9e6a1ea475e4665812a08e20e9c6f103a6434a32ec61d0a4519663ae8e570c7217b48b3463991de04c472b423980ca0a8411c8299119a01b43b74239854201944de82390c7219166378c990de603ec6478c690dc6241c3f28ff51fbe2e9231cc0650c7203ec634423980ca0a8432282390825125e43890108827196424b89bd082603ec8d086f312b220247fa8fdf176d125e07d8ca2882703ec66d42398c8a0a844de841318b2309c19282b106d208e43f284968827191403282a1137a104c1b4833112b220247fa865d23722f1a32ecc231fbe195c88082851199104e68683251ad2168420946458c8a0a8232cc0fb1835191603285f981f617e231cc2c50bf3166449888cc82731d742b2903f015e11c42fc81388c6b1d74341897c8b9703ec39c87371d6e4154250c6450dd10a862508beb00ca0a8404a85ca8543025425080650542311431c8cfb1aba34841ba832d0c6a216231cc953119a02dc14542a189420a8467d8c8b1a4231141b58d5d00ca248431ac80b0fce03ec6a98413198d0a86150806485170a44145461986ee4802250c4a100ca025439e85cb81f609663b882588943128403280950b9512d60fa84b503d5172e42185cb1a6d17f679a8d288b970a846188d3518f218dc67380fb1a5232c48d086e306da0ac45ef8da4802307dc8c980108b5301b401344a1812a128225ac5f1208a26b430b44a180ca12846b985a9063e1bac07d88cd19b2359c54283310a961b8c6a583b90a0e1c7c25a45a998ae325c07d8cd91ace0cc437182a11a16168e48385a18fce172a2c1c33110b11286250884300c915b613c8cb8894301942c180fb09422e445d28bb706d618dc2b645839932316407d836b0c6e336c2b6cbe52076202c254c3311fa112861ba8065054203ec8d084a10ada306c31b84a88adb09cc1b488a7101640ec3f3899d092d12a6850885885430a8446644a1981a31a464782790c6e254224bcc4b184e104e371890685a303ec12c42a1817201b407d8599071a0d0c0da88d321460c644d581f085170d0c8cc42878cfa168c33286610515083e28b916a81cf09d400f406580ca0f3c038c0710c120192038c06501ce01c20dec513085904a62a5901881cf039c577882716aa15641c1809502522d2c51d848302be02440de80a7041e2d32110c6571315083e1c189150a96141c1dc830105a218b439d86db096221147fa8c611fbe2c643758a03035a083a0dec55d16aa41c42b68945165611dc5a685b701f2060c2a583db087206f42a2846d017e071e40c83bc81cf02540e380e7012a04a41508afd146209f42418221014e0f1457a86071462120c1dc90fb1efa3bfc429889b050e3e0432f8ae8860321b445a8aae84432bf41bb9071128a13bc23b8af50de21554436854b107e19bc45d86db15d640e488a873b10f63c74113822101fe1c2c2da830111a90a86518827d03221d7c47f8aed1d720a8483c40e7812a05b4413837501ce18b439c873b2186104a23dd12d0de213f445d877d1325104e36d855d149204a483884ef1482152c41f8477128a029c509860707723df42588853144e226c42583e10f8e11b421c844c85a3181c1dc8507089e20cc41b8ff50f7a21247ef8c230826105c25886ef0dda196401b86df0fc61dea073c16d012a04a44138a490ab241c427782d1014e284c1e286071f2e039c290855d0af2024452083b91efa3dfc4298a271b861ccc25480ed0b410b460b68129149215641ba815f128a11dc520912d0de2060c45c88bb0cde0c2481c8a370a563cd47cb8a39035a039a15cc47b0c0e1a82131c4830e190836409895883bf0b446d241c795e605b451f4113814e02a614884a080e3019403880a916962c74579816d147e2da44138b6b16960dd4584827906d643ec089885919ea20245b28ff518463f7c32b86eb0de60a1459e8adf041d044e05d82628153019403880a9022604a68718a468227044c04e8089218e04a45828aef147609ec31b83830ab2120c1e986570aba11ca094c11301ce071c2ae8ae7013a022400a8605218e48748388473041a0714191832d025203f415c8f1b15d9071e04e808902da28cc2ae85450c0a431c90e907108e607140ef83bd065a03f436987631471044e0898b550a522c62089c0e70a5229240b68afc81cf28d40b68ae881530194054807101ce044a0c1c54b12cd044e57d855902be2d4c1bb8b25162224b43979071017613bc08980a7030618b431c86330e761b6c5b885210a960ee44d384b1087221147fa86c71846) (q (ReplayFast.packedGroup 6 0xdac01a833b212e1cec37386e50552056c03e8615086210dc0f986bf0a3e002c312857c82b7350c29283351ddd048e135836b066a229a024c0490246019c01a4123824601240998097047230c2033c76b00cd048e02480351542012401a81ab024632c4421841318d1048e02481ab050e048c10180490266025c0ad81ab045e06ca143c843009108be1b68097026607e4150866517a9080e3228c78836708e467341ab809217e401a415b847234da029c75d071a172a024c03500924524032815b1896142c029876b11fa1cdc07e8c59233603b40d9415b845e00d40248053229201943b582ab11fa245c0d587370e72466c1d2836f0db618b4715832302b60a1c1018ccc850f0db415882d50fca1fac3cf87cf050e2e9437988e4850f07e410d86f30f95056e66d8c991ad2357c1b682b103f208442a5850b02b508be01a804900a61dac8a4873705561cd468680652336340471582038a1606ce2c4851f220222b474541478aaa27b437b8107103501260248b0f186205a45c8404980a600d40a38049012e01c4117834d0366080a117c6c71961080e1b6820319ce2f5469b8d290de61b8c47a8fde840705a45e38c0117e61bcc28582111112174a0d9c75d0c72196406d81b28093051c029803500920e4450080fc8093014c1a690bf0b3200d43ae87370e7223bc3ae861d1c56012409886150d561d4c6a18525115a39ca0a3c2a90069048e01a875d11ae25ba029c03515ba00d416c900f006a166404b807100a6051c63c838104062f542ac80971a4232c40388d290006142c3718123117222ec184877d0a121cb468b85ff00fa454a101c2a917aa1cf469786f1020a13fc10181b500de07bc2ff8980840732c43cd8d290a3e1b8c744865d1d15051e39e837702d22e945c88bb704d60dac27e895f1012202c5fc8ff50612048c5f985270a5e2582029c0531a6e2df409fc1691801014e4b58035827e03ec01a8b7b027e00d40298d73088634d415283450406342c4a78c97065e1bcc5ff8fdf020622ec45f87f50f560bec263823d045e051a09fc443006a34d409f803519b22dec0298d73088634d47af8d0b0de6239c5ff4203888600d47af8d3480a700d422187fd1a6900d601a80fb006a014c09fc34b054a1bb201ac03500a6253c09f414785463be209fc053006a0d141528147012e2b7c0378003135a029c37e85251a86371442989f9096a37241734035812e014c01a813f052a1cd41018c1b18b2051c61386f311ce2e4211bc50b131d080e029813f1eca0a540a383230e6a00d41018bb7198e336c65183830ab218dc08186f30e8622ec45f87f50f560bec26381a7013e098432b823708bd080e029813f070e051c030836703ee0a5439a803506da0ae41018657050e3d92101c053052a080c22f42b997d6357c67d82a182be1564339420380a63d9419182950e6a18dc11b8202850f0a5405d835f04c108de15c86070a22224c44b8ff50efa308c39586f3178d080e1b68c011a1a47841588d690a96084428586e302b71fb429d87f10a7225820a3cf5f00a504fe0ad803500a604fc5c88bb7174a2fac600863706da3d7c5e3832723721f246d2413f806a056c0298f5f08360a8402982371ebe106c8f082a502be16640308203050e1cec0a386db0ab2197c634836d027d147647a87428837306c6068c59184e192437988bb0fea2392150c15b006a0a8406d80531ebe01842cc82a5046e02e410181a50e76132430e8831003a0b7e1cc81ea8543014c7af80610b324784152815f046e080c39d86db050e0cbc0a3855918461bcc3a588bb0c0e1fd43be80a711ca106c03e893719a5051e64c8cdb1abe09bc1b682b10c6e362c0a34287994631bc67d8d0d06da18dc59f42039ebe0a946e48eb706ce0e644758049096a01f44fc415b9c26014a046c0792011014e02981330541014e221809700a6023410189f71b92339c69b90bf0ee21bcc39b915b02b5080e5a88ce719620c9c69b8771069a1bcc39b875902b742bc7b5414784de3d6a046c053012e02341c58147056e198a0a3c053012e0962046c44317aa014c69b85591862025c6908c790cbe051c6588adf13ee02e46e483050ee21c3439b8c870dca02320a3cd370c6e0db43dd405380a61b7c38f844316a2025c02990bf071e339c5ea8c310da601841b381f7028e34bc18f86870dd61b3c4728d170f3e181c2888846828f0dec0af8557028d014e221871f1862025c690863718f209bc0fc90bf0a3a27440298adf00060a143a88eb1050e423c16f885307c602e42b2806f03e2080c41187051a2d014e85f856517aa2d44673810306f6057c61886d30b320d341b682b102b636146be8d8f01ba0384821805500a61cc46a481f08a3b42fc0fc8bd516a2339c081837b012e34840af8d2f0256155c27f814719622b7c694851f0006147473983db23e5051e1b682b1028d1c7e2218bd511560e3438f883d13d51c7e2b2808b1a5e1c7c07c8e9b0412167c51e471f96a2155c0828c31012e348463c837f071a18dc369836d1b4a1f243d28165013e234c00e80fc8e1b34bc5a8877109fe147c7ea41478dea041c27f81470fe61fdc2f288570a721312377c4ff03a51bb603c859903d6233402780e28cff1cbc7fa87d5097219fc3a046df8d0e02ec14888828da71ff4658425584aa22f2363c169176d) (ReplayFast.packedGroup 6 0x450c33644bf803213e428444b595ea13c457b447581fe23da1bdc38306f62d1a222c54f235e1a0c23b43a1859a25da188c64103b50b362b0843b13a90ae625b870b2196159c28f904f1fb106c60d8807700b1076e30786130221045e51282b9147d041e38484e4801f003c202810703b60b3425b83110ed646148ad8385074a1c2c1558116862312dc82785670a3e0c441bf810703b60b341d08097012a3d7c095870b088a2d1c59e8b0305e62d12222c10d24210e860b7837f02be153c41692071482197c89686f10a8e259c180873f117611141db9039083a255479a8eb716c228e2188c1db020e2bf41c0886d117e1fec45d90390de213e4166854f096e159c28f8af50a8e1254180883f1cbe13041db86db079a0fac39b873b014e1dac75b842d15f62d842f4865f0e163f4a166d059012a12dc82780970a9e0b340af837f02e22d548a68b4b169a0bd6896830112ce22fc222843c859b2bf4577833715ea2b9c1c0886d107e07e4135836b143622e436d8cf515da40ec39b873b06460adc84b41db83b60e244c241db83b605c40839059012e45345a582cd096e159c28f84f9096e1d74338812b1672043474642cd969a153c5a9847f1cbe218c432885106123cd480c8b390db63a6c75b873a83b7041c3fe84f90a9e12dc2b3905915de025c19b8af30a3e076c57d82cd12d62bb2166c32d0eba456c7ae41db88fe15bc4328095207625fc5734107859a076c0838f5f059a076c083816b02ea172c5b0838114b23adc2a391ab107d041e2828097096e1c2c09584fb02ea05ac2b385cb14a21bc40838674859b1ff40edc17702d6416404b81db179d045e25b812b0ace45243b580030a3e413c39b87391d1a3f647c786e5097e0b347d883d90bde22cc08b8fcf1c060bd459d41238aca11d2007c4b5001e0e8407d8311024600e21d0c00f096a10141d0816f007202541d0816b02de00e407d837f012e2d945bb8b0d0ffa0bcc5bc43a187422fa407d859c8743025c0c0400f81f6003a00fc50d1871003e2f9860d0032154c25a840500d218440b5816f1466024c0fc85b7074229242b0843b07c639d487c8657013e011400f800f04d21f6a312c26d21e5184603480190aa61ae40b5816f148e28cc524809304de07e432f85b7003e027c75045f381f617ca2fcc50317e917ce25a84050bf217ca306c097003117e68a4801887430e243b2856320ca2b6c1d045f38032025c03480190d72172c2a885f314be29640a288bd117e1f643fd8e5f090a295452588c701bd17ce2a8856702ea436449d8af48b9729840ba8afc8b3b076c57b4589940e2d922bec503189d14962818b8c8a13281c57b44fd8cbe244225ad1a509fa05dc0b884b501f62bda27ec4b517a605ac07d8b4e896b025c07d801888bf197c1ac4443940e2d3a20dc47f0d951036206827304d62e4a206cbd704de2e1a202c405081a2e5c0b8816f18be29e4632844318ce106c63588fd055631b4426912d18ba22ec81c8f34883710345cb817118be05bc53c809718c611fc2218c6718ca154c72f88630ffa3fd420d4443881a2e5c0b88c5f02de29e404b8c63080a3224632844311fa0aac636884d0a0631745048479014e0f5c28b807b2136184421a4443881a2e5c0b88c5f02de29e404b8c6318d611fc63285531cbe218c35c8ff518da189c7af8c5c883744b46364413904a22fa206c0fb0809102e21d8561143110162028b1502d62e5a202c405081a102c5748b5b0556159c04b88fd0f862b0400c8b27162e2c8458d851f02561c2c0868e8a881b10145ad840b15d22c942a980970ffa2b0400c8c89163a2c9c590847f05970b2c896440b96b6025c4f34405a0b2025c2028a0702e22ba2202cb1903b631ca1ffcb3503b63322161c6d705850eb627c920485e709bc179435f8db620fa18dc32f22210bee27c86f10e7d0bce2a8865f0c6e3d8a16cc32d16ad0ae6245848116d10a8e37b817d008231c214cd05507790a1e158837923be3b02142c9710ff2474a08cc119063508be117823984721014203423987fe102c2068de2845f38046f942038be604420dfc5ef08e106ce1b1836506860c5a09fc06d0277145c484413986d21bcc8e3903310d504be2b0830709d901c61398240806b025404b80348093155427a849510da259c45c843906120eb422e4035809200d40918071172201c409d8169186101c6024803500e2048e3b587de80e3048c0388c7915e20122038c12300e2339c5ea81391a6e01241158391027634a407c81a5027e34bc097873702b61ce209dc04901f6019209cc049006a18d46978d290cfa027c33b813880e3048c0388bd4816f125427a84c080e3012415b803501f601c456f81b318f20e2c40880b7027506ce0248adf1a5200d43388d37027e34bc092812f0e6e1ce48ad86e70dca18ec1fe81bf059904be0248035025e288c142413f8ab204143788ad2825f1b9c37281b28247012407d812f00e20124091816915be0eec5d24123824604fa0adce531d75048e13581f906d6012409188091fea434c0b48adf178e2fe4142865705e504fe01a89bd027d04be0ad8071009200d40978169174904be40882990cf604ba0adc15b006a012439b87390dca0b34154833b036e18344e381ec82b701c4091880b2076056a0d9c59d03570a1456f415b800609ac0fc8049056e))) (q (ReplayFast.packedGroup 6 0x73c18e8ce886ab15242b788650f420c243718edd095e34c429b8968861f1524659863708fe397c43287a108a210e42b280b907b611ba143c549041a2eb45e98bd717a211fc1878e5e80a7184c02480c5011a029c143820d0a920eb423c856f10c61e7c7fa828b027e349c656912d12e234b4671880700a50a1e062820d0c2601240468549075a11e42b788670efa21a43bf80c50c261664466828b1a4e34ac6568637050e3a9c1aa8ce2811b159c5e78cab1a3e16648a68d1d119a3b7403688450f3e25c467089530f160d0c0da808d01ba07c402c841f0a350bb6559816f17a108362a7855317a504fe5e8828b179903160b880c4823f184c60b828b1825031608f80c5023e04fc5c78049171604ec5c6828b014d04fe08f8049171613e42a785490c262e0c5c68edd004a0c245ca88651cbe11fc4de8b92823f05c409f81790c26293c08f820d0092000c52c83c10516297c16cc0a70a2e167209fc1710092083408f808b119a04ec18380f70a9204fc053847905160cc428682d90ade1ee44de8bf504f218dc41286e085b3218c434886f1fea1dfc4098959174202cc16c866b17ea09e449242d997ee13ec1bb82ed243622145e1413b919a01b4001813a8517152423c83b90a02083c432856f0a6214bc4a5420f8f420c2449f413f8c260124106811f0116233418380031766140c145813f0ad2111405c82790c6e083c41286e1014d04fe5d988cd05b204fc05342d988f20ee41d988650f42113c31b84448517184c5d98049041a047c4668503000616642a4856704b22eec09f80a708f228244988baa823f05c402486630092184c5d88599041a159c5f388cd06621b8c08f8b9f0b4219dc8f88bc1055e24c41a1887504b1047e024861317622f9c10688cd023e1b8c07b836b01660b643358bed04f2109c1458bc0884f109c1b842d997622f9c371908517de154433782d90dd619c45e0420d82e208321ddc16d15ad0d56134878a841b184c024835507764824106847717e22ed41e089bd17f50f0631b856c841b05e402483370c2608345278a591dba0cc44278309102622944ac91a3212a2932106c0f7034a0f0423f8479014e11144de847f17ea2a141988edd174e08344274445937a2ee21e0c54f0ade21941e089bd0a9e15bc437881310ca0c2481d836b1dba2fd413c86371fde160a1e0c30920762ecc80c86db0e7618b45f2884308090eee5d88be717d20cdc331833101ee069476e884f102625641dd8b9e86e30dc48a2435582f20d5423b91af0c263a740b88645149e009452c437997763b745fb435586aa32dc46643558092184c2b3825884af0d0c52d41b188760262024c097009203145c3818d82de29a2062c1710cb1012604b8613018a06c40c6816f151e057c21d864b08ba2acc39d88d713720f042a386e301322aec23b8383009106360d88613012e03145d6843b0c9611745e8873b01ee16ec46b89b900d60f042a386e3031a32ec12b86450da21b3404c884517a63fd4428883f180e434c905836f01fe45a45cd41b1818a025c30981b0854703dc01341b1887605e40b8864b08ba296439d89b911ae0edc1e085470c8a02641bb830108ed031621d83550c26025c062816f151e0db42b38599156603dc2dd85470e9206c4156878b11b60ac428186e3054506c607b8749012e0d54062816f1566151c3098a8f1572154c05e8379014e12140d84379956625dc23b88ed15760916371890a8363111455940c586aa2f5c04b8a53091609ec3098bad06da166407b874903620ab45cd81f9087601cc3c58bbd05620de46c48d871b8e179406287d71c421b3c12280510aca43b2151c4af109e1e043b941b181ee1d241aa861317ae025c5d680bd0362029c30c854d0c46095a0d8cbd112ee0f6c5e988ed0362191407f811d05462ef230cc0f70e922f44529848b088b159c280906910ce1df422245bb892612542a2856108ed11163718607132e1c8c19183290dd608fc46d435582e205e404b8355149a0ab43098a4f0b3203dc3a486770f1629421aac171012e05e452f82790c26293c1b580f70e9202fc2228355090a029c1ed8977036211dc476811d0c8a1864528435582f205c452c854706aa16ec2b7435586d6219443787e710260cc43718354888b111431a8dca86ab0b541aa85828da70e0c1bf8c7c8d9f095c7fe8bd8815b057c08680ac8633313423f8c40840f2ee45dd81450809076e05785f510b500fe03d8291007e06bc1a18b07040e0c640ed46cb881a205a29cc27b08bd0a1e19486f5095502b61bc82b10a9e0ca427c86f5050e0be429c80ac84970ca4158824a887b10f43fb46c786d21862355c983095d1aa61c089388d070c2476e430f861e3b7233bc1f904d60da419285a112b2241c40586db207642a439d46758e0619c2336c6e30cd919c61a18e8e8c330c9430c466d8652474a332c66502ea05ac52c466595ea05bc52046138c2603ec82c82c501f62bc40074663979e05e452b465982f2292a2ddd0cd02f216ea322cbd902f2298231dc6f30e5518e6528817515d918d600b8687017a10ec64345f38be6397a313c2a71099185608682a285eb0e0c17a4613858a03ec4a7800e8c23058c603460d82de29da2f9d1970d5117be11981108b3b18548034509856e3c6a282c07f02b9007e281801e89f7189c5fb44e588ba) (q (ReplayFast.packedGroup 6 0x5bc087848b0c2600fc024812703260db43fe85470a0604fc0c08517037215445048e5f10c63fd43c1834b00fe3cbc0ae8121173106e628b834b00fe3cbc0ae8ba902361b0c5f74193832605bc5dc41938ffa122c0b78bbb0aa2397c4318ff51e5e081a0c6c3890ec21782087c03f024e151c0248613031a06e408785030dc60d2c03f8f2f19022a24572837f07e220fc55580390a2e09fa087c613007e0124093818d03720db407b85990a8e08841a5807f0a061b8c087838307e220fc01c851707a20574049812115461b0c53d410f81ee0d2c640807f06da2a2c3618ad101261d241e88181015a2ab41c281b5023a07c418e81b3062e214c0c9810f078d0886797803e8373154c54d8f2f080a07e4137837f0ffa2a746308ffd05e622ec04f8a93207225dc3088180831b151c8668a4f14be0db4371834b1e5e32045268dcb14c207e413783810d8620fc52b8ffd118e00e2093c127014d04fe2a3854f0441049e09f816f007e2a8401f86130b3204fc24385010a8e01243fe81b9024e15442b78865031a0c2476e8180824f00fc07b85470a020a2c30981b90b32049c3a486e3090e300c13d86070696091408d862b031a41a42a6852f087632ec2a2884b0612132c3bf88a50d4e265c32b8329190e2f2c027831c831b151c280828b024e1b8c432886706121df449984930319091624385010a8e06048d782218d060e520c6c0f7090e024c3a4811b031a28241a58f2f00e6088448281b503e20c74114c5ed13f10886062899317321bac132418d9806181c0c641b9851603dc24385010a8e2ee45dd8bb104f6181c2a880c514121d242f9856f080a2eac316886703760d0408e873b0efa0c7436d86eb132504fe09f80a6831b1c8c375812f87c604ba09fc03f0092184c550828b01ee096c2818547031a1ff409f81b913c612144aa874915ca193c32086e3048a0fc401c89050696046c0da820d87fa0c720dcc5030ffa154c14580f70a8e15bc431886510ce3fd4184877d1dba00e40dc8acf15ca1d2408d8fdf14120d2c3758265120906e6371828b0a8e181c4cb872306460ca437581b915a203147978a80837303dc3a4811b1e5e06e413282fe83730994556413f95362a4c24285530ade218c7fa80f70e922a7409f80c51fbe282401c84050dd62a3408d81bb0b890636281854714be0d2c7978c81149a0314530413fa25a2a72024c04909de00fc09f807b812e0d2c07b81a5000601ec0ae8055085d04fe86d8048816702cc2b083e31451045611488cc80db09bc08a4049807e019c01f80490c26025c2cc813b119a01b4152834b03d607d40dc89f8824f2fbc5f680c51e5e2e7a062c55107da029a024c03f00ce00fc09386130ffa46bc024813f018a06346b18d710dc60fc47af8d08831b00fc3fe818d1ad644b445d87f512e23d7c681418d850a3d7c48240c586da152431b847f0d8615bc4128865117e1fdc3d0830908a214dc06289331e5e3232062cedd1ebe031209fc15f0a9204fc66a8ccf05ea337209fc5490c6e11fc2b7882510c622fc428813f19ae28247af8ca0827f44b46688f5f1e6a329a024c7fd235e152409f804918062fec5fa86e3107e0dbc4cc404986da152431b847f0d8615bc43287a10612114429b8933009104fe2a48bb9177611fc5048f5f1755049e01f87fd012e049c09f818d1aa2356c37183f11ebe33e20c6c097031a355c89688bb0fea25c47af8cf6831b025c2a382851dba21147fa912d1ebe33fa09fc097066e2f9c5f48bef0dc620fc1f8838117823bcc5cf41278c2600fc3fe80971ebe327c5d88cc3198a185466540c592e244b468240499e5e2e8201fc0c5007e2e1c0c6813f018a00fc61680491856000c466828b00da049c053413f807e03140248c2b170e30b42a98c3308fe397c4328309018a012401f8c2b0a92184c6088b8702de29a476e828b185e04ec053408d8a060bb201fc03f018a0bb42818049018a00fc04e808900a6184c0468003027e0bb414582d8827f184c04e8089011a021c17680530a92159c12c8de1092604fc2a9816f151e2ae4371847f0d5504fe5d68a5317ae0db4240863704f61b0c4128b9b113a0e3c352849913f5023617680530a92159c23b820d23ee023409f816f151e3b74142884511b63fd48968abb100e420209fc549175a294c76e8481130502368fb820d08ee0bb42a4828702de2a3c55c8edd08fe260a029cbcf02de2ac201fc0530a9200fc06280490c26166409d8d13119a029c09f828b08f2154c656856f06da21943f382211a5602344988ce2811b0ca41588a0905aa023469642218a9211e42b788690efe18dc36186071d4e1a8463a82690441014e01f80c50092184c5e78cab0aa6166409d8d1d1a26022c46680a70dc60c1c029893119c20fc446e8d2480a7184c6558d1d0dc6344c8a685671a46096420d86070ac615bc432886706121df465d8723132e124c3758323065213b44b98ce0807f014c187803e850b1b8c1948284861f01ec0248003119a049e4d683db024e10c2046c6db074d00fe3098049018a023406280490c26159c12c91f701ee0a1c1878d271a5632b431b847f06da209436187f718ea25c4059803f19c50c3e30980c5050e2334024800323ee159c12c807b041a0c3c1aa847f1a6202e44d68a8507b631ec238842f086202b431f814f02b2) (ReplayFast.packedGroup 6 0x3ba40914049863e1a1c024426584ee09f45c9408d81360022029c00f0ffa4164004806908ee026c48e805302e205e427c866314be296423f813e80a71ff482c808d05da0024034891d013611dc029813f135e11fc55c425f81e203f211cca43148e09dc5884119868604644a3811d04c9006600c80690011070e0048b48809301243bb415b8be20c72093c48b09022fb208fc39102b5044e37886f519d502b604b809505a100fe19285a280430ee4053400f812e008475f8021001e0b2c00c807b007e08e45bc8f5f168202a416c80a6807f0084007829504be047c03d82cb0c262e2401f8b6b166e2dfc5a3854908fe0b0a01fc2cb00f600840078295023e097c5c490cb0c263d941918fdf11761df401f84ab022500fe03d83ff11922d12007c00f0596047c03d827f06f6097c00c8b2104722de45bb809505e62c32007c27f0596003c12f811f02be01ec04a803f163a2cbc5b58b69167a070c584403f80f6003c01f807b024e2cdc58980ad168d049e2a4807b21a6049c45d847f0fea0ffc4b88b4484ff3d7c010403f8a922c9c01f8b2484bf008415582cb003201ec14b800f04be0c2c598425f80420aac3b583a506463f341c2836f05960a5c39a801900f6097c590823916f22d042a480950e6e1cbc1588b0d0db62db41b681f9209e14ea12fc2cb00420aac7e683850e6a1dac03d82b880430b2c03d811f02e209fc3098b2b16960c1c5a9847f0a9200841618b388043047c165807b02e22d2c1838b5308fe0c3c17a809505222c1431b85490042114421c86870aca1514078825e80430b2c03d811f02e22d2c1838b5304fe11fc2a485530f422194010430f859601ec08f817116960c1c5a9827f001e2c645958095160a0db431b84f908c10c1e4de82f5859601ec08f817116aa0b2c03d811f02e2184c59583831696152413f886d11720c2476e8b4c823f047c15282f4823f0b2c00c807b023e0bd45798af7096a153c187830715f611fc2b788631fea3d7c576817d0e6a2bf2187c2cb00f6006457b854f096a2bcc08f8ae9061e2bec23f856f10c61ff47fa814515f90c3e165807b00322bdc185c8fd05963f343b5838505710bd6165807b023e00645798af715ea12d42a7849505ea0c1c57d847f0ade21941848613095e1b8c57543078596006439342f5859601ec00c84b515de2bcc17a8ae906d20c1c57d80950d862b9a183c2cb00f6006457b8aef15ea0c1c4de8afc860f0b2c17a854f00490bd60078aea85b311e42a4850d14110b2e04a80088587154c27c843d12e10a2e2a48126804b13d4012427f8032110a11bc333046d01c61b9807084b31554357424586d20dc208bc11700c908e600c85888443155460341b989de08e20c9c369095104ee1ba86d2823f288403240f581723a82062c40518d1003e162800e816703d4161407b8266281a033c56112b501261b285fa807f11fc093401f90421bcc8fd4009801201245c6801f02de29ba00fc03f00ce00240248c4d171a154c01f80970ffa310418c8c4f003e15242b78a09024e218c0598ff50f06302a024c009009201ec062816f0a06047c371803f027641b453b413b823e00fc1f8862714cd031601f806700f701ec0248009018a05bc53a40c58a0604ec01f807b0092151c00487fd0dc618341c1883f07e20604062816f007e299c4d4834102420a2c53585170a0903162a386e3070620fc0c083f102de00fc04980f70e92299c426834104d20f4453580c5090a181c531889910fa06ec32b80bd0eed04ee03d80490012047e309816f14c901ee08f803f012e01242a380090ffa01ec62d8c4707061b8c145883f187a04ec629407b807e00240c9801f89de01ec00f41938092064c1c1803f023e025c2a380090dc60fc441f80b3037204ec7af8c248373151c06280a705163022059c8cd01ee025c16887fd052a3d94426814d02b202cc6124193807e1ff408f8097001231242be847f051604fc61f813b18a9047e01f80970092154c0048613183a305423f8e5f10c61ff47fa8c1f023e44b409d8c1880930124004803f1726064c525848b03721ff45ca41b9807e154472f88631fea1e0c7978b80832700fc00486131706149437187fd172a00fc3098b8307e23d7c5c2400980120126550803e801301240b7803f01ee184c2cc804900122ecc1b68f2f174206340fc8bf504f6122c3dc8bf707021e0c32f830b117a2f9c3ec877f0e9209043538073034e240a024c03f15420024024803f03261ff456c41938c261664004804915ae2a5452c803f032603dc86a874906da154c0af856b06963cbc0398a8303f209bc32f867311322a942ff81b503e1064e01f80f70c2600240248ad7152a0db452c855302be064c242847f157e2b240dc8aa506520ac43aa918f1506060405e8976837303dc3a48ad706820e1408e8f2f15061d540da8a7e83270124004803f14b22b5c1c18553024e06040c991b104422a0c0fc826f05e63ff44638ac883272b5c2b788631fea05147978a82824f154c27c82ca821f024c1e84009807e2a840938049007e184c08780f70ffa064c0dc816f06da151c2fc8c030dc615441f88905109a0d04134824509022fb43a48093005e0f440c084951dba1bc441f884510960c241ab8ff510a21f3c45282151006130439181990011091609f81810a2e048428241b9821e))))) (q (q (q (ReplayFast.packedGroup 6 0x57c1c1914104da34a489686db09ea074c45c903b07bd01a604d873d00d203dc0424069801224645ea8ab718f230c44948d3480bb003c02e860900122f54690883b1a51017600780690aaa01ec084838300ba02340528c61117e1eac0b2810b01b104265e78bd11736039e2a586a881b301ec1c1805d011a03364678012811b31cc25e8c748027029432f87890025017669184bd1a55004e05283830aaa318432f8275117a22fc07380a70f321f643bf87ab031207fc24480d904861a9c0b2805d22060424009407b9566294c41d8ab080d300242aa872f17aa348455b8c791a6a057c1c1806904ea120c69488b9117e12ec24a854b06121b143168447096501a60048c611a69003e007807b031a03dc3a4809b096e45240428009058a166425b8d6900d20d0408e862b00e606d40d981f10a360c744e5860f0e0d01ee004800f096e01ec69b809301ee24340048d37010b10ec2ae8545038e39d203dc009058a235c04d88271a5216641568bd5012603dc01382850f16339a030c0a50cf9006607b87370ae620742c08be2801f003c55080610c0a02740438089001200643048d368033461c00480191a5101866eb80090e36247469b400f858a003c0308085001201ec5f18d68810b0b1403d8be300122b8c6b98d5f193231642a5836d03f225743e688491db901ee3b082d080c3003c03d80091a520184696407b801e002415689190006431c302809d010e022403d8abb17b231f469b8d25119e029468d83b91c3d01ee00c80618ebe0b4200cc009096e2f542b280610a8a0e3414c400f801e006400485b300f635a200cc0091a52209c696400f801e006423585b300d201ee3b6848c80d3002468682851801006600c800900d22f544138bd880d3155c03088cf014e13cc4138ceb18fa04ec6928d39021a02942a584830772059410787a680c300241428ce68033002404880f7004e018400c8bd480c3047424a84b7119e15740c880a71a4a11f41dc84f30a9612b442587c7089a0d0c0da843911b20c7200cc009058a348469a8d3718f2152c2418275071a02943218edd10961e6406c805b02320d0c0da87010df6164c4c388530ba207c2007c009001e16cc5718a61050a33b4556400f80122adc5298abb03220a1454f4009801e002400c817702f205c4518405384e6257a004c01902e20b2c0bc800914b2014c53080690072153c07d802504fd006615c807b00c205bc0ba80c30ace02140469149052e1dac6eb80190e72431c0c0851f0c5a12fc728841d15d2434c0668412811b030c82c808582de030c00480fb0136375c03491f703022f3c1768bad090204fa030c08500f60ae4046861300c2102c0b781750c262bac0618a170916060427c813f0cc901860938387022e184c061820506ce1e14030412782de05d40618551142e2ba42458145117e1fec72f8664822f03a406180690302026c0618175022e05bc50b841d15d2197c2a482fa811b05bc061800901ee01a44a3808d070e080425282892412444c0ac80bf1b51023604680fb024d05ae4268341063a197488a412781860024034818102de15440298127066e48242b788631fea081c869813f1741021603d808501864162042c16f0186002407d809b001201a41438bce80f70ae4042872f0ace003c0b58dd722920a5c3b586130012166403d80190e6e28d451b8a3303021b6c28f8e1707020db40fc81d31d8a367c86982c721a105f641488a3114a3fd43f388b70e8505ae0078a5305da41641c18547001201a43e9835f0301021615c819b010a003c309824b02d6293c51886390a1e0a2c1f8416b810a003c50b817d007201a412582c300d2184c0b58a3703860db451c815f070e00642a8867303ee276412342c38c26003c2a882c3149e293451886391496051419382b106da1eec45c862d0fce285439d42c38c2615440af816b038628dc51a8a3906da25ea125c78504950a2e37186648497003c042817d007201a4145417d810a003c25b861302fa0b0c0b58a37147241d412542c3949e28c4480863882fb1e14042800f02fa026c145c613070a03f45b0874f003905f603d8117147e0a2c51840858012023416184db001e0024034818109f203dc4a3800321aa02442a8805302fa22ec45f877d0ff615bc4f186f107b60214218842f0bfe056439186db0e76445411385e908e20b6602781ea82fb05f417f42c3a38600220cdc00f20b2003c55c85510012026c0348ab321aa2ac40c084f108fe15bc4318ff5028a05f453e819b153d0ae615c82d902de05d402982c31bae002457e42d9857205bc061805305b2060400c808d0b950b6615c816f02ea014c17982b902de05d40298afd01f612dc0298d6502de0b62179c08d15f90b665fb8127027e2eea161c05317b10ae600782b900a62aec6eb914900120b6215cc2c3001e0ae2161c00f00a60b0c90384b700a603ec6b28ad9027e2a7216cc07b14910ae6029803905720062161c05313e20ae60469206848f10ec86f419b8012024410080530ace0e2c12381bb004e163405f895703361dc20ddc09104020e2c123905506ce009c2d281bb017e1dda155c3330ddd0a5604b8a4880a7184c14a82cb00a60aac0b8817715d50aae14a82cb00a61ff45d6816b16550a5602987fd04fe2a3c0b78bac84ff05c40bc8a4e809302f40244123863e) (ReplayFast.packedGroup 6 0x814060873709421ce2046c08d017e033408681170032048c13e811e82471b1c0918bf6822f24145288117179504361988145050a232408641458aae04fe0b68129955a0094552408d819a02fc089802f02522f645e8808d177904a60948329050a2324696412981ee33ac6718905225a0e0c37184f5117222ec49c847b11e20c243be854b19be0f34258872319c214641db85ff119610ca093cabb153e0ca44648a52824719b438e8244823f2fd408ec0531805045e13e895e821b05b456c40bf817e033401785990211042e1c5887d047e0d9415f82f1099d042600784b719e20d0c084874900e621f411f822d04ad04260078cf1071612dc102809d20aa022406cc3bd246d02fe007818f017e230a066c827005d012600784b7031e234400b8048805f003c797800901b2003c797802e811b0ca437184f50aaa1092042c6f10706360a030c6f11b0500fe1ec85ee807b115c058402f805e00fc01e800919ce2f544b887f710ae17f201fc03f007b00f40048555004a042201fc0090e7a003c55b83f901ee0a4c4e2403d8aaa00fa017c009007a00bc64e8061001e0e3c25b908702460972030c599001e12dc18f86fb0aca33c41a183bd0a8a110421f87210b4e214c52d402f801200f464e802f001e2344705831e807b002452e8ab715c601842cc803d001229cc1988375001e201c5708583101a1df456a80090dc613d439685ff0c0e0d0c52d807f158501860048a5d005e00f6554828515a900be8ca800f807a03ec007802f00c22efc6368c65172e29e43b691f919da466c62e86f10cfa027c0344061801e03ec0178c5f14f205b45cb402f80c200ba034c57b02ae16c2030c3cf007900be030803d001e01a4017808d007a03ec00784b702da2e0c5dd8bb301ee18240428bb922a22ec2046c03d001e026c1b980fb02da2ec45dd8bb30a960c0446789f4805f03ec5d68cb50aae02940178c1104da07e43048ffd196500be07d8bad031e1c6c01780cd196501a601e80fb001e293c5478a9d02be155c1bf8a95225a22e445d8309207208840348a6503f209ac0b186091ffa2a6a034c4f501361c6c5498a9b0306152c29582730602111c25d4061904e00f6007803d01f6031201ec00f007a0184085403d811a003c07d800900d200f44268269224612dc54c8bb719b63334378886d0aae02943b588bb117a336481c87d90cbe21ec06f824301fe306c0d3816a811b003c046810b801203ec666410982da2fca073c00915a9036603d8cb0811b003c046806181f6002454c8ca300c22eda046c00f121e01a603480fb00f700248838a9880d3002407d8cb080bb0ca48dc40538aaa009200cca610aaa0172009c0092305003e02980130032003c004806382da2e92009c0090032004c0078a87149a461c2ab80631515006600c80538c12004a00cc013001e0064138895f001205b4600891d11ae1d745c88beb0e6e1ce436d862d17ca1f34424800902522fca00cc0090026003c52e855700322b8c01fc009004a2b5200cc91d11de1d7400487370e72172436d8a73058a00fc3748eab15520e340604013801e004c00c882700a615540348025174101a60b68019104e014c2aa8063804a2a0a029ca8b02da2ea200cc009174a05b45434013801e004c029801904e2257a00cc555003201760128a5880a7003c009801901ee0e4c029827100ba1cdc39c882723da2fdc19884f51df62074793405d858a12dc3af8bf71806064c405830906f2152c0428bee80a7209c530401982da00640298557004a0eea00cc39300ba006439b8739104e047a00cc75f0031017649a801995ca2b6407b833103261b8c27a880b101a0c243be8edd09621cb42a583b70bfe181c5688ac71196146421b40138012003c1c980130e7a00641fc8a5c803300240b6805315c1004e004800f00262ffc0c9880d0efa00645e3866d17e50066004800f00262ffc6008a5d032620343be880b061240ec1b483930aca00641568b9103f225745f98beb00120b142cc838d06621b8c27a85d30e5a1bac2ff86070eb60d0c5f08063119607d200cc00901362fac5f9854b1db9004e004836902da2b8400986851551004e004816d15c22b8c0048ad5071a0cc40c986e309ea202c40687e70efa47c42e982af0dd60d9c08c8eb71fda3aaa007c05d1542003c009801901ee1cf425b808480330174009800f001203dc049802701360b142cc8019192e2e9464786f109ea1b8c142912d08f631bc45d8c8306821df446581b522361c8a00cc009070203dc04d855500322fcc52e8bff172209d43c184f50dc624e41b688b903a614b44ba8754803315540af8019014a01ec1c086f109ea1b8c49c912d11e222e445d83cd06121df42588723076e0fbc2ff80a7119610c200cc0090aaa2b545708a730f060db413784f50dc622e43aa897503a5004e02e8013058a1db400c401380ba003c00480f700d2004c6458ba51076323a009c0090702004c5f584bd17e5004e05280130012155403d80e71aba14e4622407b8012359c29c8c4a802700240528381128e00bc03d8d531aba197c0098c6109ea0a1449c83e9117a23c43ec914f04ea090a03dc381097a00240528d670cbe1e242358d0080d3002456a8a8701ce2b3202ec00f0aaa12dc02e80691362002425b800f0aaa0174034809b0e5e2f5455b8c791862)) (q (ReplayFast.packedGroup 6 0x32cc66e838310da05a459a88b9061213d424a8cd9012e33242a584ad0772233c65f405580aa011c218408d81f600f2044c6f30c0e47f203dc04b07cd01d60048d0d0652336a034c0d31e39018e061804981f6005a01ec00f030214f400c402f8c6e2f3a00cc019005e003c0c0815702960234429803d0d6e01a439d403d90a601fc03d402f8032005c007818110a600f402487370c3a132401789f8809300f400c8853002e003c0c0889b00921cec35b877113f240bc2b18dc920be40f2024c01910a600f4894800f03021ccc374849f0d9a0124031811b2286139a031c00f03020064429803d1136005c8638a968093006401e861d13f21af442986e90d9a1ccc89480f7002e1664007818102b2053c0f580c10e92015c272403d8032214c00781810a2e00f439b861d099202fa01ec00f0302145c00c8853007a1dc435b860b1fda1cec088849f0d9a138a01ec00f0302145c00c8853002e158c01e873b009205341ee80630e7611641d840638e76431c8bf8a968093003c0c0851701ee05741e8811b000202248bf8fb4807b145c26486e90cc2253200cc01902aa0564048825b004701d40534019801e060400c87370e7217240118157029601a2011c00f0302005c00c87370e7217242648091004600be841857f218e022432640238012096c0588022803301243b880190296055c07b80170b32003c0c080730e92009c8638089010e00bc03186b51f6900be07b801900e6009c04480170e92431c02487710296055c048825b0b32003c0c0802f216a0bbc01e86b5083100f60f689df0cf63ed2017c00f030242d41778671063a00bc0e6803c8093002400c814b02ae024412d80f7002e003c0c0875d00e6009c04480871bc2041c06680492341041e1c7867513b1033648c82ad007b3bc47758d3b1ddd0066004809104b6003c0c0801902ba04848d0803d014d00660078181002e03dc04880190ee216640fa86bb1dc226e4060d0c7013a02244d340198b32158c3ae81f100320ab4124824d035e094429940bf826225343744091801e060428b8091001e060403f80f707a2022428b815d09be10d2048c155238102364298737001e060430e84c90262087404c402380462b0a03dc9f9205e273a03ac22f037201d420384031f1101d6207921680d31ba424f86cd0791018e00491a1233207b401785b51e4101263b887030cea24641568f20805f00bc0049014807b08bc0dc8f5908123d0a017c009156e29cc1358a86803307ac2af81f4802f006479780170032003c0c08669031d005e0c7802f003241041c4846b23360d2c00781810a2e005c550873b0ca240bc2cd402f801e06044df80f7128e150400c815902ae00bc6eb800f030203dc4a38091137e161c14d82d70dfa15844e6812f009e150c2e3846c805f0e1408c401b9d22058c72a40198032003c29e818080330064004802e8033002401e8a990662006452e801b0cf22b8c36d855900922154497819502722aa2024c0090032297400d8ae30ab219e436d800f030226fc3b88ae112821ce42088651158606ec303874b155100f60048ab7005f0064048801b07f20a3433d898b0545006e0078181003208041c788d1236a0c7c4fd86d50dfe10fc4cd811080330024017801901ee251c04d8003001e06040318009003601ec0b680a706d22fac5f9847d0a0e0ee4198854b041e202c4bc401b87c601d400d402f801232c469486e318f2006407b89470c86003c0c089bf0ac20f8c5ea837f005e0fe433c8d370c3a156414f80692342041c67384ef0de6360a017c0090136348463c8019007a247469a82750906012400491a1123a003c0c080f7128e0f8c32189bf00e600bc88a82230c3a0c348a587510e9a177c27482d7009e05641fd402f801203dc4a38073001e06041f1809b000626fc04686ff0df219844c3885303420b8c2488d17103a00ba046c4e902b23bb2024c00f03021c0c1c6811880330024543800915322b543718ab706620dcc1b4809b159a03dc4a38643001e06044df856107c6297400c867915c618742ac8049072e09a403489a3020e13bc33740698f160d0c0da85d104190126004880910163fd41848fdf12c61bac16b8ac2803300241988369001e06044df891d15c209cc0c98427101a2aa43be8703003213a201ec009007900be1eb88c509d1006600484ef0a2e1cb43038ac2801f03ec0078f2f002b012401780150136006441389b10b3201a40468bbb170609941b58cf5065a04245d5408d809200bc00a809b136205b4034c599005e209c00c8a9d15360aec532827919ea0cb40848a8c8093006400a8bad005e026c4138599195a32d43788fdf117640e479a8109193500560348049005e12dc863809d01ee0054044855d0a8a47d4237404980d20064024808d018205b45dd8bb1176602fc5d740c1953a2a4c5488a95017f0ddc1dc854b060102366558cb5175a32a465683b90a960e0c1804069919e00ba00cc0191e5e003a00cc069011a02fc060800f005e108c066855512be009400c82770e362e32066c00f08462984211871b172a2f2c13b8122818301a4198800f005e023421180bf0aae0304464813e8183003c211816d0aae04a41428ad880d3003c017808d084602fc08984b70e16003c21181270e3626c43b490c700d102fe007802f011a0e2c38d89b10ed2) (q (ReplayFast.packedGroup 6 0xa161158339050a28b475b82e6850b0e1415b82e91256253c2358a2d0ec23aac0438eb10b2e18a42db91ef036a321c29188fa85030df428e417d866613fc378855502f909c61be827084ff1a548ec4271865e1bcc18d8d83114a149c88f426d879e00220a1c143242500661a58349003104062858ab281d7003c0c040d782020acc24e80ea81a301fc1cf406981ae034403440d79ba2035c6fe4255812a0122111c6f306fa1cbc19482b11fea1e7c02e84b90e820bdc0c9807f03ee1d9a0b2c38104aa1d1a098c1090341047e069811f021e04c40329149217504c608780c302620d241a5803c8263043c069888f022503160c483290189043e08f80d3021e00245508118821f002408f810f0231047e08f800902ba392c069876b023e034c004815d02ca375c6dc812702d605bc0c981f904da0db439c873705620c9c31686db1b01047e069811f026200240b3820d02cb456c4474155819a1cdc10682e5190104c60048130823f04cc08f8009044504c60998222823f1dac069c27101a60d2c087c0090119034e08780b10186034c3b0808c8227030c046410f80120492069c00901a60594092811302da0554084c07f2161034e069816502be043c08480090de63f7c45c80fb002e0054169811e821f04c4004812521b209fc01e838502ca003c1cf8017030209a403f811f045602942b0828101a615640878358850309fc004812521b200f43b080b084ff002409280fb21b109de199801484e3002486c8124826304c419f815482630024092827102e604c2138c00907260cf401e426783ea1ffc0f541e18b220782132cf290d1e3caa12bc43b246d094e2f1865a84a3191c1298266849b193c47c424b97a213f469642498ebe2fba11dc945225106460c8823b12da0a02121c3e307b614820eec65f045d064611d819108060fac6f741919bc60fdc7b8410d821a06440b3812502d2042c0ee81551a6234ac56f854b0ebe34e428589451a320ee412188b90f420c2410789630a561b6c4a4862d0e75090e4898c2283bb059c092876d001106460b3812502d20434004876d020a34ac0aa875f032234e2086c169021a43ec0aa410d82ce1f7c092410b8216348c1e7810c823b05a4032410b821601940b48bec8217042c07d801482172fb4085816d024a04740128d58823b14f4086410b821a348c0ee810d1a46042c6768cfc821735645f689710fee215c79a8d548083010443640ad89ea12544ca4025804a05940128bf50186051c0c78015104e0472012c0830186051c0124083a0e20022012c025031e0052012c3310012209c2ab8095012e019400188cd01ee055c0ac80ad0a32090c08580250106353a085c33106d212dc6268d6b19ea2324134826b120a042c6484083858a1b8c1dc8f491e82375430e8083081e3d12121cd55004a35820c7c0fb03fd051e0a3816902c9051e0a3890502d213fc5fa8827048a300a0a3c125012a0e4c27f8335126a05a45c98c0306d615543788cf50d960e2c0d78bf50cde090c23a8014824b297c0c78147148e049400781dd007104960a38a47024a0b1401e4147828e05a455c4147849200e4092818f0eda2efc5728ad7028e36cc55542499322063a0eec55b0a2a250a092c015024a05a41244125831e2ae48fc8ab904962b9400a824d04a23f7c37586f31556077409285b7010e28b2128c24d0db6005445c88bb06121e8c3be825112562b5c555824b15ca1bcc0c7855b002a03ec2bb8a4709de144c081832f09622b143948409029109463b6818e849b063c3b680151256092c385888715ca00e437880151d2e03ec095424b84962ae45df818e84970054839824981f6291a122c49504b1090e2aa89e110d508860828191a25a01060208220822f0cec28440918326090c0d0407f851e0f3c13482a705360a940d080b1073a068405887610182044c0c98167032203dc0078117032606842b0807f012212243038899021f195c73a843b22b901fe03f810f07ae145c1e5424382ce064211fc43b0aba20d42fa8472845f2004401422d8b3e3aac4e54223a17606340b48118843b394c26483aa804710dc011420d8296057410e81a103663cbc6de81190ec2083210ec14b043a04bc0fc836d02ba06cc15087fd019908760a581b302ba005c2d98119041b03340e988e6840f09d4136811e83ff025c03241ed936a279434b869f1fb500d675d873a8013002401a4065801201920e9c0091345071e00488ac8163002405841c38012448a0ddc00915f106e60048b0e8367002455441a180122a1a0cdc0091819064e0048ba483230024591418f80122b820c6c009156d06260048c6e830700245f9417f80122dba0bcc00917f105de004817e82eb00244b2417180122faa0b7c009178d05ae0048bb682cb00245ff415d801229720aac0091a69052e0048a98828b0024599413f80122dd209cc00916f904c60048b7a825f002453941298012309a093c0091721048e0048c44823f002462b411b8012312a08cc0091489045e0048c928227002464b410d80123572084c0091a15041e0048c0081a700246b940cd80122b8a060c009193102fe0048c58812300246414015802a002487d8cd8802b002466c8bb90eda002466c8091104e0052048ccb302d22cd200acccf002a3354004853d19b100560488cb302d2005459a40918012) (ReplayFast.packedGroup 6 0x1760438017019a43a439d823300fe0e1c0df86d1131a16947f081108023049c1c9817504d20a9c03f805d01a602c40fc862d0c6e0e6c1ce8171010e1d8439d816b020e1b6c1b6865f00d60d643c180a3014222e481d87e7002208541ae8161032e0b543ba83330f5e05da008c1070f0622f43ec865f024e021c0b5836d038607e411587550ce60abc0b78367045a3aac008858f0b2e06c4383406b88761cec043854d20de15140358ffe80bb0a9c058839d073601fc0698269024e07e4044816b06da086c3e48761020e197c3dd805d0a6a083c0b74099828a1a2c0588761020e064c39d812706da0b1413d80c3021208ac0fc81c30cbe10ec04c8783117222f481d87d90efe08541208195034e46cc0f585ff0d4e0a1c214845c813310ec08382c50aaa060404c868b0e1e170c096919d1e55064e093868b016205c431b810904c61d840834145824e0d2c0dd833f02de1a2c058836d0ec2051408341098212064a108c6e30305074e285827082ff021c0b5836d028b074c3f28211030504fe41381ba827307fc1e7813f0376155c0bf8495019a147c27a82390402021c3fe814502721b8c378912d117640e43be84c10e460f342ff919d086a11542164239a2920192100c1ff024a438c1e780d2835b1d7c7ee86810b9e1652067c201071606b473140c995fa03245aa806502da0a52064c3cf0271031e0638dd1019e37f2063c0c701923c720c6c18d047228ec13d8b04817b02f412b875709461692103cf851f4e35046fe41a39be22d646fd419f833e3f5c0d182668337034c103827b0335094e30d82530bc608f48b742cb9bd2039a163c00901990b0e1c9808d00ca05cc0b48a568247048c53682bb872605cc089806482472e2c08e813302460aec4138c48857701940c78c150576310c0298c40857714f409142b38c6e13f2158c13902ce041a14fc00f0b0a06020c1c29f17a20f3c0c141bd87ae06f214fc39305422964089829e85471d7c77b42a1854209b45e842a185622ecc1988183012a2e341518bf504f20acc5fb837705622ecc1b683971012203c7fa877f12be0a845f88be7128a0ae631b86b08567209c0c142b183060acc1588bd085671db43ef42b185622bc45d042b18562025c5f342b1812a2e341518bf50c6e063c19a81de8547060c2ae8244854310ec0c1855d10ee2fc407a808fa2aa023a14fc17315e9080e36682028533209c066429780420a340d9882a85273df44798f7e814f1054053428d882e029a145c47d014d0a2628880a6850f1224053428587ee029a140c3f5014d09be30180a6815b0ddc056420584020812128c56104a101061bb804084a700ec1294265818600f2122d0f70011088e3598008841f0e0433f4185830a222a104c26f04f231da0fbc09b00c907b620686cb1735008e26c84d309ba008c89a90c283b702c406641798552185a00cc16b02de041c0bc8255024e0db40e9801882f31dc408fc68b023d00660ed88a30f9205bc08386f306fa1cbc0b58329056214d42aa8179023e00240668255024e0064402895d118205c43a08657030604b43718725014d006608f868b0ee20954093800903f2064c03f838700320e7a0edc16b02de041c37982810dc6060a0e9c37d0de63fd48568222837f08041c3836680bf017c05341b38a96083a0d0c6bf024a06460f689e504ca279434986991e65063611c8b5282fb089c32a415d81ce11a4360415580de009a057c1db0b4a02ba098d1770a4104be44d81bf0c2d04661ec91050bd6039a043c009010d043e4e089c282070ddc0a540e78862064405340d18e761b6c0be4087819a021c07d9223129e047c34580b121d2039c1cc82dd01a1039e08f868b01621d84073810306c20b8488a839e8207047c34580b10ec2040c1cf83630bb2039e13a808902ce02940dc813903f2039a081c2750d1602c41cd8367229607dc0448167014a04e4073c5591ff9021e07d82b724460e143e1833919020d9c03f80f92296021c1158027041208b40da859707e623ec4dd870681a30b9401a40cd81a203ec91180e7070a03443e182b72296039c068833901f6040c066815d026208ac1c287c304d204bc0fc913b16c2034c0438eb11d5608b47fe85b70b2e10fc04f81b5190e1c1c47d410381ce034419c8c8081cf06cc068810f02aa040c07d868b0232063419580cd02ba0df437987710e6e039c36d850b1b0505762ac815c820706cc0aa80cd06fa043c06880fb02ba04640e98103065e3f7c45c88bb20761e8c3fa877d01ce0be4285835106361cac0a486db0bfe016c39d894f075218b40d08da5025d055639e82450ec20552122c0d1048a03ec08c424582ba05a40c640d181a200f4911420d8db6052e2aa86f109fe360a068c20d01a22b2c06940d18296083407386e3048a033414281190a1605741c183330ab2360c37580d108d604ba068c38502ba0db419f80d10ab2057c32f8c610eaa09bc45e87d906b50a160ae8245019a15640af820d070a052c00b884d025e01fc1b6822b0eaa0abc1b3803509923aaa122c2450d720602122c14b01ce1b8c0ae84b7001e13d428f81190666041404280cd0ec238ac74640858aae0212044c089129e064a044c127050a05bc1a2800902ba07e4137818301f632040dd8107065e19242859151117a091404481710fb205e405388c72271)))) (q (q (ReplayFast.packedGroup 6 0x4d473c40f580b209a40b48369072e0a8440580210612237a06fcbd7186634ac63d8d3906da008446f81f9108a212c1848ff50f9e2294611821b046e0a0c6d382531b7503660f180aa81a3022406840d78012144c1e240ab8012144c1e280aa818b031406b81e91c6a376a062cf411bb235147a940ab81120024289855b00b2031407080aa818b038402c8133054a002406882a90af203145eb8d2b021a00847158dd5026a39ba062c05902d20a840108dd501ba0a0c0628f4481af37541418f4481a30aa408540898012144c04490fb0d160374062c853025d02ae6ec8f41026a350473884d51e95023e454800881130024289919d00aa01640448f5303c6023c6fa40898012156c2898291011202ac02a8059053a09a406187b1012e048c0b48b9f001a0922055c5790011022600485130112467402c808f811e024604b83c4811f016c07384d5026a3a140f48e7c81130024289919d00aa02240708dda8113002428982a5052246740f181cb1bea37043d8809718e60f140739177038a36ac11e8e0680bb0f8c56f4055855200bc02c82a5053a002419a833300aa00546088caf00ba02ac6558945195a46743d883c500420a4a02ec02f054a32bc07a843b0012156c0474055852201641978335005e0a9402a8ce5012e0a7402c8133001215742ba90fb01ba148456f83db01c20adc84e8471087e3ac41b388150006046202ac2a900aa01641978335001225141528ce9233a0a746108097078a33844eb87b10c6e0a4a02ac0e105520174004851300aa0adc1918143071a0a440d5870f038a039c2f5817880c335040f48fa280ab0c8c02a88f71f8e135c02ed0fd001101560da8ade80630cd402c402f8552016427f82a5001209a4061802f020a02240b4805d06660db401888271a720e0c436898101a222e445d862d20761e8c81c82190292093c1da403180ba00bc04480550012209c148809700b20ccc1348169020a057c27f82a50276018463e8c730e5e21b40a589810c6e22e445d88bf0dba180481d80d7042e1e8c3d5821903f607f40a484c700620612030c09700b20ccc0b4855709fe0a941b680610c6e1eec6d28d2d0f9a125437182da80bb0164017808902d2155c02a82a500ba0a4462f81f9054a0a4462f8323002a002414e8269012e209c2cc809101c232d42ff87170cbe07c40d3816480bb017402a801500b200bc04481690aae00241528097104e02ac65a87bb0522317a02ec2a500aa09a402c802f011205a44cf8015020a155c00484ff06a60d3c04b8827015632d4378886d0296260445c88bb117a16bc148903b0f4640e43bf8c5f04320524262865f005214dc24d805d02c90226017805500b20a9414e808902d23042044c059005e0ccc0b48557001213fc152829d104e30d437883831b061b8c616402f80aa002402c829d04d200bc19a80250112209c14e8b9500b20cd404b80df03be0312044c95f103e33d2017c2a500e22f6402a8bad053a2f5c0448097005d0226152829d170e0db42aa87bb05222e6a02ac009054a025c56f80dd01c201540448827000603645eb8bd9096e0164099800904d241c41218521086211c42ff8657045d036600480970006209c044818301c2016414e8335004a03645ca83770aaa02b44c083cd0bfe10c48ce40d98012209c044802500b20cd402a826906d6077c67a80c585222ea2044c059001205a402a80e1012e209c0018089021a1bc402c81050aae13fc1528269225a22ec81c887b076a0f3414880e718ea17fc125408980b200240b48827054a34b404b8d250a96125469c8003020a155c02a80e115be13fc25b829d04d2022439d80c5095a008483b829d0012025c07c8d490b3e188406c40c59a4a09a4422884b10a21dfc26186b1079a10c42ae878f1a910226696854b1a7212dc36d901910961dfc358855d03b1015600480e115be025c02c82a5053a18b40818169021a209c001873b0db601540628c3480ab041427f8383010a02240a085ff233a1a6402a8db4820718b4004809700b20a9414e802f104e1cec19a80250db6040c06fcb950c6e2fba062c6371a49016604b8058818334c469c8d2b09ea021205fcb9b170e0d645ec40ab802a18dc655406b80d63e946fd8d411f05028e71a8d451bed028687d80088123005462f8c1119560acc65a40898de221b40e4872280c334746558d250dc60182038c82700110166032805902b2020a02cc00900ca233c038806500b2063c14e82a900f220bc46683e50b3227e40f8405980ca020c03c83c501ce073c0a780f7034a037402c407180ca14f4004402f970e00bc5eb406d800a31fc0168dde80d701ac7bb82851bcd01ae0f481a280770cb4379848e801b0dac0fc865f0e5e0dcc42c880910163fd43ea806d20761d043c180df00e2179c29a803b030e42cc2f287bf0f821b2488480ab001a062c0ef8215033218c4317405d8bba0ad424b401380d6017403f8b890e761ce40448387010e1ce439d87612336034c36d80cd04ba03f471580f1012209ec1238013038e39aa048c129023606e40e980be81130e1c3b08087109a03ac1cf919b04ba05640a680f70a821d22035c08700ba1ce439d80cd0112066c035807f0ec20304048834b109a466c0c480c5215501ae066808700d5022604380cd0ed601ae13290e880bb021c02e80172445) (q (ReplayFast.packedGroup 6 0x24329823f013e02fa01ec25f0a8900d62948008803b43ec0044019812a01240fb4017a0e20022009c0a9003a02c2004c2c70012030c06e401183d626940f940098012030c00882a7079e076a008c00901860e8c1c290fb023e076a004c01101d2030c0088009218e02cc16680ea802300d43b6876b01a6030c01e87330026021c00b85990022002404f8761003221347ab821d008a013c16f40178eda030c00b8008807b1db406180090e76005c3b5876d033618b4061800901a61d848638f570876116c028804501ce17fc2f490dd030203ac15881dd21d100d6004876b0eda030c03f839d073600041158f5700a20114031873b222a00d401e83af05960afc327831101b1018e004876d07360004061807f04563d5c02780450ec20e7404380630b32431c10e81f1063a214c0d8888c80c700243b680c300fe08ac00bc087002e276a004c0630e76002403a80730736452c10f8b611ca501ce061876d0ed6018c0098073014a1d84069822b00ea1cec083809b02e2120c32f82751e32021c38782c880e71db4043876b01a6030c031801300ea01cc04d827502ce05c42418e210eda021c3b580d300ea01cc0b3816b013605c42418333073a38ca03ac00901861db43b580630026034c04387610022029400c401182d6004404c401984ea0ac40b385590cbe0d640dc40098eda1dac06980c300c6004c13a822b0e76021c3b0825500323fb430e80a50d12002410e839b073238a470e865f00e900263b680eb20fe0022031c76d010e1d843b580c3019a03ac12a80f500c6038207ac64f048e127c05740e19b92027412e8f03070e0c12031c0c301d60484004884d082225dc1eb80630a7d006612a8011109a0062066c62d0eda1dac06987610166082c04d80e10562059c074817104c643a2059c76d010e02cc09c840b00c902ce3b687610562059c0938011171205fc0b740738186005c0fb403d819a00440b382a703b60e6c03f822b0e6600d4043825d016611642a2856101d604e200ec7b101520492004c0fb001200f407a8009003a0d0c090838504aa01cc0e6831d062e0af401384410e92431c0ab82ef216903d6004884d01b9007607c8341070a0e7c07c831301f6040c12a8341070a048403f82a7045603d408689c7099207c400e85f7036a0422086c12101f20d0408182a701ea01fc1158255062603ec07b85990e7607c40db81b5060a04267ab8f03004d040e07c800d109903e600480dc81eb0d0c42980d98452056c30b40b18162036455840b181622a4c52b816901f60192058c0b105862ac2058c0cd1322295c06680b100ca2efc5688383066600e410691f8816303343b6829e810b02c40428a688163033400789910071003e06680f514d2003c5328a6f092a13d407c8a77016224ac0818a67070e298c5258f3520720d1445d88b10c920492081c00f14ca24ac1a38a6704b228ca07ccbbf019903d61c98085949602340b48a32801f02140078a32810b0ccc27f80f5019a2efc53b8085149503d649380cc81df144c2b940e180ca194c0dc40df82d2060a06ec0cd0226488a06cc0cd21f602c63b680cc80c7018c032816721760a6c00840638162187c03181131b920a3c4f440d78b9a05f2062c0291a8d02ae05580c51f662d647e040c59c6a32f47d040ab9f223dcc1408f7e81530a1c145810a80c301846fc40a19dda3d047a581e7014102260448dbe80e301c477f40a19a823762047c28908962902021c04307a9022676a8d411db501860308f8081070714290407980f237ac6df88411bf101e66a08061165a3b6a038cdc71a823c2a02ece87026a37da02cc123185501560758520804709b4011402f89c2269421580e68047015404f8827004634cc5e98559012a30bc01780bb0412117c63b4055804600bc4138d33001a41c407180550cae197c2388c770842218202ac827004634cc5e98559070600bc04b8d1f012a30bc31b800d0e8a22f43bf805524061ec202acdb10d4231dc054919c8047025c02a803100ca0cd404a8023005e209c006858b10b2203c3bf863704f20ae44d68adf02d2060c2b68bb480ab2fa408e8031801a0452017c60917f600bc0b483cf1a6100be017808b01ee16a40188d63012e042c001818f002a02545f18d310dc60cc4838851902b200840628f490c3a27e2018c18f012a00340188055134a01e40718223119a056416c405580f20034071876902b900c604b88cf078900be5bb89b100c9008e0b48b8e801b008c01782a5001200340388d3301421da469880310cbe0a4463b4031805e0034152802304d2002404b8d1f00e234cc5e983830ab202843b48d31053a30bc31b872f00aa349c2a580e10006057c04184ef00b204cc611891107a622e42ff87a10612039c29582430d1a114c56f84a7114232ba006c05d006201c414e8023005e2e3c1348bfd01860aa41488bfb001a2e8a02ec16900b1008e0049071012e015405581e30012144c14e8023055223cc06b80e700ba035c0048513053a008c15488f301ce1354047875f0112042c05580590266005414881cb01ba03f475b80df01de483a068c2a102d234aa011c0ab01ae034406c80090a26156c044805902660a9406e91170e7609144138e2b103a0d340f2801501de072c14880e700460c841b780df80b20a9414e826901ea34ac06f80211bbe) (ReplayFast.packedGroup 6 0x2540174005800a003407180b301de07fc01181350166031c0268025001a398434787391cd2009e0698026800b003407180ef004a031c05980c3009a008c34e869b000a00a401980371d0a107c7404023812e0254011873a805300a42dc87b70189009e231803c804b0034059807d004e00ac071809501ba031c39c80970e76027c0118025017607b2015cdcd026a38ac7334027816607fa012c00d01c6034c715800900ba0414733803d0d2e118c749401b8bd627e2003c0e1011602544e3800d2186036c0ab80650a42035408c8245021a0054015802700de055456f80f101da13240168083032200940858277000e006c0e88031008a3b2c7828f0704a6387a022c4491c6a3ca2018c2610462075c77f402d802a0354032800d0186430c05584ed08e242bc1018689035e16ac115804b005a3e7c7be8ee3000a3c547598e44805727e4013c61d00de16da012c6bf03220374619802505760682012c0dd1866009462980cd00ca009c5c940238db602cc063806523b2037439c8277013202740618009028e03045eb4007a1861afc0c8810b000e008c01580311f82238c0514031802638d40f480db1c0900ae7c88f7f0506004c06d8de48047084c002801308923ab414180db1b6d001e86186bf0322042c01186330426001405484491c2a3ab475785d7046a199c00380308047430c05581910d7e430c085802b008a0084023882f019a019406e818302d2008a023c10b0042098464880dd04d6008a022d0c303221afc71e8f911efe3e6411a82831bca055c00380651cfe04dc0b18f47174e0744130402b821618cc1098005005602a4224882f1c2a3ab475784d5046a175c33380319cb622443cb8ea8805700142248e151d32094c757402782d230ca00dc00d01a200847a38eeb1d3e38c4737821302c62e4a000c3c5016a02e4000802701ee10ac29080e70452019a00ac01701a6005401583c3003601cc09c846701ce011c018844101da009a018c1510a8a133407988788037005400b801b09aa015200dc015002e217c01580130786039c2e0902f080223cc4fc85f1040e082c2cb873300d600c403880450f7e413406b801a808b02240308079165a377a018c0e704d2079438980a08057005435b86ad00560f0c07380e508e20f0c06d80e68057005c00a85ad0d761adc00a8017024205440a983c301ce20bc0f94015813e0f0c0158095002a005c015813901ce01cc00680c301a61e3c32a80e1010e16ac2e6804508e20c14018822b00ca012c0168e451d0a3e7c09b8ea91ea61e540e887c502f63b8a016c05116b23a0c75a8e411e1e04dc754802d1e9e1e443ca81d1209a1f1476f819d03520b14175834c80a33dc473e8e3b026e3aa47a2879503a21f140bd8ed880970034061804b050238d473b8e371dfa04dc7548f3f0f2a07443e2826f09a23b4a025c00d018601440258e391cf23db40b181370bb621747a081d11da901467858cbd1dfd011688780e6805700ac863802b002a457408f402b802a00ac2388401002601140258e39233a049406582251dfd012e65e8e811c7e058c0c18021028501167428e451efa058c0c180210162032c1128f148057089c10580170056011438c402b802e004c00a80d301ce1704817840113f217c4103846d0baa00ac04487330a8601ac276801b03021ed480186f52165006e03685bd0009005600a807307c2021c00b808d0a4100561e6801701a613bc31689f900ae021c399813b001a0f0c02880e300b6012c03d8121077e002c0e28065087211042db813d003638d402c810b002a03442a58453106e212446f40598d261a7c783401b801a029c085805900363cb47328e2502c608445d8401b8d2e09e400d8bce814f1ec406880210a96029c4d08452827b0f0c399808700ca00340a08e851c8a3c5409b81631ea607b409e834c828305040a1d19d021505068ce801501a21b8c0108f8282770234863809d010621ca02bc087012a023404a89f9002e089411387331166261c0f7882f00ae134c160894680a301448c441398d6e01cc4fc412f8de20322096c27d04e62932095d19d052d008e6958021021500260118008825306f400440bd817a0022093c1ad0011048e1e78008824314f4004411fa13a002208dc257001104664548008822b18f40044113945e0022086c315001104264918008820f24d400441038eae002207cc835001103d64a2800881df182400440e991fe0022070c82700110376232800881b343dc00440d58ab60022069c5710011033628a8008818f144c00440bf8aba0022059c5190011027e3b4800881331d7c00440878eda002203fc579001101d62ba800880e702546e440638c9e21fa024c00913622f5c529822b04ea01245ec875f0f3a06b415182ad1e3e0a1c077851908ee04fc09589d31cd901260048a5313622f5c13a822b0e7a0e0432f804908ee018c3168653047e2e1c156809f0c4a1f643ea88bd11261d043518711233a1c5407785130e663c8a031c009009211dc4d8873d045610ec2ae89551cea1c3c11d4049801226c45eb865f0e7a294c13a822b0876157425b85550092255473a870f1032018c41a8073055a02fc27580d505e21bc40634073801220d44aa84b71dee408c17881c10de216c2031c009136208ac5298bd704ea1cf432f84770aaa027c04d80be8093))) (q (ReplayFast.packedGroup 5 0xcd40928393022a03a404c838d071e04b4007c0ef00021ce48f68eb91df5000e0778001000a019428583350162152c09283930046003c53080030072125443b825900a622e44608a51149e0c2440982cf10b20212001c0ef000212dc002800300ca142c19a8125002a0004077800500ca142c19a81250162004c010919d052e06cc02d880b114a21643968037046e021436d8a51149e445419d819e802b00041c98477018e0f5c089812923e63d340f381d51da23bbc1398014801f001408e400b86120b3a002c01700020014008803301be2902002c005005610ec003c2470016269c24f80010056004412d8081000d001600080110066031c01c80e1000a003c0648053008228dc83a81f70ec60092007c001018e00e4070800f02d200ca007c0ef000200cc1c98023002204945308a31066a21dc460809b10262164007400581c202fc063843b004e0f64383859f000900ce0008123007a2aec0198039002228ec021cab30442294a019c0f501de02fc00081250066048c8ce803d157601fc5298da301de000431687330c82193c32986d902220f8408186570b4a2464488403d824e00ce0918001006600ee14c8aba806f03bc0008125233a1bcc047872a806702fc000812314a600cc08480f5147600241108ab2806703bc0008033024629f40928a5318c222ec3be8a9f002e13bc008810f233a18ea019c12301de000400b801109de049451d8a9f14a6007c559919d074213dc004401f865e007a012c01101de00040128393123228d4019862d1b4500ce0778001024a041c0648a31233a13f2012c0ef00020e4c48c8085004a290407080ef000228d40fc82eb024a032432f80f5030204bc0148555206a0592018c37d007500be05e80f88053155405640238002008c1c183751575008e0008a5306ee2982006c02b002d001e063810301ce17ac21d845d01ce09444fc400583c216fa000c0bf01b202fc03f800d000e038c05d8087017e01d404b8001135a2b7c04a80bf0002001417e8eb70046170420f8b9c8047004400681f503de0c0c1a6401b8946046a00ac9ef0085001e03e8001800e000400b8011001a04c4071400181de005400d847101b6005c07780150036008c2a18471000203bc01480158122039c003c01d002e025c00380150e7500b613f80cf013900ae00885208053006c0814027803a040c72e811a8023005c09080eb01f6025407b800d02ae05640d280e3009e0042004c009030100960598016804702fc236400580fa003407180ef004a02cc0028023001a00a434e868f1ba6009c6e74029801a371c3488dff004e37e2002c0b3000a003407180fd01e2) (q (ReplayFast.packedGroup 4 0x3a000c02301c200140c18bad0dc62f640e98bbd000e2f3c01580330a1604cc0008b9b0556002400cc0f5000604aa003c023003a001404c80491736001c031803b074200bc00d802d007d00160028051003203d400440198022048c02580510032013400e80650aae026403180c9070644b437888bb117a40e43ec8025160a015458c80370cbe43ca02ac01100ca048c01783cd016e2d32028c011000a00360328007800e0032025c0050022013a01dc02f07b61d22016c0630236012c12683d9077a00bc01d4001800200b2024c0010091013e0778200809b0004077818c809703bc057400380be000a023c069000501160008204808703bc4db8002807b000423b403b80023cf201cd151000500de05280028067120c001402b81de2f5a012c16d0005008e0b98002803f03bc00082ac802f09f4001401584ea000a009c393002203a404c8035020e0cd4007400781ea10ec0038016800b059c001c0bf021a03bc0008003000a00440328101004611dc00a812501ea4674529801f153e03bc000800314a600140588ab3004611dc07a80210026004400a8125036622e4630802d14f9008e0008003000a00440328043002b048c000803b0007000c0c18005002a0472001c003002b00041c9808c80070014032816901de0004001800500ca) (ReplayFast.packedGroup 3 0x1000a004409f80030246000400380f5002204bc01e400380020014091800701ea004401e818300ca013c0fb8aef0192014c0148041002e2b9c049855515d60f3407f836b0b6e00c4576800300ee009c023400780220034000c1230001000e08b801e800300140078001000e060c0118bd900062e6c004803d09ee004c5de4009800a008c0158007179e00cc0c1850b0031000e002802b179e00cc2a58bd90a16005401c865f170e002c00480f50006467401086a7127a0a32005c00521a613dc45c800b1779004e0228a04801f001404c80e9020e00d400780430025003e002813300562ef45cd832f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39006 : (runProg 6 (evenMask 217) (s39006,get4 s39006 0) p39006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h78 h79 h80 h84 h103 h104 h106 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s39006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z4599,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,(R Z5306 u79 79),Z1830,Z1830⟩,⟨(R u60 Z2633 60),Z6863,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z189 u66 66),Z3799,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1223 u20 20),Z4817,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2045,(R Z5544 u106 106),Z2045,Z2045⟩,⟨(R u103 Z2829 103),(R Z7362 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z516,Z4046,Z516,Z516⟩,⟨Z1390,Z4953,Z1390,Z1390⟩,⟨Z2253,(R Z5688 u106 106),Z2253,Z2253⟩,⟨Z3043,Z7645,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z802 16),(R Z4342 u106 106),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u29 Z1568 29),(R Z5208 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2493 49),(R Z6371 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3339,(R Z7744 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1131 70),Z4694,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1853,Z5443,Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R Z7110 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z303,Z3854,Z303,Z303⟩,⟨Z1241,Z4839,Z1241,Z1241⟩,⟨(R u109 Z2122 109),Z5592,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2861 u64 64),(R Z7514 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z548,Z4087,Z548,Z548⟩,⟨Z1412,Z4973,Z1412,Z1412⟩,⟨(R (R Z2292 u106 106) u124 124),Z5720,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u60 Z3072 60),Z7667,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u84 Z922 84),Z4426,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5228 u79 79) u106 106),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u113 Z2516 113),(R Z6651 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3427,(R Z7771 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1170,(R Z4744 u106 106),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5474 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u126 Z2768 126),Z7139,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z347 u79 79),Z3886,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1299 93),Z4862,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,Z5616,Z2210,Z2210⟩,⟨(R Z2891 u104 104),(R Z7544 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4202 u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1445,Z4996,Z1445,Z1445⟩,⟨(R u109 Z2319 109),(R Z5768 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3233 u64 64),(R Z7689 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z988,Z4496,Z988,Z988⟩,⟨Z1750,(R Z5249 u79 79),Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z6812,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3501,(R Z7803 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3756,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1197,(R Z4783 u79 79),Z1197,Z1197⟩,⟨(R u103 Z2016 103),Z5511,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2805,(R Z7335 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u70 Z391 70),Z4010,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u74 Z1343 74),Z4894,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2235,Z5654,Z2235,Z2235⟩,⟨(R u60 Z2961 60),(R Z7605 u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4231 u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),Z5020,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5813,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u126 Z3294 126),Z7720,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u84 Z1031 84),Z4535,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z1808 103),(R Z5272 u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2587 49),Z6841,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3550,Z7846,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1091,Z4607,Z1091,Z1091⟩,⟨Z1834,Z5422,Z1834,Z1834⟩,⟨(R Z2651 u20 20),(R Z6873 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3818,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1229,Z4822,Z1229,Z1229⟩,⟨Z2049,(R Z5552 u106 106),Z2049,Z2049⟩,⟨Z2835,Z7380,Z2835,Z2835⟩⟩,⟨⟨Z525,(R Z4055 u79 79),Z525,Z525⟩,⟨Z1395,Z4957,Z1395,Z1395⟩,⟨Z2257,Z5694,Z2257,Z2257⟩,⟨(R Z3047 u124 124),(R Z7651 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4355,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5212 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2501 49),(R Z6463 u104 104),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3355,Z7748,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u94 94),Z4707,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1860,Z5454,Z1860,Z1860⟩,⟨(R u113 Z2726 113),Z7114,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z317,Z3861,Z317,Z317⟩,⟨(R u84 Z1246 84),Z4844,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2150,Z5598,Z2150,Z2150⟩,⟨(R Z2866 u64 64),(R Z7523 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z560 u79 79),Z4103,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 Z1417 60),Z4979,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),(R Z5733 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3076 60),Z7673,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R Z957 u20 20),Z4435,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5234 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6741,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,(R (R Z7775 u64 64) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1175,Z4750,Z1175,Z1175⟩,⟨Z1936,Z5480,Z1936,Z1936⟩,⟨Z2773,(R Z7148 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z360,(R Z3982 u79 79),Z360,Z360⟩,⟨Z1316,(R Z4869 u106 106),Z1316,Z1316⟩,⟨Z2217,Z5621,Z2217,Z2217⟩,⟨(R u49 Z2908 49),Z7567,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z589 u10 10),(R Z4208 u79 79),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R u84 Z1453 84),Z5002,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2331 45),Z5778,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3242,Z7694,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z1019 84),Z4514,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z5254 u79 79),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u113 Z2553 113),Z6822,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3527,(R (R Z7807 u64 64) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3761,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1201,Z4802,Z1201,Z1201⟩,⟨(R u103 Z2022 103),Z5516,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2811 u39 39),Z7339,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u1 Z421 1),Z4016,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1355 u94 94),(R Z4923 u79 79),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2239,Z5659,Z2239,Z2239⟩,⟨(R (R Z2996 u106 106) u124 124),Z7625,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4235 u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1501 29),Z5025,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2444 16),(R Z5846 u106 106),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R u126 Z3304 126),Z7730,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u84 Z1035 84),Z4550,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1818,(R Z5279 u79 79),Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R Z6847 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1102,(R Z4651 u106 106),Z1102,Z1102⟩,⟨Z1838,Z5432,Z1838,Z1838⟩,⟨Z2666,Z7066,Z2666,Z2666⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3825,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u84 Z1233 84),Z4828,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z2055 u39 39),(R Z5568 u106 106),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2844,Z7384,Z2844,Z2844⟩⟩,⟨⟨Z534,Z4074,Z534,Z534⟩,⟨Z1403,Z4962,Z1403,Z1403⟩,⟨(R u60 Z2262 60),Z5708,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3054 60),(R Z7659 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4378,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1604 u79 79),(R Z5217 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2508 113),Z6525,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3384,Z7754,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3660,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,(R Z4734 u79 79),Z1155,Z1155⟩,⟨(R Z1867 u104 104),Z5459,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2738,Z7118,Z2738,Z2738⟩⟩,⟨⟨(R Z325 u39 39),Z3868,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1255 29),Z4850,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2160 u10 10),Z5603,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z2871,(R Z7531 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z564 u79 79),Z4119,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 Z1426 60),Z4985,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),Z5739,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7677 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z968 84),Z4454,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5238 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6766,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3471,(R Z7781 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R Z4772 u79 79),Z1181,Z1181⟩,⟨(R Z1948 u6 6),Z5494,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u126 Z2778 126),(R Z7157 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u16 Z370 16),Z3994,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1328 u10 10),Z4875,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2222,(R Z5637 u106 106),Z2222,Z2222⟩,⟨(R u113 Z2928 113),Z7581,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z600,(R Z4214 u79 79),Z600,Z600⟩,⟨(R u29 Z1469 29),Z5007,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2385 45),(R Z5796 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3246,(R Z7705 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u84 Z1023 84),Z4520,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1788 u39 39),(R (R Z5261 u79 79) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),Z6827,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3533,Z7825,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z174,Z3765,Z174,Z174⟩,⟨Z1209,Z4807,Z1209,Z1209⟩,⟨(R (R u103 Z2026 103) u104 104),Z5532,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2818,(R Z7345 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4027,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1370,(R Z4927 u79 79),Z1370,Z1370⟩,⟨Z2243,Z5667,Z2243,Z2243⟩,⟨(R u60 Z3005 60),Z7637,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4240 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1554 29),(R Z5038 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2467,Z5859,Z2467,Z2467⟩,⟨(R Z3315 u124 124),Z7735,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u84 Z1039 84),Z4568,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1822,(R (R Z5292 u79 79) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6853,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1118 u6 6),(R Z4671 u106 106),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1846,Z5437,Z1846,Z1846⟩,⟨Z2681,Z7095,Z2681,Z2681⟩⟩,⟨⟨(R u70 Z289 70),Z3829,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1237,Z4833,Z1237,Z1237⟩,⟨(R u45 Z2090 45),Z5580,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2852,Z7491,Z2852,Z2852⟩⟩,⟨⟨Z541,Z4079,Z541,Z541⟩,⟨Z1408,Z4968,Z1408,Z1408⟩,⟨Z2286,Z5713,Z2286,Z2286⟩,⟨(R u60 Z3062 60),(R Z7663 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z901,Z4404,Z901,Z901⟩,⟨Z1639,(R Z5223 u79 79),Z1639,Z1639⟩,⟨(R u113 Z2512 113),Z6541,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3395,Z7759,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1161,Z4739,Z1161,Z1161⟩,⟨Z1871,(R Z5466 u106 106),Z1871,Z1871⟩,⟨Z2753,(R Z7129 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u103 Z333 103),Z3882,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),Z4855,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,(R Z5610 u106 106),Z2197,Z2197⟩,⟨Z2879,(R Z7540 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u16 Z572 16),(R Z4196 u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1440,Z4991,Z1440,Z1440⟩,⟨(R u45 Z2307 45),Z5749,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z7683,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u84 Z972 84),Z4474,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1723,(R Z5243 u79 79),Z1723,Z1723⟩,⟨(R u49 Z2529 49),(R Z6798 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,(R Z7798 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,⟨Z1192,(R (R Z4777 u79 79) u106 106),Z1192,Z1192⟩,⟨(R u70 Z1960 70),Z5502,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2789,Z7167,Z2789,Z2789⟩⟩,⟨⟨(R Z376 u6 6),Z4003,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R Z1332 u10 10),(R Z4888 u106 106),(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨Z2229,Z5643,Z2229,Z2229⟩,⟨(R Z2942 u125 125),Z7591,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u74 Z607 74),(R Z4220 u79 79),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u29 Z1475 29),(R Z5014 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2398 45),Z5803,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3261 u125 125),Z7712,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u84 Z1027 84),Z4530,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z1797 103),(R Z5267 u79 79),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2577 49),(R Z6831 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3540,(R Z7832 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3774,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1216,Z4813,Z1216,Z1216⟩,⟨Z2041,Z5537,Z2041,Z2041⟩,⟨Z2822,(R Z7354 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z4032,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,⟨Z1383,(R Z4932 u79 79),Z1383,Z1383⟩,⟨(R u60 Z2248 60),Z5674,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3037,Z7641,Z3037,Z3037⟩⟩,⟨⟨(R u16 Z797 16),Z4314,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1564 29),Z5046,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z6001,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,⟨Z3325,(R Z7740 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u29 Z1044 29),Z4586,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R Z5298 u79 79),Z1826,Z1826⟩,⟨(R u113 Z2615 113),(R Z6859 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1077 93),Z4602,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,(R Z5309 u79 79),Z1831,Z1831⟩,⟨(R u60 Z2636 60),(R Z6868 u64 64),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1224 u20 20),(R Z4819 u106 106),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2046,Z5546,Z2046,Z2046⟩,⟨(R u103 Z2830 103),Z7364,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z518,Z4047,Z518,Z518⟩,⟨Z1391,Z4954,Z1391,Z1391⟩,⟨(R u60 Z2254 60),(R Z5689 u106 106),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3044,Z7646,Z3044,Z3044⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z4350,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u29 Z1569 29),(R Z5209 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2494 49),Z6449,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3351,(R Z7745 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1133 70),Z4695,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1854,Z5444,Z1854,Z1854⟩,⟨(R u113 Z2714 113),Z7111,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z306,Z3858,Z306,Z306⟩,⟨Z1242,Z4840,Z1242,Z1242⟩,⟨(R u109 Z2128 109),Z5593,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2862 u64 64),Z7520,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z554,(R Z4095 u106 106),Z554,Z554⟩,⟨Z1413,Z4974,Z1413,Z1413⟩,⟨(R Z2293 u124 124),Z5721,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7670,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z927,Z4428,Z927,Z927⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5229 u79 79),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u113 Z2517 113),Z6681,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,(R Z7772 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3696,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,Z4745,Z1171,Z1171⟩,⟨Z1924,Z5475,Z1924,Z1924⟩,⟨(R u126 Z2769 126),(R Z7145 u104 104),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z353,Z3974,Z353,Z353⟩,⟨Z1304,Z4863,Z1304,Z1304⟩,⟨Z2211,(R Z5618 u106 106),Z2211,Z2211⟩,⟨(R Z2892 u104 104),(R (R Z7545 u64 64) u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4203 u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u84 Z1447 84),Z4997,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2322 109),(R Z5769 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),Z7690,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1016 84),Z4498,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1759 u106 106),(R (R Z5251 u79 79) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2550 113),Z6819,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,(R Z7804 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z163,Z3758,Z163,Z163⟩,⟨Z1198,Z4799,Z1198,Z1198⟩,⟨(R u103 Z2019 103),Z5512,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2808 u39 39),Z7336,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4012,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u74 Z1347 74),Z4897,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2236,(R Z5656 u106 106),Z2236,Z2236⟩,⟨(R u60 Z2962 60),(R Z7606 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4232 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1490 93),(R Z5022 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z5839 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3298,Z7721,Z3298,Z3298⟩⟩,⟨⟨(R u84 Z1032 84),Z4536,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 Z1809 103),(R Z5273 u79 79),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2588 49),Z6842,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3555,(R Z7848 u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,Z4608,Z1095,Z1095⟩,⟨Z1835,(R Z5424 u106 106),Z1835,Z1835⟩,⟨Z2660,Z6876,Z2660,Z2660⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3821,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1230,Z4825,Z1230,Z1230⟩,⟨Z2050,Z5554,Z2050,Z2050⟩,⟨Z2840,Z7381,Z2840,Z2840⟩⟩,⟨⟨Z530,(R Z4056 u79 79),Z530,Z530⟩,⟨Z1396,(R Z4959 u106 106),Z1396,Z1396⟩,⟨(R u60 Z2258 60),Z5698,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3048 u124 124),(R Z7652 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4366,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5213 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z6475,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,Z7749,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z4708,Z1148,Z1148⟩,⟨Z1864,Z5455,Z1864,Z1864⟩,⟨(R Z2731 u125 125),Z7115,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z322 u39 39),Z3863,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1247,Z4845,Z1247,Z1247⟩,⟨Z2157,Z5599,Z2157,Z2157⟩,⟨Z2867,Z7524,Z2867,Z2867⟩⟩,⟨⟨(R Z561 u79 79),Z4104,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1419,Z4980,Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R Z5734 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7674,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4450,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5235 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6742,Z2522,Z2522⟩,⟨Z3465,Z7776,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1178,(R Z4769 u79 79),Z1178,Z1178⟩,⟨Z1945,(R Z5489 u106 106),Z1945,Z1945⟩,⟨(R u126 Z2774 126),(R Z7149 u104 104),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u16 Z361 16),(R Z3983 u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1318,Z4870,Z1318,Z1318⟩,⟨Z2218,Z5624,Z2218,Z2218⟩,⟨Z2916,Z7568,Z2916,Z2916⟩⟩,⟨⟨(R u74 Z593 74),(R Z4210 u79 79),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u84 Z1456 84),Z5003,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2334 45),Z5779,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3243,(R Z7697 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R u84 Z1020 84),Z4515,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z5257 u79 79),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u113 Z2554 113),Z6823,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3528,(R Z7808 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3762,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1203,Z4803,Z1203,Z1203⟩,⟨(R u103 Z2023 103),Z5517,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2812 u39 39),Z7341,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4022 u106 106),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1360,(R Z4924 u79 79),Z1360,Z1360⟩,⟨Z2240,Z5662,Z2240,Z2240⟩,⟨Z2999,Z7633,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z784 16),(R Z4236 u79 79),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1502 29),Z5028,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u16 Z2450 16),(R Z5849 u106 106),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u126 Z3305 126),(R Z7732 u64 64),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u84 Z1036 84),Z4551,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1819,(R Z5280 u79 79),Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z6848 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R Z4655 u106 106),Z1108,Z1108⟩,⟨Z1839,Z5433,Z1839,Z1839⟩,⟨(R u84 Z2670 84),Z7084,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3826,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u84 Z1234 84),Z4829,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2083,Z5572,Z2083,Z2083⟩,⟨Z2846,Z7388,Z2846,Z2846⟩⟩,⟨⟨Z536,Z4075,Z536,Z536⟩,⟨Z1404,Z4965,Z1404,Z1404⟩,⟨Z2273,(R Z5710 u106 106),Z2273,Z2273⟩,⟨(R u60 Z3056 60),(R Z7660 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4387,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R Z5218 u79 79),Z1606,Z1606⟩,⟨(R u113 Z2509 113),(R Z6531 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3385,Z7756,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1157,Z4736,Z1157,Z1157⟩,⟨Z1868,Z5460,Z1868,Z1868⟩,⟨Z2744,(R Z7120 u104 104),Z2744,Z2744⟩⟩,⟨⟨Z329,Z3875,Z329,Z329⟩,⟨(R u29 Z1260 29),(R Z4852 u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2161 u10 10),Z5604,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2873,Z7532,Z2873,Z2873⟩⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,⟨(R u60 Z1429 60),Z4986,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2304 45),Z5742,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u126 Z3195 126),Z7678,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u84 Z969 84),Z4455,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5240 u79 79) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6770,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3475,Z7782,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1182,(R Z4773 u79 79),Z1182,Z1182⟩,⟨(R Z1949 u6 6),Z5495,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u126 Z2780 126),Z7158,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u16 Z371 16),Z3996,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1329,(R Z4883 u106 106),Z1329,Z1329⟩,⟨Z2223,Z5638,Z2223,Z2223⟩,⟨(R u113 Z2933 113),Z7588,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z601,(R Z4215 u79 79),Z601,Z601⟩,⟨(R u29 Z1470 29),Z5008,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2386 45),(R Z5797 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3258 u125 125),(R Z7706 u104 104),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4526 u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1789,(R Z5262 u79 79),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z6828 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3534,Z7828,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3767,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1210,Z4808,Z1210,Z1210⟩,⟨(R (R u103 Z2027 103) u104 104),Z5533,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2819 103),Z7346,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4028,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,(R Z4928 u79 79),Z1375,Z1375⟩,⟨Z2244,Z5668,Z2244,Z2244⟩,⟨(R u60 Z3006 60),Z7638,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4250 u79 79),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1555 29),(R Z5041 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2482 u104 104) u110 110),Z5865,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3318,Z7736,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1040 84),Z4570,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1823,(R (R Z5293 u79 79) u106 106),Z1823,Z1823⟩,⟨(R u113 Z2612 113),(R Z6856 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1119 u6 6),Z4675,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1847,Z5438,Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R Z7099 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3830,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u84 Z1238 84),Z4834,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2095 45),Z5587,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2853,(R Z7493 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z542,Z4080,Z542,Z542⟩,⟨Z1409,Z4969,Z1409,Z1409⟩,⟨(R (R Z2289 u106 106) u124 124),Z5716,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u60 Z3066 60),(R Z7664 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4418,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1641,(R Z5224 u79 79),Z1641,Z1641⟩,⟨(R u113 Z2513 113),(R Z6565 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3399,Z7761,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1165,Z4740,Z1165,Z1165⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5468,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u126 Z2762 126),Z7131,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u103 Z336 103),Z3883,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1287 93),Z4858,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,Z5611,Z2198,Z2198⟩,⟨Z2881,(R Z7541 u104 104),Z2881,Z2881⟩⟩,⟨⟨Z573,(R Z4198 u79 79),Z573,Z573⟩,⟨(R u84 Z1441 84),Z4992,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2308 45),Z5756,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z7685,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z979,Z4479,Z979,Z979⟩,⟨Z1730,(R Z5246 u79 79),Z1730,Z1730⟩,⟨(R u49 Z2530 49),Z6808,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,(R Z7799 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨Z1193,(R Z4778 u79 79),Z1193,Z1193⟩,⟨(R u70 Z1969 70),Z5505,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2791,Z7310,Z2791,Z2791⟩⟩,⟨⟨(R u70 Z380 70),Z4006,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1333 u10 10),Z4889,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2230,Z5646,Z2230,Z2230⟩,⟨Z2946,(R Z7597 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z611,(R (R Z4226 u79 79) u106 106),Z611,Z611⟩,⟨(R u29 Z1477 29),Z5015,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z5806,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3263 u125 125),Z7716,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u84 Z1028 84),Z4531,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z1798 103),(R Z5268 u79 79),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2578 49),Z6833,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3545,Z7833,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z185,Z3793,Z185,Z185⟩,⟨Z1217,Z4814,Z1217,Z1217⟩,⟨Z2042,Z5538,Z2042,Z2042⟩,⟨(R u103 Z2823 103),Z7355,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z4034,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨Z1384,(R Z4933 u79 79),Z1384,Z1384⟩,⟨Z2249,Z5675,Z2249,Z2249⟩,⟨Z3038,(R Z7642 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4318,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u29 Z1565 29),Z5047,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),Z6131,(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,⟨Z3327,(R Z7741 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u29 Z1050 29),Z4588,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1827,(R Z5299 u79 79),Z1827,Z1827⟩,⟨(R u113 Z2616 113),(R Z6860 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1082 93),Z4603,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z5420,Z1832,Z1832⟩,⟨(R u60 Z2639 60),Z6869,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3803,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1226 u20 20),Z4820,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2047,Z5547,Z2047,Z2047⟩,⟨(R u103 Z2832 103),(R Z7371 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z519,Z4048,Z519,Z519⟩,⟨Z1393,Z4955,Z1393,Z1393⟩,⟨Z2255,(R Z5692 u106 106),Z2255,Z2255⟩,⟨Z3045,Z7647,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4351,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5210 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),Z6451,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,(R Z7746 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1137 70),Z4696,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1858,Z5448,Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z7112,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z308,Z3859,Z308,Z308⟩,⟨(R u84 Z1244 84),(R Z4842 u106 106),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2133 u106 106),Z5594,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2864 u64 64),(R Z7521 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z558,Z4099,Z558,Z558⟩,⟨Z1414,Z4975,Z1414,Z1414⟩,⟨(R (R Z2294 u106 106) u124 124),Z5724,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7671,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z934 u66 66),Z4430,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5230 u79 79),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u113 Z2518 113),Z6683,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R Z7773 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1172,Z4746,Z1172,Z1172⟩,⟨Z1925,Z5476,Z1925,Z1925⟩,⟨(R u126 Z2771 126),(R Z7146 u104 104),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u16 Z358 16),Z3975,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1307,Z4864,Z1307,Z1307⟩,⟨Z2212,Z5619,Z2212,Z2212⟩,⟨Z2893,(R Z7551 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z584 16),(R Z4206 u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u84 Z1450 84),Z4998,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R Z5770 u106 106),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,⟨(R Z3235 u64 64),Z7691,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z4510,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z5252 u79 79),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R u113 Z2551 113),Z6820,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,(R Z7805 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3759,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1199,Z4800,Z1199,Z1199⟩,⟨(R u103 Z2020 103),(R Z5514 u106 106),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2809,Z7337,Z2809,Z2809⟩⟩,⟨⟨Z406,Z4014,Z406,Z406⟩,⟨(R u74 Z1349 74),Z4900,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2237,Z5657,Z2237,Z2237⟩,⟨(R u126 Z2979 126),(R Z7608 u104 104),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z750,(R Z4233 u79 79),Z750,Z750⟩,⟨(R u93 Z1493 93),Z5023,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5842 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3299,Z7725,Z3299,Z3299⟩⟩,⟨⟨(R u84 Z1033 84),Z4538,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u103 Z1810 103),(R Z5276 u79 79),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2589 49),Z6843,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3563,(R Z7851 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1096,Z4619,Z1096,Z1096⟩,⟨Z1836,Z5426,Z1836,Z1836⟩,⟨(R u84 Z2661 84),(R Z6883 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u70 Z276 70),Z3823,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1231,Z4826,Z1231,Z1231⟩,⟨(R Z2052 u39 39),(R Z5566 u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2841,(R Z7382 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z531,Z4062,Z531,Z531⟩,⟨Z1400,Z4960,Z1400,Z1400⟩,⟨(R u60 Z2259 60),Z5701,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3049 u124 124),Z7653,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4370,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5215 u79 79) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z6485,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,Z7750,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1149,Z4718,Z1149,Z1149⟩,⟨(R Z1865 u104 104),(R Z5457 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2734,Z7116,Z2734,Z2734⟩⟩,⟨⟨(R Z323 u39 39),Z3864,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1251,Z4848,Z1251,Z1251⟩,⟨(R Z2158 u10 10),(R Z5601 u106 106),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2868,Z7525,Z2868,Z2868⟩⟩,⟨⟨Z562,Z4105,Z562,Z562⟩,⟨(R u60 Z1420 60),Z4981,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2301 45),(R Z5737 u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7675,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4451,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5236 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6746,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3469,Z7777,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1179,(R Z4770 u79 79),Z1179,Z1179⟩,⟨(R Z1946 u6 6),(R Z5490 u106 106),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u126 Z2775 126),(R Z7150 u104 104),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u16 Z362 16),(R Z3984 u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1322,Z4871,Z1322,Z1322⟩,⟨Z2219,(R Z5633 u106 106),Z2219,Z2219⟩,⟨(R u113 Z2921 113),(R Z7570 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z594 74),(R Z4211 u79 79),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R Z1462 u124 124),(R Z5005 u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2382,Z5782,Z2382,Z2382⟩,⟨Z3244,Z7698,Z3244,Z3244⟩⟩,⟨⟨(R u84 Z1021 84),Z4516,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1765,(R Z5258 u79 79),Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6824,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3530,(R Z7810 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z172,Z3763,Z172,Z172⟩,⟨Z1204,Z4804,Z1204,Z1204⟩,⟨(R (R u103 Z2024 103) u104 104),Z5520,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2813 u39 39),(R Z7342 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4023 u106 106),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1368,(R Z4925 u79 79),Z1368,Z1368⟩,⟨Z2241,Z5663,Z2241,Z2241⟩,⟨(R u60 Z3000 60),(R Z7635 u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4238 u79 79),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1505 29),(R Z5036 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2453 16),Z5853,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R u126 Z3306 126),(R Z7733 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u84 Z1037 84),Z4552,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1820,(R Z5281 u79 79),Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z6849,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1116 u6 6),(R Z4656 u106 106),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1842,Z5434,Z1842,Z1842⟩,⟨(R u84 Z2673 84),Z7085,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3827,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1235,(R Z4831 u106 106),Z1235,Z1235⟩,⟨(R u45 Z2084 45),Z5573,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2847,Z7390,Z2847,Z2847⟩⟩,⟨⟨Z537,Z4077,Z537,Z537⟩,⟨Z1406,Z4966,Z1406,Z1406⟩,⟨Z2275,Z5711,Z2275,Z2275⟩,⟨(R u60 Z3060 60),(R Z7661 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z883,Z4402,Z883,Z883⟩,⟨(R u16 Z1623 16),(R Z5221 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2510 113),Z6533,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3388,Z7757,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1158,Z4737,Z1158,Z1158⟩,⟨(R Z1869 u104 104),Z5463,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2747,Z7123,Z2747,Z2747⟩⟩,⟨⟨(R u103 Z330 103),Z3880,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1278,Z4853,Z1278,Z1278⟩,⟨(R Z2162 u10 10),Z5607,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2875,Z7533,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z570 16),(R Z4194 u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1432 60),Z4987,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2305 45),Z5743,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),Z7680,(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u84 Z970 84),Z4466,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5241 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6771 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3488,Z7789,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1183,(R Z4774 u79 79),Z1183,Z1183⟩,⟨(R Z1950 u6 6),Z5498,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2783,Z7159,Z2783,Z2783⟩⟩,⟨⟨Z372,Z3998,Z372,Z372⟩,⟨(R Z1330 u10 10),(R Z4884 u106 106),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2224,Z5639,Z2224,Z2224⟩,⟨(R u113 Z2934 113),(R Z7589 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4216 u79 79),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u29 Z1473 29),Z5011,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),(R Z5798 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3259 u125 125),(R Z7709 u104 104),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4527 u106 106),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1791 u39 39),(R Z5263 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2575,Z6829,Z2575,Z2575⟩,⟨Z3536,(R Z7829 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z176,Z3769,Z176,Z176⟩,⟨Z1211,Z4809,Z1211,Z1211⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5535 u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2820,Z7348,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z452 65),Z4030,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,(R (R Z4930 u79 79) u106 106),Z1380,Z1380⟩,⟨(R u60 Z2245 60),Z5671,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3009 60),Z7639,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4251 u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1556 29),Z5042,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z5989,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,⟨Z3319,Z7737,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1041 84),Z4571,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1824,(R (R Z5294 u79 79) u106 106),Z1824,Z1824⟩,⟨(R u113 Z2613 113),(R Z6857 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1121 u6 6),Z4679,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1848,Z5439,Z1848,Z1848⟩,⟨Z2705,Z7107,Z2705,Z2705⟩⟩,⟨⟨(R u70 (R Z296 u66 66) 70),Z3831,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u84 Z1239 84),Z4837,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 Z2096 45),Z5588,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2856,(R Z7504 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z546,Z4082,Z546,Z546⟩,⟨Z1410,Z4970,Z1410,Z1410⟩,⟨(R Z2290 u106 106),(R Z5718 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u60 Z3067 60),(R Z7665 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4422,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1650,(R Z5225 u79 79),Z1650,Z1650⟩,⟨(R u113 Z2514 113),Z6573,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3403,(R Z7769 u104 104),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3679,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,Z4741,Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z5469,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z7132,Z2763,Z2763⟩⟩,⟨⟨(R u103 Z342 103),Z3884,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1292 93),Z4859,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z5612,Z2199,Z2199⟩,⟨Z2884,(R Z7542 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z574,(R Z4199 u79 79),Z574,Z574⟩,⟨Z1442,Z4993,Z1442,Z1442⟩,⟨(R u45 Z2312 45),Z5757,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R Z7687 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z980,Z4494,Z980,Z980⟩,⟨Z1735,(R Z5247 u79 79),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6809,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3498,(R Z7801 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z154,Z3737,Z154,Z154⟩,⟨Z1195,(R Z4779 u79 79),Z1195,Z1195⟩,⟨(R (R Z1971 u104 104) u110 110),Z5509,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2792,(R Z7312 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u70 Z382 70),Z4007,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u74 Z1336 74),Z4890,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2232,Z5649,Z2232,Z2232⟩,⟨(R u60 Z2950 60),Z7598,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4227 u79 79) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1478 29),Z5016,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5807,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u126 Z3292 126),(R Z7717 u64 64),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u84 Z1029 84),Z4532,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1799,(R (R Z5270 u79 79) u106 106),Z1799,Z1799⟩,⟨(R u49 Z2579 49),Z6839,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3546,Z7835,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3794,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1221,Z4815,Z1221,Z1221⟩,⟨Z2043,Z5541,Z2043,Z2043⟩,⟨(R u103 Z2827 103),Z7356,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),Z4035,(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,⟨Z1385,(R Z4936 u79 79),Z1385,Z1385⟩,⟨(R u60 Z2250 60),Z5676,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3041,Z7643,Z3041,Z3041⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4327,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u29 Z1566 29),Z5050,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z6251,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,(R Z7742 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4595 u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,(R Z5302 u79 79),Z1828,Z1828⟩,⟨(R u113 Z2617 113),(R Z6861 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1083 93),Z4604,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z5421,Z1833,Z1833⟩,⟨(R u60 Z2645 60),Z6870,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3806,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u84 Z1228 84),Z4821,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2048,Z5550,Z2048,Z2048⟩,⟨(R u103 Z2833 103),(R Z7372 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z522,(R Z4054 u79 79),Z522,Z522⟩,⟨Z1394,Z4956,Z1394,Z1394⟩,⟨(R u60 Z2256 60),Z5693,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3046 u124 124),Z7648,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4352,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5211 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),(R Z6461 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3353,(R (R Z7747 u64 64) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3651,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u70 Z1140 70),Z4706,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1859,Z5449,Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z7113,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z314,Z3860,Z314,Z314⟩,⟨(R u84 Z1245 84),Z4843,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2144,Z5597,Z2144,Z2144⟩,⟨(R Z2865 u64 64),Z7522,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4102,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1416,Z4978,Z1416,Z1416⟩,⟨(R u45 Z2297 45),(R Z5732 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7672 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z936,Z4432,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5231 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6738,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R Z7774 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1173,Z4747,Z1173,Z1173⟩,⟨Z1930,Z5477,Z1930,Z1930⟩,⟨Z2772,(R Z7147 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z359,Z3976,Z359,Z359⟩,⟨Z1309,Z4867,Z1309,Z1309⟩,⟨Z2214,Z5620,Z2214,Z2214⟩,⟨(R u49 Z2895 49),Z7559,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z585,(R Z4207 u79 79),Z585,Z585⟩,⟨Z1451,Z5001,Z1451,Z1451⟩,⟨(R u45 Z2330 45),(R Z5773 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,Z7692,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1018 84),Z4513,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1761 u66 66),(R Z5253 u79 79),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2552 113),(R Z6821 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,(R Z7806 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3760,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1200,Z4801,Z1200,Z1200⟩,⟨(R u103 Z2021 103),Z5515,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2810 u39 39),Z7338,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u1 Z420 1),Z4015,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u74 Z1353 74),(R Z4922 u79 79),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2238,Z5658,Z2238,Z2238⟩,⟨(R u126 Z2990 126),(R Z7617 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4234 u79 79),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z5024,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨Z2435,(R Z5843 u106 106),Z2435,Z2435⟩,⟨Z3300,Z7727,Z3300,Z3300⟩⟩,⟨⟨(R u84 Z1034 84),Z4539,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1815,(R (R Z5278 u79 79) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z6845,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3564,(R Z7852 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1099,Z4620,Z1099,Z1099⟩,⟨Z1837,Z5427,Z1837,Z1837⟩,⟨(R u84 Z2664 84),Z7056,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u70 Z277 70),Z3824,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z1232 84),Z4827,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2053 u39 39),(R Z5567 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2843,Z7383,Z2843,Z2843⟩⟩,⟨⟨Z533,Z4066,Z533,Z533⟩,⟨Z1401,Z4961,Z1401,Z1401⟩,⟨(R u60 Z2261 60),Z5704,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3050 u124 124),Z7654,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5216 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6515,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,(R Z7753 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3658,Z88,Z88⟩,⟨Z1154,Z4719,Z1154,Z1154⟩,⟨(R Z1866 u104 104),Z5458,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2737,(R Z7117 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R Z324 u39 39),Z3866,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1254,Z4849,Z1254,Z1254⟩,⟨(R Z2159 u10 10),Z5602,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2870,Z7527,Z2870,Z2870⟩⟩,⟨⟨(R Z563 u79 79),Z4107,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 Z1423 60),Z4982,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2302 45),Z5738,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7676,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z967 84),Z4452,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5237 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6747 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3470,Z7778,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,(R Z4771 u79 79),Z1180,Z1180⟩,⟨(R Z1947 u6 6),(R Z5493 u106 106),(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨(R u126 Z2777 126),(R (R Z7151 u64 64) u104 104),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z363,Z3990,Z363,Z363⟩,⟨Z1325,Z4872,Z1325,Z1325⟩,⟨Z2220,(R Z5634 u106 106),Z2220,Z2220⟩,⟨(R u113 Z2927 113),Z7576,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z595 74),(R Z4212 u79 79),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u29 Z1468 29),Z5006,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z5785,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3245,Z7699,Z3245,Z3245⟩⟩,⟨⟨(R u84 Z1022 84),Z4519,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1787 u39 39),(R Z5259 u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),Z6825,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,(R Z7822 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3764,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1205,(R Z4806 u106 106),Z1205,Z1205⟩,⟨(R (R u103 Z2025 103) u104 104),Z5527,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2816 103),Z7343,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4024 u106 106),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1369,(R Z4926 u79 79),Z1369,Z1369⟩,⟨Z2242,Z5666,Z2242,Z2242⟩,⟨(R u60 Z3004 60),Z7636,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4239 u79 79),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1553,(R Z5037 u106 106),Z1553,Z1553⟩,⟨(R Z2456 u64 64),Z5856,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3310,Z7734,Z3310,Z3310⟩⟩,⟨⟨(R u84 Z1038 84),Z4566,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1821,(R Z5284 u79 79),Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6850,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1117,(R Z4659 u106 106),Z1117,Z1117⟩,⟨Z1844,(R Z5436 u106 106),Z1844,Z1844⟩,⟨(R Z2675 u124 124),(R Z7087 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3828,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1236,Z4832,Z1236,Z1236⟩,⟨(R u45 Z2089 45),Z5577,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2850,(R Z7397 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z538,Z4078,Z538,Z538⟩,⟨Z1407,Z4967,Z1407,Z1407⟩,⟨Z2277,Z5712,Z2277,Z2277⟩,⟨(R u60 Z3061 60),(R Z7662 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z900,Z4403,Z900,Z900⟩,⟨(R Z1628 u64 64),(R Z5222 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2511 113),Z6535,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3390,(R Z7758 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1160,Z4738,Z1160,Z1160⟩,⟨(R Z1870 u104 104),Z5464,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2750,Z7128,Z2750,Z2750⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨(R u93 Z1281 93),Z4854,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z5608,Z2189,Z2189⟩,⟨Z2877,(R Z7539 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z571 16),(R Z4195 u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1434 u20 20),Z4990,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2306 45),Z5746,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z7682,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u84 Z971 84),Z4470,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1712,(R Z5242 u79 79),Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6796,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,(R Z7797 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,(R Z4775 u79 79),Z1187,Z1187⟩,⟨(R u70 Z1957 70),Z5499,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2787,Z7165,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z373 16),Z4002,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R Z1331 u10 10),(R Z4885 u106 106),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2225,Z5642,Z2225,Z2225⟩,⟨(R u113 Z2939 113),Z7590,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z606 74),(R Z4219 u79 79),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u29 Z1474 29),Z5012,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R Z5801 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3260 u125 125),(R Z7710 u104 104),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4528 u106 106),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 Z1796 103),(R Z5264 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2576 49),Z6830,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3538,Z7830,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3773,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1215,Z4812,Z1215,Z1215⟩,⟨(R u103 Z2029 103),Z5536,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2821 103),Z7353,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z4031,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨Z1382,(R Z4931 u79 79),Z1382,Z1382⟩,⟨Z2246,(R Z5673 u106 106),Z2246,Z2246⟩,⟨Z3018,Z7640,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z796 16),(R Z4252 u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1557 29),Z5043,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z5993,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3320,Z7738,Z3320,Z3320⟩⟩,⟨⟨Z1042,Z4572,Z1042,Z1042⟩,⟨Z1825,(R (R Z5297 u79 79) u106 106),Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R Z6858 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1124 70),Z4691,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1852,Z5442,Z1852,Z1852⟩,⟨(R u113 Z2708 113),Z7108,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z3835,Z300,Z300⟩,⟨(R u84 Z1240 84),Z4838,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2121 109),Z5589,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2859,Z7512,Z2859,Z2859⟩⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,⟨Z1411,(R Z4972 u106 106),Z1411,Z1411⟩,⟨(R (R Z2291 u106 106) u124 124),Z5719,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u60 Z3068 60),(R (R Z7666 u64 64) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u84 Z920 84),Z4425,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5226 u79 79),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u113 Z2515 113),(R Z6649 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3422,(R Z7770 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1169,Z4742,Z1169,Z1169⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5472,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2764,(R Z7137 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u103 Z345 103),Z3885,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),(R Z4861 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z5613,Z2209,Z2209⟩,⟨(R Z2889 u104 104),(R Z7543 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z575,(R Z4200 u79 79),Z575,Z575⟩,⟨(R u84 Z1444 84),(R Z4995 u106 106),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2318 109),Z5760,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3232 u64 64),Z7688,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z982,Z4495,Z982,Z982⟩,⟨Z1736,(R Z5248 u79 79),Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z6810 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3500,(R (R Z7802 u64 64) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3739,Z159,Z159⟩,⟨Z1196,(R Z4780 u79 79),Z1196,Z1196⟩,⟨(R u103 Z2015 103),Z5510,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,Z7323,Z2796,Z2796⟩⟩,⟨⟨Z385,Z4008,Z385,Z385⟩,⟨(R u74 Z1341 74),Z4893,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2233,Z5653,Z2233,Z2233⟩,⟨(R u60 Z2960 60),Z7599,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4228 u79 79) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),Z5017,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),Z5810,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u126 Z3293 126),Z7719,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u84 Z1030 84),Z4534,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1800,(R Z5271 u79 79),Z1800,Z1800⟩,⟨(R u49 Z2586 49),(R Z6840 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3547,Z7844,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3795,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1222 u20 20),Z4816,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2044,Z5542,Z2044,Z2044⟩,⟨Z2828,Z7357,Z2828,Z2828⟩⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,⟨Z1388,Z4952,Z1388,Z1388⟩,⟨(R u60 Z2252 60),Z5679,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3042,(R Z7644 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4335,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨(R u29 Z1567 29),Z5053,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2491 49),Z6255,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3335,(R Z7743 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4596 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1829,(R Z5303 u79 79),Z1829,Z1829⟩,⟨Z2628,(R (R Z6862 u64 64) u104 104),Z2628,Z2628⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39006 ok39006)
