import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s11146 : Store4 := (node (node (node (node (node (lf 1106053) (lf 7449665551) (lf 100067101294636) (lf 1106053)) (node (lf 99516339626117) (lf 123160269340830) (lf 1753174) (lf 99516339626117)) (node (lf 35736342732825) (lf 3473693) (lf 16510550200) (lf 35736342732825)) (node (lf 106115288703129) (lf 9297942723055982067736) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 11208417415) (lf 9076770979996205891734) (lf 100067235512366) (lf 11208417415)) (node (lf 100615582834823) (lf 15906676901) (lf 85221681004558) (lf 100615582834823)) (node (lf 126456052375686) (lf 3408183) (lf 126456052375686) (lf 126456052375686)) (node (lf 4362575901) (lf 123155503644696) (lf 4362575901) (lf 4362575901))) (node (node (lf 13758472325) (lf 1827027) (lf 117659824472116) (lf 13758472325)) (node (lf 119309428007061) (lf 16040960209) (lf 135249057284104) (lf 119309428007061)) (node (lf 130303739076749) (lf 3490135) (lf 130303739076749) (lf 130303739076749)) (node (lf 1564735) (lf 105563585773596) (lf 1564735) (lf 1564735))) (node (node (lf 12013707411) (lf 15101304989) (lf 1572928) (lf 12013707411)) (node (lf 990878240020267148) (lf 1139548161054703804) (lf 90163174998048) (lf 990878240020267148)) (node (lf 11363464594523139899412) (lf 7526974227183351070744) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12953567416) (lf 100066161770526) (lf 12953567416) (lf 12953567416)))) (node (node (node (lf 1204363) (lf 1843409) (lf 117659287601196) (lf 1204363)) (node (lf 7822230220957885309074) (lf 1013431976714764496) (lf 116561923440716) (lf 7822230220957885309074)) (node (lf 3557138469) (lf 3408159) (lf 3557138469) (lf 3557138469)) (node (lf 516147) (lf 9297969744653746339864) (lf 516147) (lf 516147))) (node (node (lf 10268778629) (lf 123709622509721) (lf 117659421818926) (lf 10268778629)) (node (lf 100615985488007) (lf 16040911047) (lf 10402267168) (lf 100615985488007)) (node (lf 319497) (lf 3391803) (lf 319497) (lf 319497)) (node (lf 4094009373) (lf 7526983236581629083676) (lf 4094009373) (lf 4094009373))) (node (node (lf 7527046286980775231620) (lf 6510321741) (lf 117659824472116) (lf 7527046286980775231620)) (node (lf 237595) (lf 139104664330421) (lf 118757188173844) (lf 237595)) (node (lf 1062952877763674252) (lf 3473761) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 4228309023) (lf 116558702215196) (lf 4228309023) (lf 4228309023))) (node (node (lf 1220629) (lf 14832738461) (lf 116561118134336) (lf 1220629)) (node (lf 86441664369572614550798350) (lf 1024097) (lf 16509173792) (lf 86441664369572614550798350)) (node (lf 1387141674136010772) (lf 6641539518842936737816) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 630859) (lf 7896071241543333707806) (lf 630859) (lf 630859)))) (node (node (node (lf 11074117765) (lf 14430134419) (lf 116559775957036) (lf 11074117765)) (node (lf 47830836387863) (lf 123709823844560) (lf 138552693194836) (lf 47830836387863)) (node (lf 125355869642884) (lf 3457325) (lf 125355869642884) (lf 125355869642884)) (node (lf 1564861) (lf 8265006119719660945432) (lf 1564861) (lf 1564861))) (node (node (lf 7453250302387237781643) (lf 119311374647448) (lf 117659421818926) (lf 7453250302387237781643)) (node (lf 7896026205551489900690) (lf 16040960235) (lf 130850138996768) (lf 7896026205551489900690)) (node (lf 401417) (lf 3440973) (lf 401417) (lf 401417)) (node (lf 12953559213) (lf 86871887822876) (lf 12953559213) (lf 12953559213))) (node (node (lf 10671480967) (lf 8389369941) (lf 117659958689846) (lf 10671480967)) (node (lf 1269907) (lf 135805928128694) (lf 1062930883168043028) (lf 1269907)) (node (lf 3288719405) (lf 3416479) (lf 3288719405) (lf 3288719405)) (node (lf 12953575583) (lf 1277980) (lf 12953575583) (lf 12953575583))) (node (node (lf 46732801187861) (lf 794719) (lf 138551351017536) (lf 46732801187861)) (node (lf 999903581552459926) (lf 3449251) (lf 747687701318516772) (lf 999903581552459926)) (node (lf 6936804533563976614036) (lf 8264852997332330070040) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100344827939109294114947084) (lf 1294366) (lf 100344827939109294114947084) (lf 100344827939109294114947084)))) (node (node (node (lf 9597689991) (lf 9003002018649834406036) (lf 98967723868206) (lf 9597689991)) (node (lf 100615582834835) (lf 1990887) (lf 85221278220296) (lf 100615582834835)) (node (lf 100617059360903) (lf 3473717) (lf 100617059360903) (lf 100617059360903)) (node (lf 1400987) (lf 1245208) (lf 1400987) (lf 1400987))) (node (node (lf 11610988683) (lf 1007699) (lf 105565196386356) (lf 11610988683)) (node (lf 1261025489527668744) (lf 16980484331) (lf 114359611818032) (lf 1261025489527668744)) (node (lf 90671650296583557193433100) (lf 3391829) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16980091061) (lf 98966515908636) (lf 16980091061) (lf 16980091061))) (node (node (lf 13959807116) (lf 8389369885) (lf 138550679928886) (lf 13959807116)) (node (lf 85837127663781805736280084) (lf 2056435) (lf 134150485311510) (lf 85837127663781805736280084)) (node (lf 12282405043) (lf 3383707) (lf 12282405043) (lf 12282405043)) (node (lf 11806208975238779502624) (lf 138548935098396) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 86321931657349) (lf 778271) (lf 117661971955796) (lf 86321931657349)) (node (lf 53328528793629) (lf 3424537) (lf 135250936463396) (lf 53328528793629)) (node (lf 135802102669479) (lf 94568200896536) (lf 135802102669479) (lf 135802102669479)) (node (lf 8707854109071898132620) (lf 123155906297886) (lf 8707854109071898132620) (lf 8707854109071898132620))))) (node (node (node (node (lf 1204357) (lf 6510223437) (lf 100067101294636) (lf 1204357)) (node (lf 117108525670533) (lf 1843297) (lf 138553498501216) (lf 117108525670533)) (node (lf 53328528777241) (lf 3490077) (lf 53328528777241) (lf 53328528777241)) (node (lf 864792845495992472) (lf 95667712540696) (lf 864792845495992472) (lf 864792845495992472))) (node (node (lf 13356032135) (lf 9076798002144061472918) (lf 7527136368864564609070) (lf 13356032135)) (node (lf 100615985488019) (lf 16443547845) (lf 82471626735638) (lf 100615985488019)) (node (lf 1035927981531652230) (lf 3424567) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4094074925) (lf 138548666662936) (lf 4094074925) (lf 4094074925))) (node (node (lf 11611119757) (lf 1827019) (lf 123157382692916) (lf 11611119757)) (node (lf 119309428007049) (lf 1949932) (lf 7674584199774221926408) (lf 119309428007049)) (node (lf 846771849111306380) (lf 3359067) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 4362592303) (lf 7896071240443822080028) (lf 4362592303) (lf 4362592303))) (node (node (lf 14161191059) (lf 16980353237) (lf 7822338327135587500096) (lf 14161191059)) (node (lf 990895282651873428) (lf 1139548161054572732) (lf 135250936365088) (lf 990895282651873428)) (node (lf 1387141674136125476) (lf 8264843990133075312664) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 12953551032) (lf 100066161770526) (lf 12953551032) (lf 12953551032)))) (node (node (node (lf 80273610948740) (lf 5839167571) (lf 123156845821996) (lf 80273610948740)) (node (lf 7822230220957885309060) (lf 123709958095064) (lf 117661435084876) (lf 7822230220957885309060)) (node (lf 99517413499013) (lf 3440927) (lf 99517413499013) (lf 99517413499013)) (node (lf 417835) (lf 100065759117336) (lf 417835) (lf 417835))) (node (node (lf 83572078723204) (lf 123709622493337) (lf 138550143057966) (lf 83572078723204)) (node (lf 118208171532423) (lf 16040911015) (lf 108859906113568) (lf 118208171532423)) (node (lf 3288637449) (lf 3408193) (lf 3288637449) (lf 3288637449)) (node (lf 8389107757) (lf 7895918118056491204636) (lf 8389107757) (lf 8389107757))) (node (node (lf 1171471) (lf 8389402717) (lf 138550545711156) (lf 1171471)) (node (lf 253979) (lf 1135041812513849524) (lf 134150350962708) (lf 253979)) (node (lf 1062952877763625100) (lf 3514795) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 4228243487) (lf 117658213859356) (lf 4228243487) (lf 4228243487))) (node (node (lf 29139004497941) (lf 16980353181) (lf 9298122889031309770816) (lf 29139004497941)) (node (lf 86441664369572064459407374) (lf 1024065) (lf 14497021984) (lf 86441664369572064459407374)) (node (lf 134702591025317) (lf 7084261376612771282968) (lf 134702591025317) (lf 134702591025317)) (node (lf 128656552321162) (lf 8265006123018195828766) (lf 128656552321162) (lf 128656552321162)))) (node (node (node (lf 13221601413) (lf 1531274456545771540) (lf 117659287601196) (lf 13221601413)) (node (lf 47832447000599) (lf 1892581) (lf 138552827412566) (lf 47832447000599)) (node (lf 125356406513796) (lf 3522861) (lf 125356406513796) (lf 125356406513796)) (node (lf 1548459) (lf 9298023787849274884120) (lf 1548459) (lf 1548459))) (node (node (lf 1155085) (lf 123159866687640) (lf 138550143057966) (lf 1155085)) (node (lf 7896026205551489900678) (lf 15906726091) (lf 90168208261156) (lf 7896026205551489900678)) (node (lf 3154485291) (lf 3457357) (lf 3154485291) (lf 3154485291)) (node (lf 12953559197) (lf 94568469331996) (lf 12953559197) (lf 12953559197))) (node (node (lf 11745222791) (lf 6241820701) (lf 1490998) (lf 11745222791)) (node (lf 1269899) (lf 135805122822326) (lf 118757322391574) (lf 1269899)) (node (lf 35737416622125) (lf 3441021) (lf 35737416622125) (lf 35737416622125)) (node (lf 12819292335) (lf 112160655638556) (lf 12819292335) (lf 12819292335))) (node (node (lf 117108257235091) (lf 6510338079) (lf 116561923440716) (lf 117108257235091)) (node (lf 999903581552459918) (lf 3514795) (lf 7674593222366639472676) (lf 999903581552459918)) (node (lf 9002857885867424759956) (lf 86871619387416) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130305886871693) (lf 112160789856286) (lf 130305886871693) (lf 130305886871693)))) (node (node (node (lf 11208302727) (lf 1761367) (lf 9297969756748374245422) (lf 11208302727)) (node (lf 87421443301511) (lf 1990891) (lf 738675560167014408) (lf 87421443301511)) (node (lf 100067236438150) (lf 3506485) (lf 100067236438150) (lf 100067236438150)) (node (lf 9224227824150015983770) (lf 112160387203096) (lf 9224227824150015983770) (lf 9224227824150015983770))) (node (node (lf 13758472331) (lf 104576584825608356753915930) (lf 105565196386356) (lf 13758472331)) (node (lf 101715094462601) (lf 16980484301) (lf 130852286480432) (lf 101715094462601)) (node (lf 90673421238059478307651596) (lf 3424597) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12684992669) (lf 98966515908636) (lf 12684992669) (lf 12684992669))) (node (node (lf 13959807112) (lf 15101305045) (lf 112163071557696) (lf 13959807112)) (node (lf 85837127663781805736280076) (lf 2072701) (lf 135254426959894) (lf 85837127663781805736280076)) (node (lf 12282388627) (lf 5829873772398985314328) (lf 12282388627) (lf 12282388627)) (node (lf 106115624304824) (lf 94568603549726) (lf 106115624304824) (lf 106115624304824))) (node (node (lf 99516339658901) (lf 15101321431) (lf 138552693194836) (lf 99516339658901)) (node (lf 35736342749209) (lf 3375389) (lf 936849888569327652) (lf 35736342749209)) (node (lf 106115288719541) (lf 6641611576436974796824) (lf 106115288719541) (lf 106115288719541)) (node (lf 8707854109071898083468) (lf 138549069316126) (lf 8707854109071898083468) (lf 8707854109071898083468))))) (node (node (node (node (lf 1138823) (lf 15101206733) (lf 105564659515436) (lf 1138823)) (node (lf 117110136348821) (lf 6510223393) (lf 1835104) (lf 117110136348821)) (node (lf 53330676293661) (lf 3522845) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717040857240) (lf 98966247473176) (lf 101717040857240) (lf 101717040857240))) (node (node (lf 1122313) (lf 123709622509781) (lf 9298023799943902789678) (lf 1122313)) (node (lf 118208171532435) (lf 16443547813) (lf 90170355646496) (lf 118208171532435)) (node (lf 319525) (lf 3506487) (lf 319525) (lf 319525)) (node (lf 4094074909) (lf 7084261378811794538524) (lf 4094074909) (lf 4094074909))) (node (node (lf 13758603405) (lf 9224371956932425629850) (lf 1474612) (lf 13758603405)) (node (lf 828746454143238280) (lf 1933520) (lf 972867688592605192) (lf 828746454143238280)) (node (lf 1062952877763674276) (lf 3375457) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 4362592287) (lf 8265006121918684200988) (lf 4362592287) (lf 4362592287))) (node (node (lf 14161207443) (lf 14832803997) (lf 7896125303430559924288) (lf 14161207443)) (node (lf 990895282651873420) (lf 1139548160517701820) (lf 91262686642208) (lf 990895282651873420)) (node (lf 1387141674136125460) (lf 9297861658262689251352) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 125358554259588) (lf 105563719991326) (lf 125358554259588) (lf 125358554259588)))) (node (node (node (lf 11074084997) (lf 14430150867) (lf 1409068) (lf 11074084997)) (node (lf 1237015) (lf 123709958095056) (lf 138552156323916) (lf 1237015)) (node (lf 98967590576260) (lf 3375405) (lf 98967590576260) (lf 98967590576260)) (node (lf 1007667) (lf 105563317338136) (lf 1007667) (lf 1007667))) (node (node (lf 9597722763) (lf 123159866687700) (lf 1425454) (lf 9597722763)) (node (lf 118209782210711) (lf 16577781927) (lf 114357464334368) (lf 118209782210711)) (node (lf 401445) (lf 3547567) (lf 401445) (lf 401445)) (node (lf 8389107741) (lf 8264852999531353325596) (lf 8389107741) (lf 8389107741))) (node (node (lf 3154370575) (lf 6510321693) (lf 105565330604086) (lf 3154370575)) (node (lf 1286299) (lf 1103514964915290292) (lf 738671705970737172) (lf 1286299)) (node (lf 855780147877691534) (lf 3482023) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12953575607) (lf 123155772080156) (lf 12953575607) (lf 12953575607))) (node (node (lf 46731190542357) (lf 1826911) (lf 117660629778496) (lf 46731190542357)) (node (lf 855771350710796430) (lf 8389402689) (lf 16510287904) (lf 855771350710796430)) (node (lf 134702591025301) (lf 86871619387416) (lf 134702591025301) (lf 134702591025301)) (node (lf 59928820162629) (lf 105563719991326) (lf 59928820162629) (lf 59928820162629)))) (node (node (node (lf 11074183301) (lf 1531274456545656852) (lf 138550008840236) (lf 11074183301)) (node (lf 47832447049751) (lf 1925349) (lf 138553498501216) (lf 47832447049751)) (node (lf 1026919682631049348) (lf 3391797) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1548443) (lf 105563317338136) (lf 1548443) (lf 1548443))) (node (node (lf 42334217805837) (lf 123159866671256) (lf 100067638165556) (lf 42334217805837)) (node (lf 1253401) (lf 1941613) (lf 91269867372582) (lf 1253401)) (node (lf 11745468587) (lf 3539277) (lf 11745468587) (lf 11745468587)) (node (lf 16980123837) (lf 9297942725255005323292) (lf 16980123837) (lf 16980123837))) (node (node (lf 11745353871) (lf 8389369933) (lf 112162400469046) (lf 11745353871)) (node (lf 1286173) (lf 1024123) (lf 972867689532129302) (lf 1286173)) (node (lf 4362477613) (lf 3473789) (lf 4362477613) (lf 4362477613)) (node (lf 12819292319) (lf 116558702215196) (lf 12819292319) (lf 12819292319))) (node (node (lf 99516339626131) (lf 778327) (lf 138552156323916) (lf 99516339626131)) (node (lf 18144022470681) (lf 3547567) (lf 972868789983297572) (lf 18144022470681)) (node (lf 1396149973036711958) (lf 7084324427007554584600) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 8707854109071898132676) (lf 116558836432926) (lf 8707854109071898132676) (lf 8707854109071898132676)))) (node (node (node (lf 13355786375) (lf 1540282755446358038) (lf 98967723868206) (lf 13355786375)) (node (lf 100615985504407) (lf 133056612319460) (lf 747682759421771784) (lf 100615985504407)) (node (lf 126456052433063) (lf 3522869) (lf 126456052433063) (lf 126456052433063)) (node (lf 1548349) (lf 116558433779736) (lf 1548349) (lf 1548349))) (node (node (lf 10537246853) (lf 1827037) (lf 112162266251316) (lf 10537246853)) (node (lf 119309428007063) (lf 16980484269) (lf 1098960781577469960) (lf 119309428007063)) (node (lf 90673421238057828838834188) (lf 3539285) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16980091053) (lf 100066027552796) (lf 16980091053) (lf 16980091053))) (node (node (lf 13959790728) (lf 15101305037) (lf 123158187999296) (lf 13959790728)) (node (lf 85837127663780156267462668) (lf 14020088513050138345532) (lf 135256306008086) (lf 85837127663780156267462668)) (node (lf 16308953267) (lf 7084252369413516525592) (lf 16308953267) (lf 16308953267)) (node (lf 106115624304824) (lf 95668115193886) (lf 106115624304824) (lf 106115624304824))) (node (node (lf 117108525703317) (lf 15101321375) (lf 1736788) (lf 117108525703317)) (node (lf 53328528793625) (lf 3391773) (lf 1107999868548939812) (lf 53328528793625)) (node (lf 101717107974297) (lf 7084333434206809341976) (lf 101717107974297) (lf 101717107974297)) (node (lf 5436399631) (lf 98967589650476) (lf 5436399631) (lf 5436399631))))) (node (node (node (node (lf 1204359) (lf 1712333) (lf 105564659515436) (lf 1204359)) (node (lf 7822122132367603810436) (lf 12986944728738600452128) (lf 2064508) (lf 7822122132367603810436)) (node (lf 53330676293657) (lf 3359007) (lf 53330676293657) (lf 53330676293657)) (node (lf 105565532897432) (lf 7527082313574408159256) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 10268778631) (lf 119311441764505) (lf 105564793733166) (lf 10268778631)) (node (lf 118209782145171) (lf 15369543845) (lf 91269867290656) (lf 118209782145171)) (node (lf 401447) (lf 3359035) (lf 401447) (lf 401447)) (node (lf 8389107765) (lf 86871887822876) (lf 8389107765) (lf 8389107765))) (node (node (lf 13758734477) (lf 6510321749) (lf 112162266251316) (lf 13758734477)) (node (lf 972861642219094152) (lf 16443662547) (lf 972868788104249352) (lf 972861642219094152)) (node (lf 1062944631225090188) (lf 3408225) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 4228309039) (lf 105563585773596) (lf 4228309039) (lf 4228309039))) (node (node (lf 7748434236364146507923) (lf 16980353229) (lf 112163071557696) (lf 7748434236364146507923)) (node (lf 86441664369572614550798358) (lf 9335178535360133824700) (lf 135251070599200) (lf 86441664369572614550798358)) (node (lf 11363464594523139899412) (lf 85772107743256) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 126458200121478) (lf 7527136360068471586846) (lf 126458200121478) (lf 126458200121478)))) (node (node (node (lf 10000375941) (lf 14295916691) (lf 112161729380396) (lf 10000375941)) (node (lf 30238650343447) (lf 123709958062288) (lf 123159530176596) (lf 30238650343447)) (node (lf 125356406571173) (lf 3440941) (lf 125356406571173) (lf 125356406571173)) (node (lf 94905178124558540946620442) (lf 7896071238244798824472) (lf 94905178124558540946620442) (lf 94905178124558540946620442))) (node (node (lf 13624254603) (lf 1008925627905638552) (lf 112161863598126) (lf 13624254603)) (node (lf 7895918115861830975622) (lf 15503777959) (lf 129752774836256) (lf 7895918115861830975622)) (node (lf 303113) (lf 3391821) (lf 303113) (lf 303113)) (node (lf 12953559221) (lf 9297870667660967264284) (lf 12953559221) (lf 12953559221))) (node (node (lf 10671480971) (lf 6241820749) (lf 116560447045686) (lf 10671480971)) (node (lf 1302683) (lf 1135041811574325428) (lf 1098968478964285460) (lf 1302683)) (node (lf 1071961176664260750) (lf 3449251) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12953575599) (lf 138548935098396) (lf 12953575599) (lf 12953575599))) (node (node (lf 46732801155093) (lf 6510338135) (lf 123158187999296) (lf 46732801155093)) (node (lf 999886538786652302) (lf 794689) (lf 16510550048) (lf 999886538786652302)) (node (lf 134702322458773) (lf 7526983234382605828120) (lf 134702322458773) (lf 134702322458773)) (node (lf 59928551661581) (lf 117658348077086) (lf 59928551661581) (lf 59928551661581)))) (node (node (node (lf 13221798021) (lf 134704738771093) (lf 7084360467899201519662) (lf 13221798021)) (node (lf 87421443301523) (lf 1990885) (lf 698136016694919176) (lf 87421443301523)) (node (lf 3691372583) (lf 3424565) (lf 3691372583) (lf 3691372583)) (node (lf 1564843) (lf 116558433779736) (lf 1564843) (lf 1564843))) (node (node (lf 10537246859) (lf 778323) (lf 100067638165556) (lf 10537246859)) (node (lf 1261025489527685140) (lf 68726792233005) (lf 108862053597232) (lf 1261025489527685140)) (node (lf 1053937981860438154) (lf 3375445) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12685058205) (lf 95667980976156) (lf 12685058205) (lf 12685058205))) (node (node (lf 9530605704) (lf 6241755165) (lf 117659958689846) (lf 9530605704)) (node (lf 85837127537679366701088780) (lf 2072827) (lf 1098968479098503190) (lf 85837127537679366701088780)) (node (lf 3691421747) (lf 3539325) (lf 3691421747) (lf 3691421747)) (node (lf 12819226783) (lf 117658213859356) (lf 12819226783) (lf 12819226783))) (node (node (lf 117108525670547) (lf 6376054815) (lf 1671244) (lf 117108525670547)) (node (lf 35736342749213) (lf 3408153) (lf 936838887815643172) (lf 35736342749213)) (node (lf 101717107859607) (lf 9297933715856727310360) (lf 101717107859607) (lf 101717107859607)) (node (lf 8707800064226900869260) (lf 117658348077086) (lf 8707800064226900869260) (lf 8707800064226900869260)))) (node (node (node (lf 11208351879) (lf 122610110881991) (lf 100067235512366) (lf 11208351879)) (node (lf 118208171548823) (lf 16443613413) (lf 85221278351368) (lf 118208171548823)) (node (lf 126455515504774) (lf 3359031) (lf 126455515504774) (lf 126455515504774)) (node (lf 4362575917) (lf 117657945423896) (lf 4362575917) (lf 4362575917))) (node (node (lf 11610988677) (lf 1810635) (lf 116560312827956) (lf 11610988677)) (node (lf 101715094446217) (lf 15906480301) (lf 74770012176392) (lf 101715094446217)) (node (lf 90673421238059478307602444) (lf 3424599) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16980091037) (lf 100066027552796) (lf 16980091037) (lf 16980091037))) (node (node (lf 10134659219) (lf 16980386013) (lf 138551351017536) (lf 10134659219)) (node (lf 846763051944411276) (lf 1139548161054703836) (lf 747687700647411744) (lf 846763051944411276)) (node (lf 1482805) (lf 85772107743256) (lf 1482805) (lf 1482805)) (node (lf 12953567420) (lf 98966650126366) (lf 12953567420) (lf 12953567420))) (node (node (lf 117110136316053) (lf 14967038111) (lf 138552827412566) (lf 117110136316053)) (node (lf 53330676293663) (lf 3440925) (lf 1062950678270148646) (lf 53330676293663)) (node (lf 106115288719513) (lf 95667712540696) (lf 106115288719513) (lf 106115288719513)) (node (lf 7449747471) (lf 98967589650476) (lf 7449747471) (lf 7449747471))))))
set_option maxRecDepth 524288 in
private def p11146 : Prog := (q (q (ReplayFast.packedGroup 6 0x8a406080c3017a0a5c02d805d00960b2c1868241088210d404a84d7097a04ac26c4241845208ac084829b09ae133c038844f012a11e2075c333063a14c406e83f106660844228820903b607840ef828f0182030c0e0822b0452016c02e804b00660b2c18680eb04820ef2075c419083e03ac214430d88020ff420480eb82ae03aa120c1330196054422281a9021212cc266813900e20c34120844e877b0ee414dc29b077914c606e83f106660844130850303c20d06060838c827f0c4409f83408a4705fc0f0421184221214187c2e9090d0846206852303c206040da845103b609ac28985030a5a00cc03482b5085a11142298151061d019e1088066827f0ad409f452f8366076a296c1b5068114ae00f811a8a53068c08481688a4f01ec06f452387a203e424243e183520f8418283570a4513760d7845086670fc419983d101ea0e62199c39907e2149c0d982610a0608240ef828f051a073413d8231000e0ccc10b82d109b9149e24280fd07311496010811a861f068c0ab810902c20c3c09f410f8542043a112c25b0449145e02285168a470adc12a82d48a4306fc1a0451f837e038a187c2e7061d14760f481f089fb08c427bc27b05190f96104828c81bb03741f843918362077a18ec18103c1037606e831d08c10dc60de8370864700fc01c800a83f3090c0fc431d81ee0c7406e831b064606f41c8429b82ae0a6a18ec35906390f2e17a833c863b03fc07b831c86470bac1b883ce85370724114822b07960f2413b809504160a6a075c1c904ee0254075817506460c2a1e6c2ab02390d660dd8358841f083c03343c1860a0cf21c8c2eb079d0d66130835886370c6c1e080ff07990c761c8851305b30bac24141138086037c0a4814300f2044a06ec2d903620f9424384f7090a0c7412c81e102fe0604229844502ae077c0cb80dd09f711f4115838c89ef06c407c83d10086037c03d80790362077c0cb81490286044e150811287cb13dc24280f907ca0f4227bc1b106e113ce0d8845087cb010c289439180860f321c6c209051d01fe03f817285b30b641cc437184be0d4e15e834085b302d407d80f501fa0e3416c401980b201740a1801906e10b6616c835304c211721c6c485063b0f44021831c86a70d4c1ac82d886a706c40dd82d985b20d4c08080f706d90d4e1c680f507c9027613e809c863703e407b845c85e706d422841a783ae0e4206ec1a700e2059418d82e705e60d4c06e82d500660ad40a444c380d60362042c0850a0511460e781de87df0984197424182ae0902112c27b04490f860d1824f006a01c406e439180aa0c7a112c22505150dc6006802a86c70a940874359808603921aac2fd05ed0d460e6830382f60c0a192c01502190c76130831c855f098407241db839a076a14dc175043b0c9410e4137826e066a14ac29b052a0b3208fc2af023d0c861528112841b01fc10642a7854e044a11fc2a7022107ee190817483ef07dc11f81fa83b705fc0ed434f839a07721a6c15902e10d0e0c980e486670ccc1f7808f08a10cce049809107c10cbe0d98502865b07440764329806e002a18fc27d01e50b761c8837101ee0d8a043c2d7010d036606480d881d3032c07442d585aa0b7206dc0c901b5037606480dc81af032406b40eb819603aa073c0cb01cd0c161968304862f0d3419942e7869e0c5a0c7c351031d0b8e1a8832e84770d6411d427986b20c7a11dc3430475063e194818e8443033411040b1844a02c2045c2d70115013613c804c80cf034403340df819a037a070c0cd01c10b8616b82e285bf0b5c17042cf85ae0b7a077c0cf01dd03b606780ec82970b5c17341238046048a0a3c1470326052a10fc4f7043e049c279421f859e13ec27e801b043d0ce60bc82ad855a0472195c347064f0d4419c41d986560762167c4f70262130a154c1af03bd087e156821e84830d64193818e844709f4146422184ca038210fc179024107d617e830883cf090c0fa40b384420904111401d803a0aa410f81e6815f000405740b184b609ec14440078166001c05842cb8022043214bc2cf052e0b2a189c35506230d3418842d3865a0c4a168c2d105320b4a148c1d103bd0196067806504890a3e148823d051d0c8e1a7832281cb033407244df839e076a14ec2ab05390cee1a7833a874f0e9c096812709bd0e9e270812509c90b661e083a701f60d7a163c2d9058e0912043c2c905c5017e02f8086813b075404e42f18196072404780e6809b032c0e5804d01d103c606780f085cb0874178830a8117099c17240898112000c04541e3854a05ac08941e183c606440f042f9869e0be228dc217045d05760ae819a860f01840cd403181a600c2041c30706b20d1203bc08300ee002a28cc135029d038e13280e28a2f033428b4123855e048a28ac1b303bd0d2e0da81de863b033428a42f585ea0c721a0c2d705c90cfe17e834685e30bc419f432586820d2c1924513819a144a28bc2690a2b06cc072451384d606fc072451183020c0a287c13502910cae19582fd86a20bf2032c06501e10c561a883148a1b055c0b2450b8416084a284c0c904b20362283c1b700f6140a151c11709c908660ab8174813b033c04e80f083cb0a8c0f240f3819e03ca106c20d043114161ac8306860706bc0ed42f385e60c0a071c0cd00fa038a281c0cd01c5) (q (ReplayFast.packedGroup 6 0x836113820c828307240a0404184a60102158c071077907ce08082e480ff06e403f402f83e600ba03ac1b700e9099602382b0830706f4132416d82da060a06cc1a104ae0362114c229071909a6282826884cf09cc1784141812a05020a9c267059d01260a9804885a7023c19e42c980aa053213bc109099d03ee13b809101f50836164820c856706ac16942a583a20d2a150c27d025106460c882fa83af075c02a80ec82870c040f0413d861604f2057c1350a32053428780af028503ee07d81c501cf0a940734285874a03620c8c505009903ce129807107590396079819101c9085e081835482530974102828c81af09cc0948286805f0acc01781ea80cb085c1c6406380c601940c88502808301b406b403b8076010201ec03d065102be15082848007000c057440585de119a200c1cd07210ff60e6834a87d709f40ea80f0878b06bc148435780aa0d5a10bc21f042e0a6a1a4c24d067d0c4616c806d06210c5e101813d050e0c5c1a4433f82060cfa041c08300990cfe143833f027d020e0418286878301ac05b43bd84a6142a16fc1bd057a0b7a1a9c1bd06a50eb615383a58782084a1b5c26306c70af42964265857a09921a7c17b069d0cae081806d06550d6e0cb834a86af075c079435580da1322144c1b308a101fe164807e8187096c144402b818600aa16ec02305ba0d5407d80f507890d561f5810107590cf603681ab05b105ae13e81d101e100460b580108657035c100c33f050d0766123826f0a160cac143407f82b205f403f41bb836a022a0ccc25b040106560d88290827f069409f401f8332007c15a81950291044e0dd8112809306a40ec4001800a0004024433584e609bc1fb414b84d6052a198c1af09bd05c615e817080eb01d428141558492091c231412f8126136a067c1a902aa0762020c0410015008e0678023019e0dac08183a4819f041c067402381fa008a094c08301cd04960948125025e131a094c4c5025213d2069c04501a50c8604881cb064104ee01a813a8423084408782cb03ed0c960488321854a045206fc2cb064a037a0b0c31502c10c4e1b1810f05bd0c2e0198512860704cc0d1818e85ab06cc14842cf85760b3a160c07102c906ae0d582fe8337056c0cd4163862a058a153c1a504a601c406c4017802e0a9a082c259035a0b04082401180220c82155c1f502dd05ce0dc808a8223017c088417183720b24131814a829f044400681708243074c181411182e205cc08840a98152028c0054021824200840a64121829e0534155812085170a2c24a42a5861606ae17c80b682e705c41528172827706ac09d831305a90c6e034829a8103020409d431983a21442182c25300da085209cc08102710b0618282c08283082c13b814086230d5405c42d984a60b62180c29b02da087a172c25303420b6603680d885a706b428442c186ae0b52156c3c10a1509e613c82fa82470ab4091811b004202ca158c2bf028d022e15d808a817b02f407841f9847a07e2040c311060101d603a808100150a7604980b6853312fc27282938036046a145c2eb08dd02160db808484d309dc0734265826a0512128c247042504f6101813c827f040c09f423f834a130a0b7c1a902dd04160d68104810b099404240e38366038a108c017047d027e0e8809e82df095c0b741d984ae07640b7420184fa08ac145419f84a201b40d680d88087010c19e414185ca039a08ac2770122039a082c25901b5034e13480e4819f041407f835a804703e41ae401f833e033c10880d30046033c09880cf0422034c00f84b7094208040fe84bb058212e2067c0cf022a127c14c80110542050408840cf81a6006c067807b0525047e011811e852712a409384a6842304a409884b4822b034c08a8497003e1274093849e822b012c02b40d38526034c0068211025a1294067807a802b005408a4299825a126a149c2110262033c03d8498850b0ac414e4211819e01ec254419f819e01ec25740d381a2034c005408784c606e4043416f806a036a09fc24d098502ae289800f0535029605280ab001504560b78114827b092428e40ad83aa09fc05680f081d70a6414982cc813f09fc04f80f081bb075405480ec80f70fc406e80fb00f60e6206ec0eb08c101ee07583f101ba084418d813d01fe0a1403d813f0a26088414b413f881601ec221819f00660bac241826b037e0a6c0348155021214a409f8318853709ac14d407b836e01ec281826b05b10a1609e831b01fe0b6410fc26b037e0b8209ec31b080a117409e845b04d20114070807900f610e4103810d02120a1410f418b85ce14a209ec31b080a062c09e82b5056e117c0f8c26b0a4104561528114831706ac0d1845f0872059e13583bc827b1174124840506360ff422f826b0a260a6c1de803300d210e410181e903e20cc419a82e705a6042409e818b02cd0ff6174845c844301f4110433d836e149a108c0eb07e20ff4075821108c10cce105823a85eb0984146421181ba0fc41e882610412084420080cb081a1114240819f04ee09040df829b0666038c034847708fa093c1058213066e0cf417a8165031a07a411d440184c2141a1fec0f708c10ef603d829a86670f44186c0450a250a6e0df850284830bac243421184f608a414440eb87e20374199821101d606cc0da81af03c205fc104828f0456) (ReplayFast.packedGroup 6 0xc029802306a6098c15e81f1032a0f1c234806d04060762029c19508d9008e141819502b9000e029835304c60af40f88011050608bc03380570046013c04884d30006017c1e3821708d1015e1a9826300220a0c11782bd03e209240cd8057057a07c40cd80110122100403ac00709a5019e23682bd03e200fc19a824905e60f5c1fb84310396080c06b8349011e11241a8845680a700440a582e90926014c1ec809101fa0a0c0ae82490406019c06b405382960ba424980910506057419a8249040603f406b834903960724029845880cf070428a4061835e001c001815902f60442029c44b024210ca01fc10301fa0eaa017c2d70a2602ac01780370152075a010c0550042075a017c513006e0a6c0df826b019a075406e803d00ee01d403082b9015d00460088405005e004417482f309190046008827f06ae00ba008c03f00220dca01fc03f01fe0044017805305e60e52029c171051204da01fc011007e0bbc1ca403f805e080c1398249039e14541b384f306f208040b7401f85de101a008c01f0022013c07e8273049207d200fc01f00220a0c0ae81f1056a0d1c171813c803f0a0c0088023003e014c0ae804f04e6019c177844d03c600fa033c35304c60a0c11a84ea80a7007c0088186803f004400f804f85de0fb201fc11f078d007e01780f1003e09cc00880230073092401f8087007205340b7840703e6104201fc249007205340a4403985de0f1a00fc2d703a604d40de804f003e00fc01c80530016034403340f180c6004601781cf0a2a00bc00882f302950046174802f00220bcc1ec401185d200bc17980fd04e600440e1821506a20774225401181fa09cc12481f5068e0bf411f83450a0a0bc40f2845901e2060c02782df00220cc20f2c2f30242112a0a4c23f02de0ffa078c345068e141417e82f1047e10da073c0e706de03e41b040e7820603f41d4404181fa040c17483ae805f00bc07382a503ca00bc073804103c203c40b84145836a0b7c15e8149002205120f2c041005e039c0f080f10337040c07e83b081cf091c017804101ce040c0e885150309039e12380e7008105c61b380f906e5039e07e814a8083010421782490082039401782a501ce04ae0f080f18602048a073c383076e0f741018273050e0d241a2841d0a0a0d4413c40e585d210ca020c0e50082066c043802f02460104124824d07a50396122804180820e6c078802f054a0fcc13981cb01ca0f4c28a81cd0536115403480e681cb03c4020802f054a0fcc13981cb073603940f2812b06a21154073c08f01cd04ae1cd8171088d0396043836b088e103c035823f03160bfa020c02f01e20a9414a837300ae0f6c02083b103e2144c15a803304e20c5a020c2a502de0bfc173833b01ca0f7c04383f500da080c020823704a10396035852880af0a941b980e506d60af41d883f5025609c410181e70066015a095c3b106e60fd403683df011208fc0d280f305fe0c4411b82e706760d240b48305025607b4268429584e60a2e0268505068a07d6101828683c707d417840f181e2092a040c16f006a0202078c247005e078c14580f0829b080c10040f1829607bc0e8827f05aa071c07881df030a02340d7814d036d0a2e056814a842b09cc0f7818505560bc20f1c247005e078c0e581ef011e080c06b41ef85d211620f1c1cd06a21454123818502e206da0eec2030691070e1748414836f0ba4225418585d20f620b8c191047d051e0a882a2824714540e6810b830a078202bc14702160772000c00100ad02ce1c1804d06e50296059812281070694052404f837a06da017c2ef005e080c22d402f85de109c177804f005e119c12482730105047e0b78406805f00bc1f6404983860d9c1cd804906f10106124811e805f0bbc031802f0082101208fc0350655010621383c7072a013c056824904e20a1c19f834705fa0c9c0b7844d0876101c0b882bd08d201b4020821503de061c0f1811709fd013e177804f00c70a0c0ae404f872a03f408183ed078e00be13f82d703e209ac28980ab005e018c02740b3823e0ce40bb80b283c70f3416141dd83620af416f8149028e065c0f181dc84f30bc4210424b85d21232123c2e907450916125824909190866174838083cf093419540a7847a079a033c0a700cd03460688306841b0ba421241f784c608320f2c48900da0e6a038c44507a201c423e40af852a02ba0dbc2bd0a1d066e12382490911052e17483fa826f0ba41c940618012018409b40c38456030a077c259047d00b61748492801f09841578503001e07540a5802d063d03961358362814b01ac28640a1807a144a027c27f009e03bc07280370149014604c80a10079013e028804f0015037602880dc816308140584013802607920c7c2d10035057614582ef05160ba4238414d847e09e410c4031807a0d0c018414b84fa02a40784063819a018c122406f829601bc1af8071072d01be035806f0791052e1dc8385025b01b421f412784fa0bd208cc27d0227097c1f240d3836e034a015c157031d006e27481130036138c09684e880370464273801b001a00aa033c15b00cd046609384e8805700ac277411382621302015c02b09d902be0df814a802f005c0fb401f83a604d40a6811905ae06f400f832301a2066a00fc1bd05ae074c09a801f02ba02ba021c0430225))) (q (q (ReplayFast.packedGroup 6 0xeda023c151008b045c278401f8126007a004c00903e2087c10d8283061a010c15281430246001615c82810009010e17784608013002410d828302ba145c16a8515005e07840a581cd048e06040f780e3008606dc03980950386042411684d50a4a02ec092400b84920a2a004c2ef001207c415c81bf0116087c022800b0512086c1418281072a001628f8167000900261448062800b0a7c13580cd059a0b1c0f5800500120282022c28905060574186802e80170a240058045005e011c0df82ef00f100f601e83b28077015401d404580aa0112042c02b00ee0da2033c207057e0b12021c515032e010a027c1a9009d017e08083c0802f005c03340598362076a003c0b5000d00ae0af802a8007057c001402f816a00ba018c0cb012a00c2024c09900bd00f608483ba8063071c0ab826f00b205d411c821c80170d5c0eb8055047a090c04d8097007a00c4024800a807f055c01a4007800e00bc008803f048e0bbc043808506a20e52042c39f01520dca003c173050605740af84dd000d011e1ca82ed074500fe0af8007007e00bc12381b905de0bcc03c403f82e6011a015c077000e00ac123802b007e0dcc07c814306cd00fe1b980ff072900ae07e8085020e03f414180a300560f9a003c00300ee00fc0038247010e0dcc1a880a9873a05041c54007807e06bc1a7800300ee00fc04280910436001c168821b050608cc26d40858152052a01fc2ef072a02140174003800600fc18e802d037600bc1cf403f807e0c74001403f800600a600881bb061d009e014802680070bbc01f824901560214040807707d209cc00182e908d6059c1e180f90515000e001838e807f02ac042803e81570bbc05580850022020414180af03ee0572057c011015e03e41e3828302ce0572057c155052a1012055c2ef00ee0fb2042c17300c5020620e8085063a0202047c0f9076d0216047808506f60ba420d80a9837600ba047c08505de105a042c085011d028e06982dc811f023c0b982ef0419023e177837d0056108a042c085005e0e0a042c1bb01c90206177842680ef01dc04082a5036d020603b82ef087501de17780770632118203bc2ef008e06e403b8079811600bc1ca407783720a42023c283078a057200bc207008e0afc00b826480eb03d4077405982ae071c18181fa808b081c022805880e706cc06f4067840e0842032c1e106b60512030c14f0189017e0ad8073041d016e075821e8077075406e80ed00b2028c01d405784a60d340348284806b0ac41e5803480a70c540b2404980f2038201ac1a50581009e013800a803b082c0794019803a0e8400c8049041209ec1468261022601ec0ca81a7006a0e6a024c3a104120124025c22304b608c41c6404980f6006201ac38307460de415b815104aa0de41c18367026604ea00ec3950742006400e8119009500ce1048126803b007402b804a803b00741b9402584ea0cca00ec0f706cd00661d0801d004a13cc1cd835903620dc410481950722065c1b380b30746095c18481ad05fa036c0198018804b00741d0839b004a0bcc14483a306f20d9c15b8034804b0e6c024820906f20e0c1c58151022e0a6427280250a56016a024c1cd06a20d2c0ef8515033a01240298379070604cc15b81510101014e0e6851506cd01261c0837707120d94099815100a500761ca83a1003a0bac1b883a2803b0e84024839b072a0de400e8367034e0dcc0e280ce803b0074025c2eb074500760d38209022601941c6829b04f601a41368373073a0e7c06581c5049e07a41058213066e141411d80e9095a012c0ff81fd00b612c400e84aa80930124175839480930e840248119074501261d0839b0746015c1b9838300920dd41ae819102dd015e104806502260a3c13d8230806b00d408240538212013e01a813902dd00fe17784648073024400fc01f047d00be0158405005e04ac015824a805f00bc015840500560a94125402f805e00ac0738405049606d41e983f30072021c2448141069e115201cc0910046111a017c011091600ae1778002804704fc00fc06b0355000e00180110506008c015821f003e0a9414d851b005e0b440b68500803f004400180230056087c141801f01fa0a6c027851b0a2a073400382d107ee04bc1f1401f80220cd4001802b007e013c001801f002211b4011802b007210ec043820308d20c6c0ec40398492080c0d18091021200e201fc0110256008a01cc28701ae0d1c0c48162805700440018023005600e408182a5078d00e601580110006008c01f826f007200441528022807f0a94236402b833600440018023066a00e400880030056008c141803f010e0d44117806105a2014c1d883d502820efa029c05302de0bfc17c805707ea0f8c036829c80af024426d405387b610440a08402807f0cd41018249050e0d1c17e814907a100ae01f846d08260f5c1fb81a902de0bec17f850505ce099c22b835108920424035816880470a0c0ae802d005609bc0e88515050605740e882a9004500ae016828302ba070c19a814b01fa0244029802b010a08bc1a880748057070c19a8053036e068c0a5802d012203f4065828302ba145414481c1039a039408a800703de04cc18484a30055014e0a580fd0506057401181af069e0852011c18503ba06da001c00300460af40f88053020606541e340538022) (ReplayFast.packedGroup 6 0xe1a8801b031d00060008003054a0fc2001c00105fe0cec17d8505002e00541e88009010e0e6423e806d04a6084c11b82f100050026004844480070d4422940018002000c0034001801a0004004801507a20fc4243844508fa06b41a882d308a5003600082ff05f2001c13e800d051a096c003816b011a00541e880b700da11f2006c209000d0006003801700020a8400b836d05f61414006401b844a001a004c00700060022006c007002e0034026837e8013001c0af8017002a0224004801b05b60a5c265401b803607341a584868037114c17f82e7002e00541e880830731005e00381e102fe006c0c7801700f5006e1148006802f074413e80bd0719000e1128002802b005403d8033000d00560098461000e0824130851509ee07340c74013800e090400b8002802308941fe818e801f10ac006845e801710f41538472801301a41f7806e8007002c23082410902000c1cc800907a2002c2308005001e00441f880070026036415084768027004c222800f000e00441f882ff05f2017c14e808d07d6114a009c00f0342021c23e8253055a0b62007c06b00da003a008c2eb01f60074243806b001f11f40438444801700241e8848100060e64002800b088a01ac0d2800f07e2024419283c10312014c17b400f80060e64005844500120f440358005000e0a940b58011090d002e0028351031d0016001800700f6082402540038006002c03d80048017001c16a82a503a20f442438391054210340cc851108ee11f41f08444800b148c0c74003801e121c2308007090200241e8800b031e02741f881c50342000c0ac817d037201fc23e820b00ae06e4003825f022608241b8800505c2103423b801502de018417d808d04d1003e175846080171184003807b04fa002a004c007001200cc03d400b82260902004c18f000e0984240800908c20b54197807b07e201a4297839900160c842164009800e09842408241037e003c1f8801307320d642838009061a0a6c206844508fa11dc034824f0a160f2c2944013863603ea008c08d056500360f0800d068208240e7800d051e08ac154834b052e14540d3807b00e2132a006c1cf0032002e090800b000e13cc0f08179034e0034087807b074d003610482c48017001c0e7834b0016003400581cf0696069c1fd812103c205fc0e7834b00160044009844b039e0d2c1c88451033a03d4035847f01220c9405b841503120bdc0848160802707840bf81cf0696002c1d1401184f600440948000802303d400d400d839e14541ec400b824207840bf801f00160e642798225034e11141f8806b04b203d403a803905fe062c209400b803e0784008800d0026048416d829701aa05fc044806d0996074c07a81df0326002c0e98055065a05dc164400d8022048416d81e1052e007c06a817f0112069c279802100d6132c07a820907b6003413b402185b60a5c09684cb01ea0f7a008c1e102fe0004008820504ba13f4147400d821a0b2c006805c803f0a241e8401d80da03ea00cc2a90215005e13d81128003000400c40138002123a008c0010741002e00083f88013088403e8049045600dc0288027018d001e0008484800712040008485000e000c005811905d60022005c2eb02320f62001c0070232000a003c44505d60f44104800b07f6044c1c6822b000a001a005c0f7003a13ea004c27d013a08240618459007e1242003c0c907ea0fcc1588253006a07a419b818d0049001615d8153014e004c0fc400385d6112a000c0050086001c00181b70376002c00880070086000c0f08005036e0bcc03285230376002c000808100120ffc0a384368013010c0f08005000e000c0db82a507be03e400483ba8017001c224400389ba000a002c00503c2010a002c043000a00a4002804302be148c18781bb05e601940058001814a0474000822700b5002e0058043061e06d40af806506260e9a005c043061e06d40af82f300ca0c4c0dd8005013e148c00480010016023c1ee4001852614ac000811a8017057c00580f900c60efc01e80448017022c1f1804707b500260da82f300ca0c4c29180e3043e0a6c07580bf0182047409240058086001c01681bb005e0e7c0218007005a0a9400581bb0506148c00280730011001610f800503e1002e00383f680130f5c003c04300160bcc0058009002e00bc1038185049a040c00381b7003e07bc01d80390295005e02180790012010c005803100f211440c981cf030a03e4010814a8017010c00b80650012010c00b8067005e0654011802b008201641cd821904de002a020c043002e00240ca80230063086c0c7402b832a052a011c18501f2052a00bc043005600c401781bb036e0024021802b006200bc0dd80170082013c04882e900ee008c1da407785d2010c004802f0376072c192806b079d013e0048043005600c401781bb0296005e01781bb005601dc0c281c3049a040c11f806b05fe005c17c8109017204c4270402b863a00aa018c043001209bc18781bb054a00c42918171009e0204042800b070d013e0b881bb07360d9c1bc804f070500c61878043054a06d410d8313031e002401883df01f20eea018c0090061022e08483da8063022c07c83b7076600c41df408b84360b441ee83db0212054427c40798a46091a039c0f9031d013e08481510266013a031c3b302a2)) (q (ReplayFast.packedGroup 2 0x3c0dd800d0006000400a83d10022002c12b823f088900460078011000d003e0068001002a0f4400d80ef047e095c23a82a708f601ac1f880070026003c0e580b1064a11fa00dc0030889003600b83988007005c1cc800d00060026000801507a20024243400d800e097c1a8818f041213da004c19f08f9) (ReplayFast.packedGroup 1 0x9846100020014000807b03a2005c05680188003001c001825b0002082411140038002003415280088003))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11146 : (runProg 5 (evenMask 217) (s11146,get4 s11146 0) p11146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  intro h20 h52 h60 h63 h64 h72 h80 h88 h100 h103 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u56 := (R u60 (R u52 (R u20 Z2646 20) 52) 60)
  have u36 := (R u60 (R u52 (R u20 Z2648 20) 52) 60)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u81 := (R (R (R (R Z4586 u36 36) u63 63) u100 100) u127 127)
  have u97 := (R (R (R (R Z4588 u36 36) u63 63) u100 100) u127 127)
  have u39 := (R (R (R (R (R Z5767 u36 36) u63 63) u100 100) u103 103) u127 127)
  have u120 := (R (R (R (R (R Z5785 u36 36) u56 56) u63 63) u100 100) u127 127)
  have good : Claims4 f s11146 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u39 Z1996 39),(R (R Z5444 u36 36) u100 100),(R u65 Z19 65)⟩,⟨Z502,(R (R Z2433 u103 103) u127 127),(R (R (R (R Z5778 u36 36) u63 63) u100 100) u127 127),Z502⟩,⟨Z789,Z3455,(R (R (R Z7716 u28 28) u44 44) u59 59),Z789⟩,⟨Z1451,Z4977,Z1451,Z1451⟩⟩,⟨⟨(R u65 Z128 65),Z2239,(R (R Z5531 u63 63) u127 127),(R u65 Z128 65)⟩,⟨Z546,(R u113 Z2555 113),(R Z6122 u88 88),Z546⟩,⟨(R (R Z986 u81 81) u84 84),Z3574,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u29 Z1503 29),(R (R Z5050 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩⟩,⟨⟨(R u72 Z286 72),(R u109 Z2318 109),(R (R Z5611 u36 36) u100 100),(R u72 Z286 72)⟩,⟨Z607,(R u120 Z2869 120),(R (R Z6791 u59 59) u80 80),Z607⟩,⟨Z1140,Z3722,Z1140,Z1140⟩,⟨Z1553,(R (R Z5138 u36 36) u100 100),Z1553,Z1553⟩⟩,⟨⟨(R u65 Z440 65),(R u109 Z2359 109),(R (R (R (R Z5716 u36 36) u63 63) u100 100) u127 127),(R u65 Z440 65)⟩,⟨(R Z719 u80 80),(R Z3206 u128 128),(R (R Z7399 u80 80) u88 88),(R Z719 u80 80)⟩,⟨(R Z1328 u28 28),Z4912,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5248 u36 36) u100 100),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u120 (R u72 Z2076 72) 120),(R (R Z5467 u36 36) u100 100),(R u65 Z28 65)⟩,⟨Z508,(R Z2483 u80 80),(R (R Z5801 u63 63) u127 127),Z508⟩,⟨(R u20 Z894 20),Z3462,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1473 29),Z4989,(R u29 Z1473 29),(R u29 Z1473 29)⟩⟩,⟨⟨(R u72 Z178 72),Z2275,(R (R Z5545 u36 36) u100 100),(R u72 Z178 72)⟩,⟨Z555,(R u113 Z2613 113),(R (R Z6302 u80 80) u88 88),Z555⟩,⟨(R u52 (R u20 Z999 20) 52),Z3591,(R u52 (R u20 Z999 20) 52),(R u52 (R u20 Z999 20) 52)⟩,⟨(R u29 Z1508 29),Z5064,(R u29 Z1508 29),(R u29 Z1508 29)⟩⟩,⟨⟨Z298,(R u45 Z2331 45),(R (R Z5642 u63 63) u127 127),Z298⟩,⟨(R u45 (R u29 Z628 29) 45),Z2991,(R (R Z7195 u44 44) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1145 u88 88),Z3761,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u29 Z1565 29),(R (R Z5150 u36 36) u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩⟩,⟨⟨Z459,(R u109 Z2364 109),(R (R Z5737 u63 63) u127 127),Z459⟩,⟨Z748,(R u64 (R u60 Z3276 60) 64),(R (R (R Z7432 u59 59) u80 80) u88 88),Z748⟩,⟨(R (R Z1333 u28 28) u58 58),Z4924,(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5262,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z2122 109),(R (R Z5493 u63 63) u127 127),(R u65 Z67 65)⟩,⟨Z519,(R (R Z2487 u80 80) u128 128),(R (R Z5852 u63 63) u127 127),Z519⟩,⟨(R (R Z932 u81 81) u84 84),Z3531,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1484 93),Z5007,(R u93 Z1484 93),(R u93 Z1484 93)⟩⟩,⟨⟨Z244,(R (R Z2292 u100 100) u124 124),(R (R Z5576 u63 63) u127 127),Z244⟩,⟨Z561,(R u113 Z2708 113),(R Z6335 u80 80),Z561⟩,⟨(R u52 (R u20 Z1008 20) 52),Z3674,(R u52 (R u20 Z1008 20) 52),(R u52 (R u20 Z1008 20) 52)⟩,⟨(R u93 Z1528 93),(R (R Z5072 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩⟩,⟨⟨(R u72 Z331 72),(R u45 Z2335 45),(R (R Z5666 u36 36) u100 100),(R u72 Z331 72)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z3048 u124 124) u127 127),(R Z7233 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1202 20),Z3875,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u93 Z1582 93),(R (R (R (R Z5156 u36 36) u63 63) u100 100) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩⟩,⟨⟨Z478,(R u45 (R u39 Z2384 39) 45),(R (R Z5752 u63 63) u127 127),Z478⟩,⟨(R Z773 u80 80),Z3333,(R Z7489 u88 88),(R Z773 u80 80)⟩,⟨Z1354,Z4932,Z1354,Z1354⟩,⟨Z1948,(R (R (R (R Z5276 u36 36) u63 63) u100 100) u127 127),Z1948,Z1948⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2185,(R (R Z5511 u36 36) u100 100),(R u65 Z115 65)⟩,⟨Z541,(R u113 Z2512 113),(R Z5970 u80 80),Z541⟩,⟨Z979,Z3568,Z979,Z979⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5020 u36 36) u63 63) u100 100) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩⟩,⟨⟨(R u72 Z276 72),(R u45 Z2307 45),(R (R Z5598 u36 36) u100 100),(R u72 Z276 72)⟩,⟨(R (R Z591 u28 28) u44 44),(R u120 Z2762 120),(R Z6462 u88 88),(R (R Z591 u28 28) u44 44)⟩,⟨Z1116,Z3708,Z1116,Z1116⟩,⟨(R u93 Z1533 93),(R (R Z5117 u36 36) u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R u45 Z2339 45),(R (R Z5707 u63 63) u127 127),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z694,(R u109 (R u93 Z3150 93) 109),(R (R Z7340 u58 58) u88 88),Z694⟩,⟨(R u93 Z1281 93),Z3881,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1627 u28 28),(R (R Z5192 u63 63) u127 127),(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩,⟨⟨Z496,(R u45 (R u39 Z2397 39) 45),(R (R Z5768 u36 36) u100 100),Z496⟩,⟨Z781,Z3434,(R (R Z7510 u59 59) u88 88),Z781⟩,⟨Z1395,(R (R Z4965 u63 63) u127 127),Z1395,Z1395⟩,⟨Z1974,(R (R Z5306 u63 63) u127 127),Z1974,Z1974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u39 Z2032 39),(R (R Z5453 u63 63) u127 127),(R u65 Z21 65)⟩,⟨Z503,Z2435,(R (R Z5781 u36 36) u100 100),Z503⟩,⟨Z790,Z3456,Z790,Z790⟩,⟨(R Z1462 u124 124),(R (R Z4978 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z2240,Z5533,(R u65 Z130 65)⟩,⟨Z550,(R u113 Z2556 113),(R Z6235 u80 80),Z550⟩,⟨(R Z988 u81 81),Z3575,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u29 Z1505 29),(R (R Z5056 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩⟩,⟨⟨(R u72 Z287 72),(R u109 Z2319 109),(R (R Z5612 u36 36) u100 100),(R u72 Z287 72)⟩,⟨Z611,(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),Z6798,Z611⟩,⟨(R Z1142 u88 88),Z3733,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u29 Z1555 29),Z5142,(R u29 Z1555 29),(R u29 Z1555 29)⟩⟩,⟨⟨(R u65 Z441 65),(R u109 Z2361 109),Z5718,(R u65 Z441 65)⟩,⟨(R Z720 u80 80),(R Z3207 u128 128),(R (R Z7409 u59 59) u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1329 u28 28) u58 58),Z4916,(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5257 u63 63) u127 127),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u45 Z2084 45),(R (R Z5468 u36 36) u100 100),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z511,(R (R Z2484 u80 80) u128 128),(R (R Z5806 u63 63) u127 127),Z511⟩,⟨Z926,Z3463,Z926,Z926⟩,⟨(R u29 Z1477 29),(R (R Z5001 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z2281,(R (R Z5549 u36 36) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z556,(R u113 Z2614 113),(R Z6315 u80 80),Z556⟩,⟨(R u20 Z1001 20),Z3615,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u29 Z1509 29),Z5067,(R u29 Z1509 29),(R u29 Z1509 29)⟩⟩,⟨⟨Z300,(R u45 Z2332 45),(R (R Z5652 u63 63) u127 127),Z300⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z2995 u124 124),(R (R Z7199 u58 58) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1147 u88 88),Z3763,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u29 Z1567 29),(R (R Z5151 u36 36) u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩⟩,⟨⟨Z471,(R u109 Z2365 109),Z5741,Z471⟩,⟨Z750,(R u64 (R u60 Z3277 60) 64),(R (R (R Z7437 u28 28) u44 44) u80 80),Z750⟩,⟨Z1348,Z4926,Z1348,Z1348⟩,⟨(R (R Z1920 u97 97) u103 103),Z5263,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2159 u44 44) u58 58),(R (R Z5498 u63 63) u127 127),(R u65 Z68 65)⟩,⟨Z522,(R u113 Z2506 113),(R (R Z5862 u63 63) u127 127),Z522⟩,⟨(R (R Z933 u81 81) u84 84),Z3534,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1486 93),Z5010,(R u93 Z1486 93),(R u93 Z1486 93)⟩⟩,⟨⟨Z247,(R (R Z2293 u100 100) u124 124),(R (R Z5586 u63 63) u127 127),Z247⟩,⟨Z563,(R u113 Z2713 113),(R Z6355 u88 88),Z563⟩,⟨(R u29 Z1044 29),Z3675,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u93 Z1529 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩⟩,⟨⟨(R u72 Z332 72),(R u45 Z2336 45),(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),(R u72 Z332 72)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z3050 u124 124) u127 127),(R (R Z7300 u44 44) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1203,Z3876,Z1203,Z1203⟩,⟨(R u93 Z1590 93),(R (R Z5164 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩⟩,⟨⟨Z489,(R u45 Z2386 45),(R (R Z5754 u36 36) u100 100),Z489⟩,⟨(R Z774 u80 80),Z3337,Z7493,(R Z774 u80 80)⟩,⟨Z1356,(R (R Z4936 u63 63) u127 127),Z1356,Z1356⟩,⟨Z1960,(R (R Z5284 u63 63) u127 127),Z1960,Z1960⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2189,Z5519,(R u65 Z117 65)⟩,⟨Z543,(R u113 Z2515 113),Z5974,Z543⟩,⟨(R (R Z983 u81 81) u84 84),Z3569,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1499 93),(R (R Z5028 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩⟩,⟨⟨(R u72 Z277 72),(R u45 Z2312 45),(R (R Z5607 u63 63) u127 127),(R u72 Z277 72)⟩,⟨Z599,(R u120 Z2774 120),(R Z6478 u88 88),Z599⟩,⟨Z1119,Z3710,Z1119,Z1119⟩,⟨(R u93 Z1534 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R u109 Z2356 109),(R (R Z5708 u36 36) u100 100),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z695,Z3158,(R (R Z7381 u44 44) u59 59),Z695⟩,⟨(R u93 Z1292 93),Z4904,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5221 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩⟩,⟨⟨Z497,(R u109 Z2409 109),(R (R Z5772 u36 36) u100 100),Z497⟩,⟨Z783,Z3451,(R Z7514 u28 28),Z783⟩,⟨Z1440,Z4966,Z1440,Z1440⟩,⟨Z1976,(R (R Z5312 u63 63) u127 127),Z1976,Z1976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u72 Z2071 72),(R (R Z5454 u36 36) u100 100),(R u65 Z24 65)⟩,⟨Z504,(R u64 Z2455 64),(R (R (R (R Z5782 u36 36) u63 63) u100 100) u127 127),Z504⟩,⟨Z793,Z3458,Z793,Z793⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z4981 u36 36) u100 100),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩⟩,⟨⟨Z141,Z2269,Z5540,Z141⟩,⟨Z551,(R u113 Z2557 113),(R Z6294 u80 80),Z551⟩,⟨(R u52 (R u20 Z993 20) 52),Z3578,(R u52 (R u20 Z993 20) 52),(R u52 (R u20 Z993 20) 52)⟩,⟨(R u29 Z1506 29),Z5062,(R u29 Z1506 29),(R u29 Z1506 29)⟩⟩,⟨⟨(R u72 Z288 72),(R u109 Z2328 109),(R (R (R (R Z5616 u36 36) u63 63) u100 100) u127 127),(R u72 Z288 72)⟩,⟨(R Z612 u80 80),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),(R Z6799 u44 44),(R Z612 u80 80)⟩,⟨(R Z1143 u88 88),Z3758,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u29 Z1556 29),Z5143,(R u29 Z1556 29),(R u29 Z1556 29)⟩⟩,⟨⟨(R u65 Z447 65),(R u109 Z2362 109),Z5719,(R u65 Z447 65)⟩,⟨(R Z721 u80 80),(R Z3208 u128 128),(R (R Z7411 u80 80) u88 88),(R Z721 u80 80)⟩,⟨(R (R Z1330 u28 28) u58 58),Z4919,(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5258 u36 36) u100 100),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 Z2110 109),(R (R (R (R Z5472 u36 36) u63 63) u100 100) u127 127),(R u65 Z64 65)⟩,⟨Z512,(R (R Z2485 u80 80) u128 128),(R (R Z5816 u63 63) u127 127),Z512⟩,⟨(R (R Z930 u81 81) u84 84),Z3527,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1479 29),(R (R Z5002 u36 36) u100 100),(R u29 Z1479 29),(R u29 Z1479 29)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2289 u100 100) u124 124),(R (R (R (R Z5550 u36 36) u63 63) u100 100) u127 127),(R u65 Z221 65)⟩,⟨Z557,(R u113 Z2616 113),(R Z6319 u80 80),Z557⟩,⟨(R u52 (R u20 Z1002 20) 52),Z3620,(R u52 (R u20 Z1002 20) 52),(R u52 (R u20 Z1002 20) 52)⟩,⟨(R u29 Z1510 29),Z5068,(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨(R u39 Z320 39),(R u45 Z2333 45),(R (R Z5662 u63 63) u127 127),(R u39 Z320 39)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z2996 u124 124),(R Z7203 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1195 u88 88),Z3830,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u93 Z1580 93),(R (R Z5152 u36 36) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩⟩,⟨⟨Z472,Z2382,(R (R Z5742 u63 63) u127 127),Z472⟩,⟨(R Z771 u80 80),(R u64 Z3280 64),(R (R (R Z7442 u28 28) u59 59) u80 80),(R Z771 u80 80)⟩,⟨Z1349,(R (R Z4927 u36 36) u100 100),Z1349,Z1349⟩,⟨Z1936,(R (R Z5267 u63 63) u127 127),Z1936,Z1936⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z2162 u44 44) u58 58),(R (R Z5508 u63 63) u127 127),(R u65 Z69 65)⟩,⟨Z531,(R u113 Z2507 113),(R (R Z5868 u63 63) u127 127),Z531⟩,⟨(R Z934 u81 81),Z3564,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1487 93),(R (R Z5011 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩⟩,⟨⟨Z267,(R (R Z2294 u100 100) u124 124),(R (R Z5588 u36 36) u100 100),Z267⟩,⟨Z565,Z2734,(R Z6402 u88 88),Z565⟩,⟨(R u93 Z1070 93),Z3679,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u93 Z1530 93),Z5113,(R u93 Z1530 93),(R u93 Z1530 93)⟩⟩,⟨⟨(R u72 Z334 72),(R u45 Z2337 45),(R (R Z5679 u63 63) u127 127),(R u72 Z334 72)⟩,⟨Z671,(R u45 (R u29 Z3115 29) 45),(R Z7313 u44 44),Z671⟩,⟨(R u20 Z1212 20),Z3877,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u93 Z1591 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩⟩,⟨⟨Z491,(R u45 (R u39 Z2393 39) 45),(R (R Z5759 u36 36) u100 100),Z491⟩,⟨Z778,Z3339,(R Z7494 u44 44),Z778⟩,⟨(R (R Z1383 u28 28) u59 59),Z4955,(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨Z1971,(R (R Z5297 u63 63) u127 127),Z1971,Z1971⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z2212 u44 44) u59 59),(R (R Z5520 u63 63) u127 127),(R u65 Z118 65)⟩,⟨Z544,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5978,Z544⟩,⟨(R (R Z984 u81 81) u84 84),Z3570,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1500,(R (R Z5041 u63 63) u127 127),Z1500,Z1500⟩⟩,⟨⟨(R u72 Z284 72),(R u109 Z2313 109),(R (R Z5608 u36 36) u100 100),(R u72 Z284 72)⟩,⟨Z601,(R u120 Z2775 120),(R Z6776 u58 58),Z601⟩,⟨Z1120,Z3715,Z1120,Z1120⟩,⟨(R u93 Z1535 93),(R (R Z5128 u36 36) u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R u109 Z2357 109),(R (R Z5712 u36 36) u100 100),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z696,(R Z3183 u58 58),(R (R Z7395 u58 58) u59 59),Z696⟩,⟨(R u93 Z1293 93),Z4910,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5234 u63 63) u127 127),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩⟩,⟨⟨Z498,(R u109 Z2412 109),(R (R (R (R Z5773 u36 36) u63 63) u100 100) u127 127),Z498⟩,⟨Z784,Z3452,(R Z7544 u59 59),Z784⟩,⟨Z1442,Z4968,Z1442,Z1442⟩,⟨(R u39 Z1984 39),(R (R Z5433 u36 36) u100 100),(R u39 Z1984 39),(R u39 Z1984 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 (R u72 Z2072 72) 120),(R (R Z5463 u63 63) u127 127),(R u65 Z25 65)⟩,⟨Z507,(R Z2457 u44 44),(R (R (R (R Z5788 u36 36) u63 63) u100 100) u127 127),Z507⟩,⟨Z796,Z3460,Z796,Z796⟩,⟨(R (R Z1464 u84 84) u124 124),Z4982,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z172 72),Z2272,(R (R Z5541 u63 63) u127 127),(R u72 Z172 72)⟩,⟨Z554,(R u113 Z2558 113),(R Z6298 u80 80),Z554⟩,⟨(R u52 (R u20 Z996 20) 52),Z3589,(R u52 (R u20 Z996 20) 52),(R u52 (R u20 Z996 20) 52)⟩,⟨(R u29 Z1507 29),(R (R Z5063 u36 36) u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩⟩,⟨⟨(R u72 Z289 72),(R u45 Z2330 45),(R (R Z5624 u63 63) u127 127),(R u72 Z289 72)⟩,⟨(R Z613 u80 80),(R u113 Z2927 113),(R Z6811 u44 44),(R Z613 u80 80)⟩,⟨(R Z1144 u88 88),Z3759,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u29 Z1564 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩⟩,⟨⟨Z455,(R u109 Z2363 109),(R (R Z5724 u63 63) u127 127),Z455⟩,⟨Z747,Z3209,(R (R Z7421 u59 59) u80 80),Z747⟩,⟨(R Z1332 u58 58),(R (R Z4920 u63 63) u127 127),(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5259,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z2116 109),(R (R Z5480 u63 63) u127 127),(R u65 Z66 65)⟩,⟨Z518,(R (R Z2486 u80 80) u128 128),(R (R Z5846 u63 63) u127 127),Z518⟩,⟨(R (R Z931 u81 81) u84 84),Z3530,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1483 29),Z5006,(R u29 Z1483 29),(R u29 Z1483 29)⟩⟩,⟨⟨(R u65 Z227 65),(R Z2291 u124 124),(R (R Z5558 u63 63) u127 127),(R u65 Z227 65)⟩,⟨Z560,(R u113 Z2617 113),(R Z6330 u80 80),Z560⟩,⟨(R u52 (R u20 Z1005 20) 52),Z3672,(R u52 (R u20 Z1005 20) 52),(R u52 (R u20 Z1005 20) 52)⟩,⟨(R u93 Z1527 93),Z5071,(R u93 Z1527 93),(R u93 Z1527 93)⟩⟩,⟨⟨(R u72 Z328 72),(R u45 Z2334 45),(R (R Z5665 u36 36) u100 100),(R u72 Z328 72)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z2998 u124 124),(R Z7212 u58 58),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1198 u88 88),Z3861,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u93 Z1581 93),(R (R Z5155 u36 36) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩⟩,⟨⟨Z475,(R u45 Z2383 45),(R (R Z5746 u63 63) u127 127),Z475⟩,⟨(R Z772 u80 80),(R u64 (R u60 Z3283 60) 64),(R (R (R Z7472 u44 44) u59 59) u80 80),(R Z772 u80 80)⟩,⟨Z1353,Z4928,Z1353,Z1353⟩,⟨Z1943,(R (R Z5271 u36 36) u100 100),Z1943,Z1943⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2178,Z5510,(R u65 Z71 65)⟩,⟨Z539,(R u113 Z2508 113),Z5958,Z539⟩,⟨(R u20 Z941 20),Z3566,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1490 93),(R (R Z5014 u36 36) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩⟩,⟨⟨(R u72 Z275 72),(R u45 Z2302 45),(R (R Z5597 u63 63) u127 127),(R u72 Z275 72)⟩,⟨(R (R Z588 u28 28) u44 44),Z2754,(R Z6458 u88 88),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1091 u81 81),Z3707,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u93 Z1532 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R u45 Z2338 45),(R (R Z5697 u63 63) u127 127),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z693,(R u109 (R u93 Z3141 93) 109),(R Z7317 u58 58),Z693⟩,⟨(R u29 Z1255 29),Z3879,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u93 Z1593 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩⟩,⟨⟨Z492,(R u45 Z2395 45),(R (R (R (R Z5760 u36 36) u63 63) u100 100) u127 127),Z492⟩,⟨Z780,Z3433,(R Z7504 u88 88),Z780⟩,⟨Z1394,Z4964,Z1394,Z1394⟩,⟨Z1973,(R (R Z5302 u63 63) u127 127),Z1973,Z1973⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2220,(R (R Z5522 u36 36) u100 100),(R u65 Z126 65)⟩,⟨Z545,(R u113 Z2553 113),(R Z5982 u88 88),Z545⟩,⟨(R (R Z985 u81 81) u84 84),Z3572,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u29 Z1502 29),(R (R Z5046 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩⟩,⟨⟨(R u72 Z285 72),(R u109 Z2315 109),(R (R Z5610 u36 36) u100 100),(R u72 Z285 72)⟩,⟨Z605,(R u120 Z2776 120),(R (R Z6781 u80 80) u88 88),Z605⟩,⟨Z1121,Z3719,Z1121,Z1121⟩,⟨(R u93 Z1536 93),(R (R Z5137 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩⟩,⟨⟨(R u65 Z434 65),(R u109 Z2358 109),(R (R Z5715 u36 36) u100 100),(R u65 Z434 65)⟩,⟨(R Z718 u80 80),(R Z3205 u128 128),(R Z7398 u80 80),(R Z718 u80 80)⟩,⟨Z1307,(R (R Z4911 u36 36) u100 100),Z1307,Z1307⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5246 u63 63) u127 127),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩⟩,⟨⟨Z501,(R u109 Z2421 109),(R (R Z5777 u36 36) u100 100),Z501⟩,⟨Z787,Z3454,(R Z7583 u28 28),Z787⟩,⟨Z1445,(R (R Z4969 u36 36) u100 100),Z1445,Z1445⟩,⟨(R u39 Z1987 39),(R (R Z5442 u63 63) u127 127),(R u39 Z1987 39),(R u39 Z1987 39)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11146 ok11146)
