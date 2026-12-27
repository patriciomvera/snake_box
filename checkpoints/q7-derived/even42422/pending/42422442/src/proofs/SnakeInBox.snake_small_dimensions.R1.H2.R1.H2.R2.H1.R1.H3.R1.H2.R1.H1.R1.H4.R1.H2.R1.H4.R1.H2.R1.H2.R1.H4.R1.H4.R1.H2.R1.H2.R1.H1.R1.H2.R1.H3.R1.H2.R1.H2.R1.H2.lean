import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s38834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007157) (lf 7674638249566820237332) (lf 57349)) (node (lf 53330676293663) (lf 15033720928) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564843) (lf 7822194189957278826520) (lf 1564843) (lf 1564843)) (node (lf 5973401625) (lf 85222083526676) (lf 5973401625) (lf 5973401625))) (node (node (lf 13490004103) (lf 135255903944894) (lf 1108013059601661984) (lf 13490004103)) (node (lf 11745468587) (lf 1008905279020490804) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943859833552900) (lf 1080949679992717340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353229) (lf 1062946279485440048) (lf 16980353229) (lf 16980353229))) (node (node (lf 83418980840614172431630340) (lf 3309863) (lf 8707746009480191049784) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 86871887822876) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 7379517380278345973806) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241445) (lf 8707538817509052563464) (lf 15638241445) (lf 15638241445))) (node (node (lf 48932092846101) (lf 3359067) (lf 48932092846101) (lf 48932092846101)) (node (lf 30239992635415) (lf 116560447045686) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089988771796639890) (lf 9298167929425630068808) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507057627309) (lf 9002839847275296391180) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 729663413244969092) (lf 1135041811574325428) (lf 972859988789952534) (lf 729663413244969092)) (node (lf 55528894341157) (lf 1080947480969371672) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559221) (lf 9297978751853001097240) (lf 12953559221) (lf 12953559221)) (node (lf 123709622493385) (lf 792718756635082774) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 42334217805837) (lf 3350935) (lf 9002803831672416895012) (lf 42334217805837)) (node (lf 59926403915789) (lf 1008911876090257472) (lf 59926403915789) (lf 59926403915789)) (node (lf 15436677254) (lf 7084369466302363254814) (lf 15436677254) (lf 15436677254)) (node (lf 1843297) (lf 972885279906660420) (lf 1843297) (lf 1843297))) (node (node (lf 7822230220957683957892) (lf 3359031) (lf 8781587035567761784900) (lf 7822230220957683957892)) (node (lf 12953460909) (lf 98966650126366) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 963865983540903982) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 7969822176946659196936) (lf 16577798375) (lf 16577798375))) (node (node (lf 119309428007061) (lf 3539303) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968418983) (lf 117661166649416) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319301) (lf 738675560167014408) (lf 134704470319301) (lf 134704470319301)) (node (lf 13503521126143666798638) (lf 747675606019473422) (lf 13503521126143666798638) (lf 13503521126143666798638)))) (node (node (node (lf 10000375941) (lf 974937) (lf 792723697592205344) (lf 10000375941)) (node (lf 12282355879) (lf 1080949679992627228) (lf 12282355879) (lf 12282355879)) (node (lf 4228309023) (lf 1080947480969461784) (lf 4228309023) (lf 4228309023)) (node (lf 1007699) (lf 127553751547936) (lf 1007699) (lf 1007699))) (node (node (lf 918828892453707908) (lf 3244303) (lf 8707836070477622345764) (lf 918828892453707908)) (node (lf 8707709976289488486540) (lf 117653516173379) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399365) (lf 9298239963929923944478) (lf 14027399365) (lf 14027399365)) (node (lf 123709823844560) (lf 1071975468972752984) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 87421443301511) (lf 3547567) (lf 9076843038133824847960) (lf 87421443301511)) (node (lf 31339638579221) (lf 112161729380396) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920488879407095822) (lf 864791189248278582) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16175145161) (lf 8707502790911056789516) (lf 16175145161) (lf 16175145161))) (node (node (lf 18143888187405) (lf 3449251) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543159) (lf 123159530176596) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 7584194665) (lf 6789194530728616263694) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 11208302727) (lf 1024123) (lf 1107986671322202144) (lf 11208302727)) (node (lf 11879620745) (lf 94568939372588) (lf 11879620745) (lf 11879620745)) (node (lf 4362477601) (lf 8855220867485170778140) (lf 4362477601) (lf 4362477601)) (node (lf 6510321741) (lf 1107975678689460260) (lf 6510321741) (lf 6510321741))) (node (node (lf 1543675923) (lf 3408159) (lf 7674728336952530599984) (lf 1543675923)) (node (lf 131403519221931) (lf 1135039055815114819) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668971721) (lf 7822320301741961707564) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925283) (lf 8559919828922833928200) (lf 1925283) (lf 1925283))) (node (node (lf 7896026205551422750854) (lf 3440975) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702591025317) (lf 131953073193006) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 1135012667535769664) (lf 123709085556937) (lf 123709085556937)) (node (lf 110016824881924623630630988) (lf 7674584201973245181964) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 34636696838159) (lf 11544059948) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953526425) (lf 7526974227183351070744) (lf 12953526425) (lf 12953526425)) (node (lf 16577650899) (lf 78073580224526) (lf 16577650899) (lf 16577650899)) (node (lf 132507057856689) (lf 7674521155976508391444) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 155659) (lf 68727329169461) (lf 7674728321559367811092) (lf 155659)) (node (lf 53330676293657) (lf 16912769148) (lf 53330676293657) (lf 53330676293657)) (node (lf 1400987) (lf 7084333434206809341976) (lf 1400987) (lf 1400987)) (node (lf 48933972287513) (lf 828747553519894548) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 900803497552822404) (lf 8389533793) (lf 1108019656671526944) (lf 900803497552822404)) (node (lf 15772016811) (lf 864791188510081078) (lf 15772016811) (lf 15772016811)) (node (lf 117111478853765) (lf 6641602572536254922782) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338135) (lf 882806692436803640) (lf 6510338135) (lf 6510338135))) (node (node (lf 86321931657349) (lf 3440943) (lf 8560262128882793775160) (lf 86321931657349)) (node (lf 62126769446957) (lf 100066027552796) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082885) (lf 7527136368864564609070) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547845) (lf 6493992579054663139336) (lf 16443547845) (lf 16443547845))) (node (node (lf 48932092846089) (lf 3490139) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104730989123407855638) (lf 138550679928886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 1080981565829988430) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127393965) (lf 8707800028486463782924) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 2483101701) (lf 16577880247) (lf 8560027923010472411158) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 810737553593761820) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685058221) (lf 7822284261949826400280) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905638600) (lf 1062934734277804054) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 9887797121271134789636) (lf 3547567) (lf 8560118002699601379364) (lf 9887797121271134789636)) (node (lf 130304007577771) (lf 1135012667535679552) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852101) (lf 7527136360068471586846) (lf 48933703852101) (lf 48933703852101)) (node (lf 6510288977) (lf 1071964473856475204) (lf 6510288977) (lf 6510288977))) (node (node (lf 30238650343447) (lf 3522871) (lf 8707836088069808390212) (lf 30238650343447)) (node (lf 1080969475564880044) (lf 112160789856286) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8117504253868195217548) (lf 9297978767246163886132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958119) (lf 8707745983091911983112) (lf 1958119) (lf 1958119))) (node (node (lf 972878684850667668) (lf 3309929) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135801968320663) (lf 13690847308) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771141) (lf 882790748243132424) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194287) (lf 1044913185855111182) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 13221666949) (lf 7986683961) (lf 792724797103849504) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 900806791725080606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575583) (lf 8855446045267516456984) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 134150821412896) (lf 1810643) (lf 1810643))) (node (node (lf 9961448981879698046982) (lf 3277079) (lf 9076861023945032040484) (lf 9961448981879698046982)) (node (lf 26941189349415) (lf 963886874261880899) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564335817) (lf 7822203208151649861676) (lf 14564335817) (lf 14564335817)) (node (lf 827427) (lf 1071984265065775208) (lf 827427) (lf 827427))) (node (node (lf 118207768879239) (lf 3293509) (lf 9003074085033454960744) (lf 118207768879239)) (node (lf 64325255864357) (lf 123156845821996) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 8855401025763917086774) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960235) (lf 9002677717688710758412) (lf 16040960235) (lf 16040960235))) (node (node (lf 85837127663781805736280076) (lf 3391869) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3825639449) (lf 131955757547606) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 828747552983023628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722499121) (lf 9002803819577788989454) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1171591) (lf 139104664527069) (lf 1107993268392067104) (lf 1171591)) (node (lf 15637717129) (lf 819750794189783086) (lf 15637717129) (lf 15637717129)) (node (lf 106115624304824) (lf 9297978754052024352796) (lf 106115624304824) (lf 106115624304824)) (node (lf 8389369941) (lf 972868789379727398) (lf 8389369941) (lf 8389369941))) (node (node (lf 14161191059) (lf 3522847) (lf 9002893910262034235440) (lf 14161191059)) (node (lf 96218744414351) (lf 95667712540696) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443753096) (lf 9298077842039919706156) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315726437) (lf 6493893499862860808200) (lf 7315726437) (lf 7315726437))) (node (node (lf 31337759301653) (lf 3391829) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857885867424759972) (lf 109963242962996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080987069898653896) (lf 9298122889031309770816) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 110016824881924623227781164) (lf 8707610877302113878028) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 86441664369572614550798358) (lf 12080930868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499755) (lf 6715326495137909162008) (lf 499755) (lf 499755)) (node (lf 16577650839) (lf 828747553117241358) (lf 16577650839) (lf 16577650839)) (node (lf 8892402629997261095088) (lf 882786895388737556) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 1204357) (lf 139104664461525) (lf 9076734914359372414996) (lf 1204357)) (node (lf 10625756967207516209176) (lf 783709902542848024) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362575917) (lf 7084360455804573614104) (lf 4362575917) (lf 4362575917)) (node (lf 5973286937) (lf 972862741596012564) (lf 5973286937) (lf 5973286937))) (node (node (lf 11476770955) (lf 925761) (lf 8560036937906308562980) (lf 11476770955)) (node (lf 26941055131661) (lf 963870381587324982) (lf 26941055131661) (lf 26941055131661)) (node (lf 954875284611965060) (lf 7084333437505344225310) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6376054815) (lf 972878684984377400) (lf 6376054815) (lf 6376054815))) (node (node (lf 117110136316053) (lf 3244337) (lf 9003056044246666379320) (lf 117110136316053)) (node (lf 1369155863667154990) (lf 10469621788) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 112713566560397) (lf 9298023799943902789678) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944167) (lf 8707610875103090622472) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122774184073) (lf 3408225) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 116561118134336) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632900) (lf 96767426125872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007368015970476) (lf 9076861010750892507148) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 4630618117) (lf 16577650871) (lf 7674638250666331865110) (lf 4630618117)) (node (lf 15369347237) (lf 900805692213452828) (lf 15369347237) (lf 15369347237)) (node (lf 16980091053) (lf 9298023787849274884120) (lf 16980091053) (lf 16980091053)) (node (lf 1008925627771322520) (lf 96767425511456) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 112710479093893) (lf 3227913) (lf 8560172045895129923620) (lf 112710479093893)) (node (lf 97318390243469) (lf 1135017065582231619) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 9298023791147809767454) (lf 48933166948361) (lf 48933166948361)) (node (lf 106389051217826615441096736) (lf 972891879123910736) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 47832447049751) (lf 3391803) (lf 8560262142076933308496) (lf 47832447049751)) (node (lf 12282405043) (lf 123155906297886) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 9298023803242437673012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1892519) (lf 9002947931467330224136) (lf 1892519) (lf 1892519))) (node (node (lf 1269787) (lf 3244397) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 131955086458956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 1062934733338279944) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 6493992582353198022670) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1006706695) (lf 7852597337) (lf 882802288551657504) (lf 1006706695)) (node (lf 15637733541) (lf 963857187447791646) (lf 15637733541) (lf 15637733541)) (node (lf 1564855) (lf 7379409283991684235292) (lf 1564855) (lf 1564855)) (node (lf 1827019) (lf 828752501791981604) (lf 1827019) (lf 1827019))) (node (node (lf 96217938911367) (lf 3522841) (lf 9076590809066900946982) (lf 96217938911367)) (node (lf 34637904994319) (lf 1135023665269669972) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564270217) (lf 8264952087519248678956) (lf 14564270217) (lf 14564270217)) (node (lf 1892581) (lf 1099008061853302892) (lf 1892581) (lf 1892581))) (node (node (lf 118208171532423) (lf 3457353) (lf 9076897092324469669996) (lf 118208171532423)) (node (lf 93091568025198314593337364) (lf 100067235512366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192783) (lf 918839882334961728) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943787) (lf 882782497342226444) (lf 16040943787) (lf 16040943787))) (node (node (lf 846763051944411276) (lf 3539325) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416639157) (lf 138554572243056) (lf 12416639157) (lf 12416639157)) (node (lf 14564384979) (lf 1044920335097200652) (lf 14564384979) (lf 14564384979)) (node (lf 7583965233) (lf 9002893891570336563214) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1122313) (lf 139104597278908) (lf 1107999865461932064) (lf 1122313)) (node (lf 15637880969) (lf 1080959575597277230) (lf 15637880969) (lf 15637880969)) (node (lf 565315) (lf 7896071240443822080028) (lf 565315) (lf 565315)) (node (lf 8389369885) (lf 1098969578946330662) (lf 8389369885) (lf 8389369885))) (node (node (lf 1220629) (lf 3227941) (lf 9002947953457562779696) (lf 1220629)) (node (lf 131404458746023) (lf 109961363914776) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 7084360467899201519662) (lf 13758980235) (lf 13758980235)) (node (lf 7315693637) (lf 8707502788712033533960) (lf 7315693637) (lf 7315693637))) (node (node (lf 31337759301641) (lf 3539285) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002857885867424645268) (lf 117659824472116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 131956429430984) (lf 7822338331533634011208) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104127639757) (lf 8560081960708442816524) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 999886538786652302) (lf 13422362691) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 417835) (lf 711652309242986520) (lf 417835) (lf 417835)) (node (lf 48934106603593) (lf 936833944174329870) (lf 48934106603593) (lf 48934106603593)) (node (lf 1990771) (lf 6493992585651732906004) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1335431) (lf 1135041812513980628) (lf 9076861015148939018260) (lf 1335431)) (node (lf 1368227) (lf 83568118751256) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 7084369463003828371480) (lf 8389107765) (lf 8389107765)) (node (lf 119311441764505) (lf 1098963531162615828) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7674638258362913259556) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 105558351306816) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909065) (lf 7084360459103108497438) (lf 15503909065) (lf 15503909065)) (node (lf 15101321375) (lf 936856480001851419) (lf 15101321375) (lf 15101321375))) (node (node (lf 6641530511650192507012) (lf 3424565) (lf 9076897063737167347768) (lf 6641530511650192507012)) (node (lf 132503030849709) (lf 131951865233436) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724033677) (lf 7822338317239982850094) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927719) (lf 8707655911099364409352) (lf 7449927719) (lf 7449927719))) (node (node (lf 119307280507017) (lf 3162467) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107859607) (lf 138551351017536) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 698136016694919176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856929839) (lf 7969669057857863204878) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 9463472261) (lf 7986913385) (lf 9002947939163911618582) (lf 9463472261)) (node (lf 1368103) (lf 954852741669879836) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 8855337958876459368472) (lf 4362592311) (lf 4362592311)) (node (lf 778323) (lf 107760394469408) (lf 778323) (lf 778323))) (node (node (lf 918820095354028164) (lf 3178765) (lf 8781587017975575740452) (lf 918820095354028164)) (node (lf 130303739076749) (lf 963882476215304259) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 9298077834343338311710) (lf 57729796874249) (lf 57729796874249)) (node (lf 1013431976714764496) (lf 1098992668690514000) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 84023517546408279848181766) (lf 3522875) (lf 9003074071839315427408) (lf 84023517546408279848181766)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879407095882) (lf 7822338320538517733428) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16175145191) (lf 9003074032256896827400) (lf 16175145191) (lf 16175145191))) (node (node (lf 1302683) (lf 3285391) (lf 1302683) (lf 1302683)) (node (lf 35737953558581) (lf 15033172046) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 698136016963354636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 8781388847497343172622) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 2617368583) (lf 860217) (lf 1107982273275625504) (lf 2617368583)) (node (lf 12416508041) (lf 783720904101576748) (lf 12416508041) (lf 12416508041)) (node (lf 1581121) (lf 7527046286976412385308) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131))) (node (node (lf 95668115988618) (lf 3473693) (lf 8560262118987189125158) (lf 95668115988618)) (node (lf 61026049777679) (lf 1080987066810892384) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 7527091331768779194412) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925351) (lf 1099009161364930670) (lf 1925351) (lf 1925351))) (node (node (lf 7895918115861830975622) (lf 3457357) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025331) (lf 11677581358) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192777) (lf 9298077853035035983936) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930637) (lf 1071933684510359564) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 8117414155484147122316) (lf 10940022812) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639129) (lf 6641530511643681980440) (lf 12416639129) (lf 12416639129)) (node (lf 122610110881943) (lf 1107970729880502284) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074449) (lf 8707836058382994440206) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 9740205143286557491204) (lf 16510730462) (lf 1098997064119549984) (lf 9740205143286557491204)) (node (lf 1044936279761125512) (lf 98961281540148) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734412161093) (lf 8265042150715703230492) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304989) (lf 882802294390292528) (lf 15101304989) (lf 15101304989))) (node (node (lf 46731190542357) (lf 3162407) (lf 9002983982254581809200) (lf 46731190542357)) (node (lf 8781442908838841073806) (lf 117657945423896) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 7822230230848925761582) (lf 42336231399437) (lf 42336231399437)) (node (lf 6778560549) (lf 7674512142180183867400) (lf 6778560549) (lf 6778560549))) (node (node (lf 31338296188949) (lf 3473751) (lf 31338296188949) (lf 31338296188949)) (node (lf 34638441930775) (lf 105565330604086) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430150867) (lf 9298113886230101524552) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823949) (lf 7674674273965792755724) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 35736342749213) (lf 1335374) (lf 35736342749213) (lf 35736342749213)) (node (lf 1548467) (lf 6641602569237720039448) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 1071941932995690510) (lf 6510288983) (lf 6510288983)) (node (lf 16443662515) (lf 9002749779680795328532) (lf 16443662515) (lf 16443662515)))))) (node (node (node (node (node (lf 90117) (lf 8389566549) (lf 9002803822876323872788) (lf 90117)) (node (lf 35736342732825) (lf 15033172035) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564827) (lf 8855211858086892765208) (lf 1564827) (lf 1564827)) (node (lf 6510288981) (lf 738675560972320788) (lf 6510288981) (lf 6510288981))) (node (node (lf 10268778629) (lf 1024113) (lf 1099008059235991584) (lf 10268778629)) (node (lf 11611234443) (lf 1080962874132160564) (lf 11611234443) (lf 11611234443)) (node (lf 117111747322053) (lf 1134992876326469660) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 1071953478740197424) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321931657363) (lf 3326247) (lf 7969930289725995352120) (lf 86321931657363)) (node (lf 35737416622125) (lf 94568469331996) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 7527091332868290822190) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443613413) (lf 828737101985218568) (lf 16443613413) (lf 16443613413))) (node (node (lf 31338296188937) (lf 3391835) (lf 31338296188937) (lf 31338296188937)) (node (lf 34638307581975) (lf 117659958689846) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 9298239987019668127816) (lf 1744981) (lf 1744981)) (node (lf 139104127590605) (lf 7969876222341210996748) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 1089541) (lf 2023543) (lf 1107967979624333334) (lf 1089541)) (node (lf 10773132750418740527108) (lf 1134990677303123992) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559213) (lf 7379562404179991855128) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493337) (lf 882790749182656534) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9076590807967389319204) (lf 9887652997285959254020)) (node (lf 90673421238059478307651596) (lf 1080969474624847936) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 126458200129670) (lf 7527091324072197799966) (lf 126458200129670) (lf 126458200129670)) (node (lf 6510338081) (lf 1044942876092203076) (lf 6510338081) (lf 6510338081))) (node (node (lf 7822230220957885309060) (lf 3408183) (lf 9002947964452679057476) (lf 7822230220957885309060)) (node (lf 16174686381) (lf 100066161770526) (lf 16174686381) (lf 16174686381)) (node (lf 130305886822541) (lf 1080959575597367342) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908967) (lf 7674728314962298044424) (lf 1908967) (lf 1908967))) (node (node (lf 119309428007049) (lf 3178857) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968418967) (lf 123158724870216) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 747682759421771784) (lf 117112149942421) (lf 117112149942421)) (node (lf 13503521126143398363182) (lf 792711602964267022) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 11074117765) (lf 974905) (lf 936838887815544864) (lf 11074117765)) (node (lf 11745419399) (lf 1134992876326379548) (lf 11745419399) (lf 11745419399)) (node (lf 4228243487) (lf 7896161310237346398232) (lf 4228243487) (lf 4228243487)) (node (lf 679963) (lf 129752774836256) (lf 679963) (lf 679963))) (node (node (lf 1171471) (lf 3522835) (lf 8781695104366632828964) (lf 1171471)) (node (lf 8707709974640019669132) (lf 123151745400899) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270277) (lf 6715398563727063498796) (lf 14564270277) (lf 14564270277)) (node (lf 843877) (lf 1098997066737025112) (lf 843877) (lf 843877))) (node (node (lf 100615985504407) (lf 3178821) (lf 9003074076237361938520) (lf 100615985504407)) (node (lf 64324987412517) (lf 11543363628) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920488879339945998) (lf 8265006136212335362102) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1080992019110461640) (lf 7231790286609372577804) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 85835946946058649289785356) (lf 3187075) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 3825655833) (lf 131955623329876) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254295) (lf 747682759690207244) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695761) (lf 7231916388498450808846) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1122439) (lf 2072701) (lf 936856480001851424) (lf 1122439)) (node (lf 15637815461) (lf 94563235029036) (lf 15637815461) (lf 15637815461)) (node (lf 96716463925156082222497824) (lf 9297942725255005323292) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8389402717) (lf 792724804284579878) (lf 8389402717) (lf 8389402717))) (node (node (lf 82814444134824463330082835) (lf 3440927) (lf 7969876242132420296752) (lf 82814444134824463330082835)) (node (lf 97318524477583) (lf 85772107743256) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311039013001) (lf 8855337969871575646252) (lf 119311039013001) (lf 119311039013001)) (node (lf 1990819) (lf 8707493781512778776584) (lf 1990819) (lf 1990819))) (node (node (lf 1253401) (lf 3457359) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 138550143057966) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 7896161332227578953792) (lf 132505178579145) (lf 132505178579145)) (node (lf 110016824881924623630630956) (lf 8560027917512914272268) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 52228882882575) (lf 11543273516) (lf 52228882882575) (lf 52228882882575)) (node (lf 864792845495992472) (lf 8855139800492854706200) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116164759) (lf 738675560569667598) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057660081) (lf 8707538824106122330132) (lf 132507057660081) (lf 132507057660081))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664576213) (lf 9002893894868871446548) (lf 77978150488493595035746308)) (node (lf 10625612834976808796184) (lf 16912449603) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 855787295240175770) (lf 7822203197156533583896) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973385241) (lf 882790749048438804) (lf 5973385241) (lf 5973385241))) (node (node (lf 1138699) (lf 8389533761) (lf 6494001601647080685604) (lf 1138699)) (node (lf 8633859947400709554314) (lf 900819991971561526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377247941) (lf 7084324430306089467934) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338127) (lf 936849882931986459) (lf 6510338127) (lf 6510338127))) (node (node (lf 99516339658901) (lf 3457327) (lf 9002983986652628320312) (lf 99516339658901)) (node (lf 1369129474381430828) (lf 105563585773596) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130306155323595) (lf 7822284274044454305838) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443547813) (lf 7674584199774221926408) (lf 16443547813) (lf 16443547813))) (node (node (lf 84628054252200188107210772) (lf 3539291) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93696104703966975552176150) (lf 109964048269376) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972254741) (lf 1135039055815114830) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007368016167116) (lf 8781587004781436207116) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 4630585349) (lf 135805995245751) (lf 6494001593950499291158) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 810733699330375708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 7896071238244798824472) (lf 12685058205) (lf 12685058205)) (node (lf 8265118743802991411352) (lf 1071941933532561430) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 95118293049483) (lf 3383707) (lf 9076626836764408348708) (lf 95118293049483)) (node (lf 95119232770189) (lf 109956397858883) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874309) (lf 864777995108745246) (lf 57729796874309) (lf 57729796874309)) (node (lf 53332287299617) (lf 1098986071620747332) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 47830836387863) (lf 3211577) (lf 8781713136357328388164) (lf 47830836387863)) (node (lf 1466419) (lf 10603839518) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 7527136372163099492404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911015) (lf 7969930263337716285448) (lf 16040911015) (lf 16040911015))) (node (node (lf 7969822186296669536392) (lf 3342697) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 116561923440716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 936833943771676680) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040943791) (lf 1062927584633028622) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221798021) (lf 958569) (lf 1062940778772611104) (lf 13221798021)) (node (lf 11879637157) (lf 918821190502998046) (lf 11879637157) (lf 11879637157)) (node (lf 1581247) (lf 9298239960631389061144) (lf 1581247) (lf 1581247)) (node (lf 1810635) (lf 135250333057056) (lf 1810635) (lf 1810635))) (node (node (lf 9961593105863866925062) (lf 3375385) (lf 7231916401692590342182) (lf 9961593105863866925062)) (node (lf 26941189349391) (lf 1008922875703066708) (lf 26941189349391) (lf 26941189349391)) (node (lf 15638077641) (lf 6715425585324827770924) (lf 15638077641) (lf 15638077641)) (node (lf 876647) (lf 1099005862830047336) (lf 876647) (lf 876647))) (node (node (lf 118209782161559) (lf 3342661) (lf 9076861061328427384936) (lf 118209782161559)) (node (lf 64325255864341) (lf 131952938975276) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434573) (lf 7527172407557188288576) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906726091) (lf 9002686724887965515788) (lf 15906726091) (lf 15906726091))) (node (node (lf 85837127663780156267462668) (lf 3416479) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543129) (lf 138552827412566) (lf 4362543129) (lf 4362543129)) (node (lf 12618104419557713788950) (lf 882790748511567884) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7584161873) (lf 9076590795872761413646) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 11208417415) (lf 139104664527037) (lf 972891874627551264) (lf 11208417415)) (node (lf 12416589961) (lf 864786790463569966) (lf 12416589961) (lf 12416589961)) (node (lf 106115624304816) (lf 7379562406379015110684) (lf 106115624304816) (lf 106115624304816)) (node (lf 6241820701) (lf 1044926383417786406) (lf 6241820701) (lf 6241820701))) (node (node (lf 12013723795) (lf 3244321) (lf 9076680886557006659632) (lf 12013723795)) (node (lf 131403384971431) (lf 98966247473176) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 8855392013067104190508) (lf 1663051) (lf 1663051)) (node (lf 7852597349) (lf 7231763262812585050120) (lf 7852597349) (lf 7852597349))) (node (node (lf 48929945346069) (lf 3424597) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424759956) (lf 112162266251316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734856) (lf 8855446067257749012544) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104396091627) (lf 7231916387398939181068) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86441664369572614550798350) (lf 12214362166) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1007677) (lf 7084261376612771282968) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571222) (lf 828740405016592398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919390896) (lf 972858889278324756) (lf 1085498367919390896) (lf 1085498367919390896))))) (node (node (node (node (lf 1335429) (lf 139104664461493) (lf 9002983966861419020308) (lf 1335429)) (node (lf 303139) (lf 810737553325326360) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 7379508360984463310872) (lf 4362575901) (lf 4362575901)) (node (lf 103971162662587912732344344) (lf 1044920335634071572) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 13624254603) (lf 794689) (lf 8707610890496253411364) (lf 13624254603)) (node (lf 24741897609229) (lf 1008906378532118582) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026932878649892996) (lf 783713201815928862) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6375989279) (lf 1044936279022436408) (lf 6375989279) (lf 6375989279))) (node (node (lf 99516339626117) (lf 3309873) (lf 9076843020541638803512) (lf 99516339626117)) (node (lf 1369155863667154988) (lf 116558702215196) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130305886871693) (lf 7527172397661583638574) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986815079) (lf 7231916385199915925512) (lf 7986815079) (lf 7986815079))) (node (node (lf 101715094462613) (lf 3440993) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669491) (lf 117660629778496) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762089264516544363790356) (lf 127553751703656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298226494919463764140) (lf 9002677718788222386190) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 2483200005) (lf 135805189939383) (lf 7969786155846221561878) (lf 2483200005)) (node (lf 12148056197) (lf 918820090991370268) (lf 12148056197) (lf 12148056197)) (node (lf 16980091037) (lf 7527172385566955733016) (lf 16980091037) (lf 16980091037)) (node (lf 778333) (lf 101163324604448) (lf 778333) (lf 778333))) (node (node (lf 112711552835717) (lf 3260681) (lf 7969930278730879074340) (lf 112711552835717)) (node (lf 130304007577765) (lf 112161125417036) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 8855337962174994251806) (lf 57729259970569) (lf 57729259970569)) (node (lf 123710025179345) (lf 1044949473161969744) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 84022336846697872777953286) (lf 3440955) (lf 8707836094666878156880) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 131951999451166) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806795) (lf 900818886755680308) (lf 61028331806795) (lf 61028331806795)) (node (lf 1908841) (lf 8560262102494514708488) (lf 1908841) (lf 1908841))) (node (node (lf 237595) (lf 3309933) (lf 237595) (lf 237595)) (node (lf 9076653869361651826838) (lf 138552156323916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 1071941932593037320) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 7674584203072756809742) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1543577607) (lf 7852597305) (lf 972874282441244704) (lf 1543577607)) (node (lf 12416589991) (lf 1008893184392585246) (lf 12416589991) (lf 12416589991)) (node (lf 12819226783) (lf 711654508266242076) (lf 12819226783) (lf 12819226783)) (node (lf 1826971) (lf 882795697320525860) (lf 1826971) (lf 1826971))) (node (node (lf 783713206178758790) (lf 3375389) (lf 7674728331454972461094) (lf 783713206178758790)) (node (lf 61026184060943) (lf 1135023662652096579) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012041) (lf 8855247897879028072492) (lf 15638012041) (lf 15638012041)) (node (lf 1925349) (lf 1108015258624950299) (lf 1925349) (lf 1925349))) (node (node (lf 118209782210711) (lf 3375437) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593222676) (lf 105564793733166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750395977) (lf 7822338327135587500096) (lf 53331750395977) (lf 53331750395977)) (node (lf 1071986469458493610) (lf 936825693675978764) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 990878240020267148) (lf 3383707) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107974297) (lf 5829873772398985314328) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415315) (lf 1062934733606715404) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107241) (lf 7969930266636251168782) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1188963496369373188) (lf 139104060407996) (lf 1044953867785797664) (lf 1188963496369373188)) (node (lf 828759099600830600) (lf 1135002771931029550) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 614467) (lf 8855301932278463594524) (lf 614467) (lf 614467)) (node (lf 15101305045) (lf 1107976778201088038) (lf 15101305045) (lf 15101305045))) (node (node (lf 15944596496403) (lf 3260709) (lf 9076734929752535203888) (lf 15944596496403)) (node (lf 131403384938639) (lf 112160387203096) (lf 131403384938639) (lf 131403384938639)) (node (lf 128656552321162) (lf 7379508373079091216430) (lf 128656552321162) (lf 128656552321162)) (node (lf 7315693605) (lf 9002650693891923230728) (lf 7315693605) (lf 7315693605))) (node (node (lf 48929945346057) (lf 3359063) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 1080987069898653896) (lf 8855355999663247949896) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127639725) (lf 8781442889593360089100) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 999903581552459926) (lf 13690830883) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1007667) (lf 7822131139562495524888) (lf 1007667) (lf 1007667)) (node (lf 5973401685) (lf 972862741193359374) (lf 5973401685) (lf 5973401685)) (node (lf 7986913395) (lf 7674584206371291693076) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1204363) (lf 1135041812513980596) (lf 828744798566613014) (lf 1204363)) (node (lf 1400995) (lf 954852741401444376) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 819738700300075032) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509769) (lf 82471626735638) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 1155085) (lf 3195139) (lf 7969786163542802956324) (lf 1155085)) (node (lf 33538393350157) (lf 954868679756505152) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430052487) (lf 810734799580200990) (lf 14430052487) (lf 14430052487)) (node (lf 1827031) (lf 936856485035114564) (lf 1827031) (lf 1827031))) (node (node (lf 7822122132367603810436) (lf 3473717) (lf 7969930296323065118788) (lf 7822122132367603810436)) (node (lf 12953460911) (lf 138548935098396) (lf 12953460911) (lf 12953460911)) (node (lf 121510062301325) (lf 8855355985369596788782) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798631) (lf 8781442887394336833544) (lf 7986798631) (lf 7986798631))) (node (node (lf 119309428007063) (lf 3195235) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669479) (lf 112163608428616) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 698139315229851656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856700463) (lf 8707538820807587446798) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 10000343173) (lf 7986913369) (lf 8707836062781040951318) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 954848888547205148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592303) (lf 9298059816646293913624) (lf 4362592303) (lf 4362592303)) (node (lf 778315) (lf 114359611818016) (lf 778315) (lf 778315))) (node (node (lf 918828891447050372) (lf 3195149) (lf 9002947946860493013028) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 1080976068271767619) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745161) (lf 1080950779504345118) (lf 57730333745161) (lf 57730333745161)) (node (lf 123709958095064) (lf 1107999867945271376) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 87421443301523) (lf 3350935) (lf 9076861048134287851600) (lf 87421443301523)) (node (lf 8929043885775664726162) (lf 100067101294636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322848423588720623630) (lf 1080962874132250676) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 132506789388489) (lf 9076861008551869251592) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1269907) (lf 3482023) (lf 1269907) (lf 1269907)) (node (lf 31339772813337) (lf 16107044942) (lf 31339772813337) (lf 31339772813337)) (node (lf 9002984002601856041108) (lf 698139315498287116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913457) (lf 6494001589552452780046) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 2617434119) (lf 729145) (lf 882806686598234144) (lf 2617434119)) (node (lf 15637880999) (lf 810742495423397932) (lf 15637880999) (lf 15637880999)) (node (lf 35737953509409) (lf 6715398554930970476572) (lf 35737953509409) (lf 35737953509409)) (node (lf 999920077649821850) (lf 1062939682415673380) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 95668115988614) (lf 3490077) (lf 8707836071577133973542) (lf 95668115988614)) (node (lf 91276186993368266130636814) (lf 1135030262339436640) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906181) (lf 7527136367765052981292) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990887) (lf 1108016360619688046) (lf 1990887) (lf 1990887))) (node (node (lf 7896026205551489900690) (lf 3539277) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702322573461) (lf 116559910174766) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716465226540220488) (lf 954868679756595264) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 68727060930605) (lf 1098955282677235724) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1302559) (lf 10469531676) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 6715317487938654404632) (lf 12953526453) (lf 12953526453)) (node (lf 16577667287) (lf 698139315632504846) (lf 16577667287) (lf 16577667287)) (node (lf 132507192074417) (lf 9002983963562884136974) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1188989885655097350) (lf 16510730430) (lf 1108004263508508704) (lf 1188989885655097350)) (node (lf 1044936280432230536) (lf 954862087988478004) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926090784102505085681668) (lf 9298059818845317169180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832804045) (lf 936845489918836784) (lf 14832804045) (lf 14832804045))) (node (node (lf 46732801155093) (lf 3211559) (lf 8781713125362212110384) (lf 46732801155093)) (node (lf 8781505959783715651726) (lf 123155503644696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 8855247898978539700270) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906709733) (lf 7969660047360073564168) (lf 15906709733) (lf 15906709733))) (node (node (lf 48930482233365) (lf 3490135) (lf 48930482233365) (lf 48930482233365)) (node (lf 31339772698647) (lf 109963377180726) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 8855401035659521736776) (lf 16309199059) (lf 16309199059)) (node (lf 132507057823917) (lf 7969822179145682452492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 53328528793629) (lf 639043) (lf 53328528793629) (lf 53328528793629)) (node (lf 1548459) (lf 7084324427007554584600) (lf 1548459) (lf 1548459)) (node (lf 53332287348761) (lf 1098963530759962638) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880275) (lf 6494001592850987663380) (lf 16577880275) (lf 16577880275)))))) (node (node (node (node (node (lf 155653) (lf 8389566517) (lf 7969822183543728963604) (lf 155653)) (node (lf 53328528777241) (lf 16107462768) (lf 53328528777241) (lf 53328528777241)) (node (lf 1466539) (lf 6641611576436974796824) (lf 1466539) (lf 1466539)) (node (lf 53332287332377) (lf 747682760227078164) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 13490004101) (lf 1024097) (lf 1108015258624950304) (lf 13490004101)) (node (lf 15772000427) (lf 1135006073083625524) (lf 15772000427) (lf 15772000427)) (node (lf 125907840344261) (lf 8855401011470265925660) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353181) (lf 1098975076504469552) (lf 16980353181) (lf 16980353181))) (node (node (lf 117108257235091) (lf 3375405) (lf 8560226100085774745656) (lf 117108257235091)) (node (lf 62125695688749) (lf 95667980976156) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344237589254090412032012) (lf 819750794927980590) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676933) (lf 972852292208558088) (lf 15906676933) (lf 15906676933))) (node (node (lf 48930482233353) (lf 3440987) (lf 48930482233353) (lf 48930482233353)) (node (lf 65424633159703) (lf 123157516910646) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369477) (lf 8855446073854818779212) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104127590573) (lf 8560172032700990390284) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 872488965) (lf 7986667575) (lf 6493992586751244533782) (lf 872488965)) (node (lf 10773348927599370608674) (lf 711654507528044572) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559197) (lf 7527136356769936703512) (lf 12953559197) (lf 12953559197)) (node (lf 119311307448473) (lf 936833944711200790) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 9887797112474035109892) (lf 3482023) (lf 7674674287159932289060) (lf 9887797112474035109892)) (node (lf 90673421238057828838834188) (lf 1080969471201927232) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15436791942) (lf 8855256897381701435422) (lf 15436791942) (lf 15436791942)) (node (lf 6510321753) (lf 1044942873944719428) (lf 6510321753) (lf 6510321753))) (node (node (lf 1237015) (lf 3424567) (lf 9076734940747651481668) (lf 1237015)) (node (lf 132504104607917) (lf 105563719991326) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306960629901) (lf 8855392014166615818286) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257831) (lf 7969876220142187741192) (lf 15638257831) (lf 15638257831))) (node (node (lf 828746454143238280) (lf 3211625) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642742935) (lf 131954818023496) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510599237829) (lf 792718755695558664) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194347) (lf 882783596853854222) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 13221601413) (lf 7986815065) (lf 1044925280483049504) (lf 13221601413)) (node (lf 12282290311) (lf 783713201077731358) (lf 12282290311) (lf 12282290311)) (node (lf 12953575607) (lf 9298113859841822457880) (lf 12953575607) (lf 12953575607)) (node (lf 104576584825608356753915930) (lf 130852286480416) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 25840603750411) (lf 3277077) (lf 9003056033251550101540) (lf 25840603750411)) (node (lf 8707709976289488437388) (lf 131948912164931) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012101) (lf 7379481350381815316524) (lf 15638012101) (lf 15638012101)) (node (lf 876645) (lf 1108004263844298840) (lf 876645) (lf 876645))) (node (node (lf 118208171548823) (lf 3195205) (lf 9076861052532334362712) (lf 118208171548823)) (node (lf 64324987412501) (lf 116559775957036) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 8855301946572114755638) (lf 1712209) (lf 1712209)) (node (lf 7449976939) (lf 7674512144379207122956) (lf 7449976939) (lf 7449976939))) (node (node (lf 85837127537679366701088780) (lf 3219847) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35737953542169) (lf 138552693194836) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104422856315822162) (lf 792718755963994124) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 62129722695729) (lf 7674638246268285353998) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 10134610055) (lf 8389566573) (lf 972885277557686304) (lf 10134610055)) (node (lf 12416491657) (lf 1080958479508570156) (lf 12416491657) (lf 12416491657)) (node (lf 869299194305118384) (lf 7379508363183486566428) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510321693) (lf 882796796832153638) (lf 6510321693) (lf 6510321693))) (node (node (lf 10134659219) (lf 3473695) (lf 8707746005082144538672) (lf 10134659219)) (node (lf 131403519221927) (lf 86871619387416) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 7822338316140471222316) (lf 128107132035209) (lf 128107132035209)) (node (lf 1089999768121016482) (lf 6051171642093026263048) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 18143619768341) (lf 3244369) (lf 18143619768341) (lf 18143619768341)) (node (lf 134702322458773) (lf 100067638165556) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 8855392024062220468288) (lf 132506252353741) (lf 132506252353741)) (node (lf 110016382146554406048989228) (lf 9002749775282748817420) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86440483642843358226989070) (lf 11678277678) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516157) (lf 9297861658262689251352) (lf 516157) (lf 516157)) (node (lf 16577716439) (lf 747682759824424974) (lf 16577716439) (lf 16577716439)) (node (lf 132506789224625) (lf 9002686729286012026900) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 1106053) (lf 139104664576181) (lf 8707800032884510294036) (lf 1106053)) (node (lf 10625756950164884652056) (lf 734172511369134104) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1548349) (lf 8855220865286147522584) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 882786899080019988) (lf 6510288969) (lf 6510288969))) (node (node (lf 1006739467) (lf 8389402689) (lf 7674593222366639472676) (lf 1006739467)) (node (lf 1417261) (lf 100060793167926) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 7527046288075924013086) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338079) (lf 936849887965347896) (lf 6510338079) (lf 6510338079))) (node (node (lf 117108525703317) (lf 3506479) (lf 9076770962947600744504) (lf 117108525703317)) (node (lf 11216124835161333678124) (lf 109961632350236) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912724082829) (lf 7896071250339426730030) (lf 114912724082829) (lf 114912724082829)) (node (lf 15369543845) (lf 8707601867903835865096) (lf 15369543845) (lf 15369543845))) (node (node (lf 84628054252200188107210760) (lf 3318163) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 93696104730989123407757334) (lf 112163071557696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995510293) (lf 9298239994716249522262) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298240007368016167084) (lf 8560262104693537964044) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 1409392645) (lf 16577781975) (lf 7674593214670058078230) (lf 1409392645)) (node (lf 12148121765) (lf 864776894858919964) (lf 12148121765) (lf 12148121765)) (node (lf 16980091061) (lf 8265006119719660945432) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627905638552) (lf 90170355646496) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 112710479093899) (lf 3178761) (lf 7674728330355460833316) (lf 112710479093899)) (node (lf 130303739125925) (lf 954873077803057219) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 7896071241543333707806) (lf 44535120437257) (lf 44535120437257)) (node (lf 6510288929) (lf 1107993270875504708) (lf 6510288929) (lf 6510288929))) (node (node (lf 47832447000599) (lf 3277113) (lf 9003074065242245660740) (lf 47832447000599)) (node (lf 3691421747) (lf 116558836432926) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 864790089736650804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023655) (lf 8560226073697495678984) (lf 2023655) (lf 2023655))) (node (node (lf 972878684850667656) (lf 3539307) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 972862740790706184) (lf 134704738771093) (lf 134704738771093)) (node (lf 16040911023) (lf 1107963581577822222) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 7231862348606289805445) (lf 958553) (lf 1071947978161569824) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 86866653634590) (lf 12416508069) (lf 12416508069)) (node (lf 12819292335) (lf 6420178592157042720796) (lf 12819292335) (lf 12819292335)) (node (lf 1810587) (lf 747687708499165220) (lf 1810587) (lf 1810587))) (node (node (lf 9961593105864873598982) (lf 3408153) (lf 7674638259462424887334) (lf 9961593105864873598982)) (node (lf 26941189316623) (lf 1008922871206674499) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399305) (lf 7527082324569524437036) (lf 14027399305) (lf 14027399305)) (node (lf 843843) (lf 1108013062084804712) (lf 843843) (lf 843843))) (node (node (lf 118208171532435) (lf 3375433) (lf 9076897090125446414440) (lf 118208171532435)) (node (lf 64324987297813) (lf 138550008840236) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412361) (lf 900825483825446976) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726059) (lf 738667307118886924) (lf 15906726059) (lf 15906726059))) (node (node (lf 103914386137229) (lf 3441021) (lf 103914386137229) (lf 103914386137229)) (node (lf 11511056563710617616408) (lf 131956428636256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12618104422856315822102) (lf 936833944040112140) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 7584161841) (lf 7674728318260832927758) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1237127) (lf 139104597410012) (lf 1062963868517138464) (lf 1237127)) (node (lf 15637881009) (lf 918829992434565166) (lf 15637881009) (lf 15637881009)) (node (lf 106115624272048) (lf 7527136358968959959068) (lf 106115624272048) (lf 106115624272048)) (node (lf 8389369933) (lf 1062940781927301158) (lf 8389369933) (lf 8389369933))) (node (node (lf 14161207443) (lf 3178789) (lf 7969930285327948841008) (lf 14161207443)) (node (lf 131403384971407) (lf 100065759117336) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302231115) (lf 8855401020266358947884) (lf 5302231115) (lf 5302231115)) (node (lf 7047258181) (lf 7969633025762309292040) (lf 7047258181) (lf 7047258181))) (node (node (lf 18143619768329) (lf 3473749) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002839869819446395028) (lf 12080234548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131955422757064) (lf 9298167925027583557696) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057873101) (lf 7674638245168773726220) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86441664369572064459407374) (lf 12886237248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516147) (lf 7379409281792660979736) (lf 516147) (lf 516147)) (node (lf 1777753) (lf 882790748645785614) (lf 1777753) (lf 1777753)) (node (lf 1085498367650955440) (lf 1098959680723746836) (lf 1085498367650955440) (lf 1085498367650955440))))) (node (node (node (node (lf 1138823) (lf 139104664330421) (lf 9003056024455457079316) (lf 1138823)) (node (lf 319523) (lf 864774695835664408) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 7822230218754297856024) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509781) (lf 1062934734143586324) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 11476787339) (lf 7584096321) (lf 6789194542823244169252) (lf 11476787339)) (node (lf 33538393350181) (lf 1080963973643788342) (lf 33538393350181) (lf 33538393350181)) (node (lf 1026937276696404100) (lf 8855220868584682405918) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15101321431) (lf 1062950677531951160) (lf 15101321431) (lf 15101321431))) (node (node (lf 117110136348821) (lf 3375413) (lf 9003074058645175894072) (lf 117110136348821)) (node (lf 11879702701) (lf 117658213859356) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301381) (lf 900815588220796974) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047274535) (lf 7674638242969750470664) (lf 7047274535) (lf 7047274535))) (node (node (lf 119307280507029) (lf 3490145) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091751) (lf 123158187999296) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 129752774959212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007367613317292) (lf 675618011578810382) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 4630683653) (lf 1112522164304265398) (lf 7674728322658879438870) (lf 4630683653)) (node (lf 15369412773) (lf 89620667285532) (lf 15369412773) (lf 15369412773)) (node (lf 9298023808193998979228) (lf 7822320290746845429784) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 761939) (lf 107756703186971) (lf 761939) (lf 761939))) (node (node (lf 112711552966797) (lf 3293449) (lf 8560226089090658467876) (lf 112711552966797)) (node (lf 130304007577741) (lf 112155421147203) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333810761) (lf 9298059819944828796958) (lf 57730333810761) (lf 57730333810761)) (node (lf 123709890961617) (lf 1062963871671484496) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 84023517438318590189256710) (lf 3473723) (lf 8781623070961850581072) (lf 84023517438318590189256710)) (node (lf 16308936883) (lf 138549069316126) (lf 16308936883) (lf 16308936883)) (node (lf 61029271347279) (lf 7822320306140008218676) (lf 61029271347279) (lf 61029271347279)) (node (lf 7584161865) (lf 8707836055084459556872) (lf 7584161865) (lf 7584161865))) (node (node (lf 253979) (lf 3162479) (lf 253979) (lf 253979)) (node (lf 9076653868811560468630) (lf 14227767374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 1098963530357309448) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946225) (lf 7969732108252646506510) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2617319431) (lf 7852466233) (lf 1044931877552914464) (lf 2617319431)) (node (lf 11879637129) (lf 1080950779504255006) (lf 11879637129) (lf 11879637129)) (node (lf 1564847) (lf 8855148809891132719132) (lf 1564847) (lf 1564847)) (node (lf 1728715) (lf 936838892849070116) (lf 1728715) (lf 1728715))) (node (node (lf 86871016292486) (lf 3391773) (lf 8707745999584586399782) (lf 86871016292486)) (node (lf 25841409253391) (lf 1080981565829988419) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013061) (lf 9297969755648862617644) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990885) (lf 1108015261108060268) (lf 1990885) (lf 1990885))) (node (node (lf 118209782145159) (lf 3391821) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973740197) (lf 109962840309806) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 7896125303430559924288) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 1044912086343483404) (lf 1941613) (lf 1941613))) (node (node (lf 990895282651873428) (lf 10939990040) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953526455) (lf 6346382606463792283672) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748119) (lf 1071941932861472780) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107217) (lf 8707800029585975410702) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 9740205143286557491204) (lf 1139544861982818492) (lf 1062968266563715104) (lf 9740205143286557491204)) (node (lf 1044936280432230564) (lf 864790088998453300) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 680003) (lf 7527172387765978988572) (lf 680003) (lf 680003)) (node (lf 15101305037) (lf 828759098861748272) (lf 15101305037) (lf 15101305037))) (node (node (lf 46731190509587) (lf 3309861) (lf 8560262124484747264048) (lf 46731190509587)) (node (lf 7010555477762724118670) (lf 10201186328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 7527082325669036064814) (lf 1679437) (lf 1679437)) (node (lf 7852564549) (lf 666607513789169672) (lf 7852564549) (lf 7852564549))) (node (node (lf 48932092846103) (lf 3408215) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772796967) (lf 131953475846196) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 1135017065582280776) (lf 1728595) (lf 1728595)) (node (lf 130307900154029) (lf 9002803818478277361676) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 999903581552459918) (lf 13691543628) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 94905178124558540946620442) (lf 7895918115857467949080) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106603545) (lf 1044920335231418382) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896691) (lf 8560027921910960783380) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1335435) (lf 1135041812513849524) (lf 882787994900365334) (lf 1335435)) (node (lf 1466531) (lf 954846689523949592) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 7822239225953552613400) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509721) (lf 738675561106538518) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 42333143932939) (lf 3219847) (lf 8560081973902582349860) (lf 42333143932939)) (node (lf 59926672416781) (lf 963875879145463872) (lf 59926672416781) (lf 59926672416781)) (node (lf 15436792008) (lf 8855247890182446678046) (lf 15436792008) (lf 15436792008)) (node (lf 14967038111) (lf 936856482887630916) (lf 14967038111) (lf 14967038111))) (node (node (lf 7822230220957885309074) (lf 3506485) (lf 8560226106682844512324) (lf 7822230220957885309074)) (node (lf 16174686383) (lf 94568603549726) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323533) (lf 9298077843139431333934) (lf 130306155323533) (lf 130306155323533)) (node (lf 13208400242012188368934) (lf 9002803816279254106120) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 101715094446217) (lf 3309923) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 13422411848) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 698140414741495816) (lf 119311307530437) (lf 119311307530437)) (node (lf 13503521126143666995246) (lf 8781325797102559870990) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 11074084997) (lf 7986913337) (lf 9003074039953478221846) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 963856087936163868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592287) (lf 918817892102406168) (lf 4362592287) (lf 4362592287)) (node (lf 1007711) (lf 118753161642011) (lf 1007711) (lf 1007711))) (node (node (lf 918828892453707914) (lf 3244301) (lf 9076734923155465437220) (lf 918828892453707914)) (node (lf 8707709976289488486564) (lf 1135019264605519939) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101532535098593321028) (lf 8855392005370522796062) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 123709958095056) (lf 1044953871208480856) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 100615582834835) (lf 3375425) (lf 8781695132953935151192) (lf 100615582834835)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 12322920481182758551566) (lf 9298239976024551850036) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175145189) (lf 639588115048153100) (lf 16175145189) (lf 16175145189))) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 3825655861) (lf 16912449614) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 698140415009931276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584210993) (lf 7969741115451901263886) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 9597689991) (lf 7047159865) (lf 972878680487821344) (lf 9597689991)) (node (lf 15637733513) (lf 864785690951942188) (lf 15637733513) (lf 15637733513)) (node (lf 4362543153) (lf 7084333436405832597532) (lf 4362543153) (lf 4362543153)) (node (lf 1810525) (lf 1071946881670430756) (lf 1810525) (lf 1810525))) (node (node (lf 783713206178758790) (lf 3522845) (lf 9003074048749571244070) (lf 783713206178758790)) (node (lf 91277957943850287122169870) (lf 1135030259721961539) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119310502109321) (lf 8855301941074556616748) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892515) (lf 6493884492663606050824) (lf 1892515) (lf 1892515))) (node (node (lf 7896026202252887867526) (lf 3359055) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 117659421818926) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078771784) (lf 963875879145553984) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129722466349) (lf 1107962482066194444) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 18144022421519) (lf 10940039198) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115288703129) (lf 7084252369413516525592) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564384919) (lf 698140415144149006) (lf 14564384919) (lf 14564384919)) (node (lf 132507191877809) (lf 9076861011850404134926) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1188989885655097348) (lf 16510599358) (lf 1071984262045827104) (lf 1188989885655097348)) (node (lf 1044936280432214152) (lf 954862082686738484) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926681079912863791333380) (lf 918820091125661724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353237) (lf 972874286937866288) (lf 16980353237) (lf 16980353237))) (node (node (lf 46732801187861) (lf 3227943) (lf 9076861030542101807152) (lf 46732801187861)) (node (lf 8781505959783715618958) (lf 131951596797976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 9297969756748374245422) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443580645) (lf 8707529810309797806088) (lf 16443580645) (lf 16443580645))) (node (node (lf 31337759285257) (lf 3539287) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508519) (lf 112162400469046) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 9298122893429356281928) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091597) (lf 8560117989505461846028) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 35736342749209) (lf 14227767363) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548443) (lf 7379472332187444281368) (lf 1548443) (lf 1548443)) (node (lf 5973401673) (lf 1107970730014720014) (lf 5973401673) (lf 5973401673)) (node (lf 16577880243) (lf 7674593213570546450452) (lf 16577880243) (lf 16577880243)))))) (node (node (node (node (node (lf 90119) (lf 7852433461) (lf 9002839851673342902292) (lf 90119)) (node (lf 53330676293661) (lf 16107044931) (lf 53330676293661) (lf 53330676293661)) (node (lf 1466523) (lf 6715398552731947221016) (lf 1466523) (lf 1466523)) (node (lf 5973385289) (lf 792718756500865044) (lf 5973385289) (lf 5973385289))) (node (node (lf 13490135177) (lf 1024065) (lf 1108016358136594464) (lf 13490135177)) (node (lf 11745452171) (lf 1135006070465912884) (lf 11745452171) (lf 11745452171)) (node (lf 112713432342661) (lf 9298239962830412316700) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826911) (lf 1107982275759226928) (lf 1826911) (lf 1826911))) (node (node (lf 99516339626131) (lf 3457325) (lf 8707800052675719594040) (lf 99516339626131)) (node (lf 62126769446959) (lf 98966515908636) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939109294114947084) (lf 7822239238048180518958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676901) (lf 1107960283042938888) (lf 15906676901) (lf 15906676901))) (node (node (lf 48932092911641) (lf 3473755) (lf 48932092911641) (lf 48932092911641)) (node (lf 93694038668630720082395158) (lf 131953610063926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 46734814781461) (lf 9298239989218691383372) (lf 46734814781461) (lf 46734814781461)) (node (lf 130307497500845) (lf 8560226075896518934540) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1409359877) (lf 16577880279) (lf 7674584207470803320854) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 783715955829489692) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980123837) (lf 864774696573861912) (lf 16980123837) (lf 16980123837)) (node (lf 123709622395033) (lf 1044920335768289302) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 7969822192339821985828) (lf 9887797121270128132100)) (node (lf 97318390292645) (lf 1135012670153392192) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 7379562407478526738462) (lf 1646665) (lf 1646665)) (node (lf 6510321745) (lf 1062957274601717828) (lf 6510321745) (lf 6510321745))) (node (node (lf 17044108140563) (lf 3506487) (lf 8560262135479863541828) (lf 17044108140563)) (node (lf 16174817457) (lf 109961766567966) (lf 16174817457) (lf 16174817457)) (node (lf 8707854109071898132676) (lf 7084369478396991160372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577847527) (lf 8560172030501967134728) (lf 16577847527) (lf 16577847527))) (node (node (lf 972861642219094152) (lf 3228009) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322663) (lf 138551887888456) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237781) (lf 828747552714588168) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175194343) (lf 972855590743441422) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 11074183301) (lf 7986815033) (lf 1107975676205760544) (lf 11074183301)) (node (lf 100617059360903) (lf 864777994370547742) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 8855401009271242670104) (lf 12953575599) (lf 12953575599)) (node (lf 1827037) (lf 134148203479067) (lf 1827037) (lf 1827037))) (node (node (lf 43433863667727) (lf 3162391) (lf 9076843009546522525732) (lf 43433863667727)) (node (lf 1433647) (lf 138546787237955) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 7527055302971760164908) (lf 13490495625) (lf 13490495625)) (node (lf 827459) (lf 1062977065811017832) (lf 827459) (lf 827459))) (node (node (lf 100615582834823) (lf 3227973) (lf 9076897081329353392216) (lf 100615582834823)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 1080963973643878454) (lf 44535523156041) (lf 44535523156041)) (node (lf 109412288176133265261412394) (lf 8707529812508821061644) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 85837127663781805736280084) (lf 3375485) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362543157) (lf 123159664394326) (lf 4362543157) (lf 4362543157)) (node (lf 12617996333166656897046) (lf 792710508485935116) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7584194609) (lf 7969786151448175050766) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 11208351879) (lf 114852565098911132447113276) (lf 1062957271447273504) (lf 11208351879)) (node (lf 15637880997) (lf 1080958476085649452) (lf 15637880997) (lf 15637880997)) (node (lf 869299194305118384) (lf 7084369465202851627036) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6241820749) (lf 936839992360697894) (lf 6241820749) (lf 6241820749))) (node (node (lf 12013707411) (lf 3490079) (lf 8781532981377116962864) (lf 12013707411)) (node (lf 131403519221903) (lf 94568200896536) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906121) (lf 8265060173910305767468) (lf 128107668906121) (lf 128107668906121)) (node (lf 1876069) (lf 6124958618387998687240) (lf 1876069) (lf 1876069))) (node (node (lf 13745439023113) (lf 3375445) (lf 13745439023113) (lf 13745439023113)) (node (lf 6936804533563976614036) (lf 105565196386356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353737) (lf 8855401031261475225664) (lf 132506252353737) (lf 132506252353737)) (node (lf 110016824881924623630434348) (lf 6494001588452941152268) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 86441664234464075638292494) (lf 11677491246) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499763) (lf 6346391613663047041048) (lf 499763) (lf 499763)) (node (lf 14967038103) (lf 792718756098211854) (lf 14967038103) (lf 14967038103)) (node (lf 1085498367919587536) (lf 828743699054985236) (lf 1085498367919587536) (lf 1085498367919587536))))) (node (node (node (node (lf 1138821) (lf 134706483601589) (lf 9002947938064399990804) (lf 1138821)) (node (lf 10625756967207516225560) (lf 711652308504789016) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362575925) (lf 6715425574329711493144) (lf 4362575925) (lf 4362575925)) (node (lf 6510288921) (lf 936833944576983060) (lf 6510288921) (lf 6510288921))) (node (node (lf 9597722763) (lf 925793) (lf 7969741127546529169444) (lf 9597722763)) (node (lf 26941055131685) (lf 954863182198366262) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276964864197) (lf 6641611579735509680158) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6376054863) (lf 936849885817864248) (lf 6376054863) (lf 6376054863))) (node (node (lf 117108257235077) (lf 3178801) (lf 8707908139066776682552) (lf 117108257235077)) (node (lf 1369155862660497452) (lf 112160655638556) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130305886871749) (lf 8855301942174068244526) (lf 130305886871749) (lf 130305886871749)) (node (lf 1892455) (lf 6494001586253917896712) (lf 1892455) (lf 1892455))) (node (node (lf 84628054252200188107194376) (lf 3375457) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 93696104730988573316399126) (lf 12885540928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135043605) (lf 9298240000213807661152) (lf 64327135043605) (lf 64327135043605)) (node (lf 8855504637150434525356) (lf 8707908114877520871436) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 2483134469) (lf 16577781943) (lf 8707610882799672016918) (lf 2483134469)) (node (lf 11611185285) (lf 900809546141335580) (lf 11611185285) (lf 11611185285)) (node (lf 12684992669) (lf 8855301930079440338968) (lf 12684992669) (lf 12684992669)) (node (lf 977398781112287384) (lf 91269867290656) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 95118293049477) (lf 3211529) (lf 7969876235535350530084) (lf 95118293049477)) (node (lf 130303739125901) (lf 963880277192015939) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 8855301933377975222302) (lf 57730333745221) (lf 57730333745221)) (node (lf 6510223393) (lf 1107993268728021060) (lf 6510223393) (lf 6510223393))) (node (node (lf 30238650327059) (lf 3359035) (lf 9076861041537218084932) (lf 30238650327059)) (node (lf 3557187603) (lf 117658348077086) (lf 3557187603) (lf 3557187603)) (node (lf 8707854107422429315212) (lf 8855301945472603127860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781927) (lf 8707800026287440527368) (lf 16577781927) (lf 16577781927))) (node (node (lf 972878684850651272) (lf 3195245) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925142) (lf 123158993305676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 1044920334828765192) (lf 134705007206597) (lf 134705007206597)) (node (lf 1080995317913796782) (lf 6125057700878335901710) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 1105927) (lf 958521) (lf 1107976775717404704) (lf 1105927)) (node (lf 11208532105) (lf 954849988058832926) (lf 11208532105) (lf 11208532105)) (node (lf 12819292319) (lf 7084261378811794538524) (lf 12819292319) (lf 12819292319)) (node (lf 1827027) (lf 792723704772952100) (lf 1827027) (lf 1827027))) (node (node (lf 96217938911371) (lf 3424537) (lf 9002803832771928522790) (lf 96217938911371)) (node (lf 61026184060967) (lf 1080980466318344259) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638143177) (lf 7822230229749414133804) (lf 15638143177) (lf 15638143177)) (node (lf 106994141370981130044981282) (lf 1071986464089030764) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 118209782145171) (lf 3424585) (lf 9076870070726705397868) (lf 118209782145171)) (node (lf 93089501971846011145191444) (lf 98967723868206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843434569) (lf 8855337980866691924032) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943819) (lf 792710503452639244) (lf 16040943819) (lf 16040943819))) (node (node (lf 121506572181645) (lf 3506557) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248672278) (lf 972862741059141644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 62129454063665) (lf 7969876223440722624526) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1368199) (lf 139104597409980) (lf 1098992666072973344) (lf 1368199)) (node (lf 15637815433) (lf 954858784151855150) (lf 15637815433) (lf 15637815433)) (node (lf 106115490054320) (lf 864776895597117468) (lf 106115490054320) (lf 106115490054320)) (node (lf 6241755165) (lf 1071947981182058534) (lf 6241755165) (lf 6241755165))) (node (node (lf 7748434236364146507923) (lf 3195173) (lf 8707800048277673082928) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 105563317338136) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 9298239971626505338924) (lf 15772262603) (lf 15772262603)) (node (lf 7047258149) (lf 8559928836122088685576) (lf 7047258149) (lf 7047258149))) (node (node (lf 48930482233367) (lf 3490133) (lf 48930482233367) (lf 48930482233367)) (node (lf 9002857884217955877012) (lf 116560312827956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131956429430988) (lf 9298239982621621616704) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057873069) (lf 7969786150348663422988) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 855771350710796430) (lf 12885450816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007679) (lf 7526983234382605828120) (lf 1007679) (lf 1007679)) (node (lf 53332287348821) (lf 882783600545136654) (lf 53332287348821) (lf 53332287348821)) (node (lf 1085497268139327664) (lf 1107966880112705556) (lf 1085497268139327664) (lf 1085497268139327664))))) (node (node (node (node (lf 1204359) (lf 134705544077493) (lf 9003074038853966594068) (lf 1204359)) (node (lf 1351843) (lf 900809545872900120) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 9297969744653746339864) (lf 4094074909) (lf 4094074909)) (node (lf 119311441764553) (lf 1071941933398343700) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 13624270987) (lf 3162371) (lf 7231916400593078714404) (lf 13624270987)) (node (lf 26941055082509) (lf 918839882200670272) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276964839556) (lf 9297942726354516951070) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1843423) (lf 1071957876786708536) (lf 1843423) (lf 1843423))) (node (node (lf 117110136283269) (lf 3391797) (lf 9076861034940148318264) (lf 117110136283269)) (node (lf 106114751783085) (lf 123155772080156) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323589) (lf 9298059828740921819182) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986864231) (lf 7969786148149640167432) (lf 7986864231) (lf 7986864231))) (node (node (lf 101715094462601) (lf 3514795) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 131954281152576) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974708232082422267924) (lf 698134917183275016) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1957999) (lf 6124994650483552600078) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630814725) (lf 974965) (lf 8707800033984021921814) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 85767142006812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 8265042148516679974936) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 107762541953056) (lf 1007709) (lf 1007709))) (node (node (lf 774704907278172292) (lf 3326217) (lf 8707800041680603316260) (lf 774704907278172292)) (node (lf 130304812884133) (lf 954875276826345539) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933703852041) (lf 8855355976573503766558) (lf 48933703852041) (lf 48933703852041)) (node (lf 1013431976714764496) (lf 1071971070926241872) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 84023517546404981246148614) (lf 3506491) (lf 9002983999846767853648) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 95669054717996) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 9298059832039456702516) (lf 61028331806735) (lf 61028331806735)) (node (lf 13282160193960349040712) (lf 8781713103371979554824) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1286299) (lf 3244399) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 14362001486) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 1107970729612066824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211049) (lf 8560027918612425900046) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1543626759) (lf 860249) (lf 1071953475719790624) (lf 1543626759)) (node (lf 15637815463) (lf 1134993975838007326) (lf 15637815463) (lf 15637815463)) (node (lf 1564831) (lf 9297870667660967264284) (lf 1564831) (lf 1564831)) (node (lf 1728667) (lf 972867689868099620) (lf 1728667) (lf 1728667))) (node (node (lf 95667109314694) (lf 3440925) (lf 7969930279830390702118) (lf 95667109314694)) (node (lf 34637770711055) (lf 1135024762163740739) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 7084369473998944649260) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876131) (lf 1108015258960576620) (lf 1876131) (lf 1876131))) (node (node (lf 6715326495144419672198) (lf 3440973) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192781) (lf 8855355995265201438784) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722712109) (lf 1062926485121400844) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 990895282651873420) (lf 10201096216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288719513) (lf 6420169582758764707864) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967054551) (lf 1098963530625744908) (lf 14967054551) (lf 14967054551)) (node (lf 132507192107185) (lf 8560262105793049591822) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1188989884648439812) (lf 16577847519) (lf 1071975465952673824) (lf 1188989884648439812)) (node (lf 1044931881714614408) (lf 918833285130903604) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1613893) (lf 7822320292945868685340) (lf 1613893) (lf 1613893)) (node (lf 16980386013) (lf 828759096714264624) (lf 16980386013) (lf 16980386013))) (node (node (lf 29139004497941) (lf 3326245) (lf 8707836077074692112432) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 116558433779736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 810743595673223214) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852564517) (lf 6789068426640514777096) (lf 7852564517) (lf 7852564517))) (node (node (lf 18143619751945) (lf 3424599) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772796951) (lf 138550545711156) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839167571) (lf 8855392028460266979400) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091621) (lf 7231952416195958210572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 18144022470681) (lf 13690830915) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564861) (lf 8855148807692109463576) (lf 1564861) (lf 1564861)) (node (lf 53332287348809) (lf 1062934733740933134) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662547) (lf 8707601874500905631764) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1335443) (lf 1103514964915290292) (lf 936831191234117654) (lf 1335443)) (node (lf 1351717) (lf 963853888912908312) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 8264961083723387158552) (lf 8389107741) (lf 8389107741)) (node (lf 119311441666201) (lf 747682760361295894) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 42334217674763) (lf 3227907) (lf 8781442902787499622436) (lf 42334217674763)) (node (lf 33538124849165) (lf 1008911880586788928) (lf 33538124849165) (lf 33538124849165)) (node (lf 14362935430) (lf 9297969747952281223198) (lf 14362935430) (lf 14362935430)) (node (lf 1826975) (lf 972885282054144068) (lf 1826975) (lf 1826975))) (node (node (lf 7822230218758660702340) (lf 3522869) (lf 8707800059272789360708) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 95668115193886) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306960629957) (lf 954858784151945262) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927463) (lf 9076590792574226530312) (lf 16040927463) (lf 16040927463))) (node (node (lf 119307280490633) (lf 3342691) (lf 119307280490633) (lf 119307280490633)) (node (lf 100617327796375) (lf 116561655005256) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530389) (lf 85221278220296) (lf 119311307530389) (lf 119311307530389)) (node (lf 110620845065368920025317422) (lf 738668406630514702) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 13221568645) (lf 974953) (lf 9076861016248450646038) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 1008892084880957468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228309039) (lf 8855355973274968883224) (lf 4228309039) (lf 4228309039)) (node (lf 680011) (lf 118757658394656) (lf 680011) (lf 680011))) (node (node (lf 7527046286980775231620) (lf 3162383) (lf 8560262117887677497380) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 116553870327875) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101460473106039078920) (lf 8855401012569777553438) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 123709958062288) (lf 1062968269717995608) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 118207768879251) (lf 3408193) (lf 9003056061838852423768) (lf 118207768879251)) (node (lf 31339638579237) (lf 109962706092076) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465358) (lf 7527136373262611120182) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638241481) (lf 6493893502061884063756) (lf 15638241481) (lf 15638241481))) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 117661971955796) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834291348) (lf 85221546655756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856716849) (lf 8707610878401625505806) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 10134560903) (lf 13872483031964266987576) (lf 1098979471933243424) (lf 10134560903)) (node (lf 12416589989) (lf 918828892922937388) (lf 12416589989) (lf 12416589989)) (node (lf 4362543137) (lf 7527055294175667142684) (lf 4362543137) (lf 4362543137)) (node (lf 6510321749) (lf 1098968479434702884) (lf 6510321749) (lf 6510321749))) (node (node (lf 1204243) (lf 3359007) (lf 9076861025044543668262) (lf 1204243)) (node (lf 97318524510351) (lf 1135039058432458864) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 7527172396562072010796) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990891) (lf 7969624018563054534664) (lf 1990891) (lf 1990891))) (node (node (lf 7896026205551489900678) (lf 3408207) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973625493) (lf 123156980039726) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078755400) (lf 1080969471202017344) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68726792233005) (lf 6493992581253686394892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 52229017165839) (lf 10603749406) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622745) (lf 7379400274593406222360) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 85221680873486) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856721) (lf 9076870019049658892302) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 10268778631) (lf 15973728446) (lf 1099005860212703264) (lf 10268778631)) (node (lf 3154485291) (lf 963869282075697204) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 7822338307344378200092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832803997) (lf 1044931880975925296) (lf 14832803997) (lf 14832803997))) (node (node (lf 83418980732527781374738436) (lf 3260711) (lf 7674728341350577111096) (lf 83418980732527781374738436)) (node (lf 8781505959233624260750) (lf 138548666662936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 7084369475098456277038) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241477) (lf 9002677715489687502856) (lf 15638241477) (lf 15638241477))) (node (node (lf 48929945329673) (lf 3277145) (lf 48929945329673) (lf 48929945329673)) (node (lf 65424767508503) (lf 12214452278) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 8855446071655795523656) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091565) (lf 8707691942095406694412) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 53328528793625) (lf 14362001475) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564851) (lf 7527046284777389129752) (lf 1564851) (lf 1564851)) (node (lf 48934106505241) (lf 698140415546802196) (lf 48934106505241) (lf 48934106505241)) (node (lf 1108019665060905138) (lf 8707610881700160389140) (lf 1108019665060905138) (lf 1108019665060905138)))))))
set_option maxRecDepth 524288 in
private def p38834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac08d52d5909642ea969c00d002e4b462d68363023d4b3e41f90bc8bb320d4393920c8bab17642ea865aa59b0b3c11e52cb842a1c5436752c98dbe2062963c4710dea162423f5237898e48da962c06f23894b0e30c92c18af217aa95fc7f50e121b9295ec58b08fd48e638485a924714aee0b69042a5730e1495052b7805200947b052b580f24ace4c688b487671cb403184a287630ec41ff83b2a56300e493652af80ae077409a52238426488a950c21525414ab610a82cd047a0324955c8fd118326f446052a98bba128a953c011001a055a952c00d02b14a8e10a823d249601e2950c71500b608fa94fc21501c205a41bd823f026e23fc94ec9b911910dc603484a086db0dc41fc836ca53719cc34a86b8a533043433f85b8a52f176c24e529589ae1bfc3a152938c8e4a46228887ca51f057c7f3817f20b9057e0be81891fd5056e0af801702b545b60728118904319cc31086b8903b208436a881c8f2b006c056916c8f231e543698790a51b19dc2b386bca5170fdc43f52898ac219d429849079376241a943c27f05b94a163868236a507168c32d5281811e02da1cbc7f510350e4e1cb8393081509262278453049149fe3868237020e045401080ad092d49f622683aaa4f71b8c010527981ca056293bc9551396257a93ac44908d149ce49d89aa844f084c01782a1044d49c63a48792a4df023c06b526d811e02ea935c08f004149a63fa881e938f112423549bf87ea26fc4e3517f837245fc32d52678432499639782488d830c8423546bf8d82191c35f493987ea250449c492593822492931c709092e19fc2d9915483af06dc0eb5261811e02e292fc1bd036e02e292ec57b0ffd496e04780d4a4b3086c1418020a4af456c1f0811886fb0df411f5255888e119288cc0190dc94436249800f09e54426884885310a24432884d11910ba451a41ec83d10764422929c3fd08120aea928c2190e561b92927c21502da0e14039924d847e492e06d88aca49303b42ea8580a48f0ff432d5245a48a2ddc4018b6ea48b20144038bc4a48701dc477c8ef248327144574911937a244291fc737047a48f606d89a2921f270c487523b85020bd24b5c9c112d548e626e9237807e125291acb97163207e459949bf93a624ba115c213233e08aa451c8a3137d11f6238847ca467193432c852898d7084c1134c5198d631440fe8bdea463017c044522f95ca07e4577522d95f22bb40988ae4a4571c7c3a1522988e21bb4255847ca44f22f447852258fee196a911c3470dde00cc1145221902a21c290fc0e50235030634f845710fd02f605e800f018145a62279168a43b19ec2418528a4371a6c418887ca43321ec1cd82fca42f06d4220812903d148560da8443018e07aa909c81110161b920f9c1b903e54846225869710fa1c9c2138677241f21cc3a48122a41b1a5c905c44b10fd48262e4920792ee238a237c68110e5048e43888730fea1c0c372411d823a0044091446d88de0fdc236489d8092124244dc00b113a226a902c74f09e5480e049850d017548060369200919f270446752018bd246e28fbc5e923ed47fe22a8880a3fb1bfc24751fb8dde089a8fcc45110f516be2ed84a28b4316842d7865aa3ef0ea48ee51f58fea0e7441a51f38672102a8f8c331075947be024811ea3db0a3419451eb81ca0572496c9b9125947a610b804b0041479e2bc865aa3cb13148ea49b5938626d28f1cdf90cb54786386804b092525264c68948a3bf271447751dd8fea20d28edc33d07c547662ee84c9093d475e26591d58e4612828e9c5dd0992128a47bc04706ca047a450c8a111ed02660de809892ff26e44bf51d18e620bda8e7d1991bcd237e1178020821f043c46f51cd8a76472e45288e4a3931c1c3c751c784921cac3978880a38b1cc425051c3843209228e0c0e502ad46fe2b086b891b719e446d51bd885e07524aec95d021f274c4c74105820a043c01041d58cfe07528ddc67b0b6d46e639684a4a36f1cc425251b584321cc412451b3884a11aa8d8c6750ac214a28d7c947117b26f445e51ad884e11aa8d0c1b7234146ae4e9895c918b26e446249b1937a26c248fc7f5103122a6454891ea35319dc2168872a34f27144a251a5931e25ce4e9897292c723544c848a5914a258a4bdc99712f525de4518976a34725ec4cb8926a32f06dc8cb51a1884a075a8cfc949131a23d28abc68322ad467648c89c111ad465e3429196a33725144e289a4a33306e40de80d4a32f10cc0eb51958e921e328c7c31b231d464e4518925071146463908742939f229c4e7518f87c211928c6c0b103ad462e10d821d0815462614082c0a30f0fec17b5185887245aa8c1c93f11ab272c46a5181845a10a415d517f81da07ca48bc9cb122d45f61968350a2f717cc2bb8594a2f315dc2e4517780da12828bac2810852102a8b9c1b30ce2071a8b8c42b02164552455c8ab12e617228b7caf104062c328b6c1d703a610ac08f516b865a0e228b4c1b9028607ca8b3c6fd0e8545963848494933323b406dc9c311f1036606c801501b5226644c89990d9d242e4dd890aa2c7039401041f5837207d28b0c5790b7127264e589c8a2bf24f48aec9d311bd239e4cb88e6a2b70f6c8acc42108c9455e0db80b511b710bc0eb48a7914e236a0eac1b7021a07528aac1b703a9454e3a984090cb5) (ReplayFast.packedGroup 6 0x4d7c84682150e2a4ae411e92a1217a0dcc39691dd106a42ec3f886eb0e6e23e485c82d90f323ecc965806908e24c6c251535fa6aa42dc1299098a6bb1edc39b535b80f63c2a9acc215047d4c9e10a8715264d0aa63a682a8a6af10b4205530fa3d64c3a47cc0050e4e23e2932c06b04320ea49325355800a216485250b7a16e4d4e42b8004874f014c9a68761074d4d36013817f00f14b3610a92cca69301b424f53478bb64b3a99cc83921754c6e26190aca6231c5496f52d58dda1c443dd8736a16f42dc85952b7907242f2939c02b00ed410e82190bca16f0c04002873304ee01bc3989043217a42d62ed84a4a08720fc0024f61916e49cc39b4e55a4e622da47cd1dd25a914463e28736874f03840b58136800b42d439183a7094e001499f8f0a800b42d439183a7094e23e4002933900aa410c85a8723074e129c72a8385217a4d3485984b102e642b437f92f104da1ec484c9347001a01a424a84931f6619ec1668511093a1f862f287e08a2314442878f61256e42dc039829d116a0c3c4c68912a5c71c8c969c4a7094145de036931a800b42d4821826d000a42622cfc59f0cb5001685a8723074e129c9a490bd25a642cc00288f9a2ee409a002d339042a015438d823f11fe26e446488f9138622b42e1817300094b4e99c821500aa4d2485e871b047e23e44e188ad216a410c971935300da409c039816302ce3fcc9699310a6a74ce410a8055269242f438d823f216a4c6c81392bb216a4b8c47c89c3115a4ce402a8072a6930e9c25390b50e464ce402a821526a2409c9a690b3268e01a47d982cd047623e447f89c3137222b44649348a6a301b42f484a2a6930e9c99c8055216a1c8c253817326914d3685a8723269a0e9a99cd0b50e460e9c253933921194a7e02d929ea69f19ec2dc534b8e464cfa821d0b50e460e9c2539043267f018c2505043a67e42347858055216a4d1c036902726961bfc856802b269e42f438d924f20854d3e1d390b50dfe42b425890b30e464d362539296a6974294785934700da409c0b8933f211a0dec02a8215216a1c8c1d384a70e8609cc3ed90b90e3208fc47c88ff138626e445688c9269312742e08005826e00140395347874e129c8ea90b4a67f42d439183a7094e4ce603784a0935f27144d748bf938622fa4dbc9bd136d4c9614e86f10a024c92996c90f061d4c5e163830ea5e7085499652e18dfe4b82977c8f9138622b403952e78d2e1af2972d3391fe54b862d592e0925f274c49783f48ec323244dc88b2874f42d41d392e700d23ecc0318f0b00da409c037908d009e003499f92e5216605cc1669345262e01ec1c288af116a42f44e2898d135e2514480891325be1b2c361871925e642e485684c509264bc427a87b10fa60c4485b88870ec14b9699f84cf0e464b9445a898d12024b7c38d929721794b9e036806300de3c2c02780691f664234852902702e20dec9a29099249a1c6485c87db25ce4bba978c72325e14b9e8528723099e1d0c37e92e6a68b0854166807b249608ea9a1c44b08d54d063a887aea67f09b484c52df842a4b7a05ac0b502354cf637d87490fa61e3a99dc6df0f5d4c5e37f86fd215a4c5c85d5339833e00ec04453378896456a2dfc72309a612822ddc5bb0c9216fa995c42305750e9e1d38f0b216a09c499553358d321af2999c16520854cc633f81d2a65f1b4c3d7532d847a0c44487c90f11f14cae852932b04de4264852904308b611b45c5532b89ce4bba994c0350b16038423f81371286231e4e188c68d931b24361932786f608fa97cc04525f10d662d6881e85bf0d6416f840a86af0d741ab840a86fb08541be53258e8a1d92991c7fd08154c860708136a63f01048b1531b8e46133c95453018dba008297dc6fb008a131497cc5230925148629085110cb54bc637f930a8fc3178432d45af8e42133c2d743a7a16a0e9c97c42a985be0aa404a828a874f0e9c97593012165179e3fc840a874f1b0c98d92eb21661b24978908d00aa179c45788b5138a26344a28901047e08f41b987e125f642942f4924d204d0e861d083a708154c763e99308a63742dc37891e521594c6632886bca62f05cc029802b262b4b1c989d24100e94c4641b90baa61f3fcc0bb9042a61b006c05f52f9a16a4bac85992f926011f863f082c70e4609b484c82cf261242e21bec71b06f901f63a4878e80f701ec000807ca5f34bac859872325e2423402a85e7115e27144a2885b214a4bcc97c530b898a1d0a981c471005611fa3f0c7d30fc24c0c85c53098e921eba8f5c19323d54c1e3e9871f0f5d4c163e987aea6070b3c84c52f388e24bca2f3c7231caa01ec03b817302fe008c01592b7204e3fcc85684c50dfe125424984a30af216c428885e70cb54bce015847f258e162c97990bb06c63fca978d2f104b64292980c84121794bfe46a88e0a5fb0a2420552fb8e46128c41a84c50fea42b497a90baa5f342b426284a0a48349044a252f7839a048297ac02b258d4bce015847f258e160c85d86fd24d14bc697592ef90b642ca976c2150e360e1411f52eb8e464ba626784a0a5c3012497052e7909e42ea971c0230056009c97152e580f601dc0b3802300564b8e7f990ad0b561bfc970c4db0929493610a817106f6493403d52df859a08f296ec4570d3e07ca96dc00d0e124b662d48494a5af)) (q (ReplayFast.packedGroup 6 0x102c9b5c2af26d31d34863536786620d9a9b2c33924b94d8e14486e4a5070b4c3cf51af8ea2431e048828a819b033403091b6988f183c2fc8c46a18b1bc40468031053a029c8d7847ca187038495750a789f648a2848c58b08f5423e228840aa05319dc4364ff5872205727dbc05b264d3d8e1b185b481db1ca425240cda156134c8558081010e021400290a704ea423c7db9091213a0b3426884c7218642fc0768ff50e1e1c6c8638f631f6e01641b9902901993fd684890c320524a0a076d0bf01da1c3c38d90c7073a3d8e8ee884d218903b685f805925064d1c0ed808d02b249e47b180ed1fea182c3078601177e2f1c857c6730b6d423e855908f09a2215c7da508f800a42ac85384a709a2131c8578857211d48f630785f915f142be38a8857213642bc854d2a30f9e48f2853d0ab010209ac85384d1215242fa853d0ab04d6216404084d1214e42a68dc90a8a6c3115c9afc69f03e94d6e3e5928aa16319d42934ff5a16242fc00d80e501da3fd42c58af70b6e19ec33f80b8a18714dc25287292185493e018924ea6ab1bd423f53538b5612529a8d09b0b86428a93fc6ed1359033693f80cca68f0b348e34be983ba2fa299cc42522a94ab62c592aca66734840988d04a6631a7c0f853298d8611f2992c965128d4c6e1bd8b7aa6231a640f8521b8b664592855c063093d42a690d90ab108a42a2987cbbd110e2e3a822c4f1013140a681481dd20894b9627e847ca5a3466c945523da47a4a2a956d28b0dda00d44d291a708fd4a8e02c9310a5371c5411e528b8dda1cda942c72909454a0e02c82cd047a4aac066527fa55608ea927c4fd2451486e424921aa47f1ffc372521b90ba431a90cc69903e9484633c81d2a3f719d435e51c781964aac11e518d8e62128a8c2c7230945274e062889a939705ac99449c580a6493a4e1c0592559270602a92a2937b085c93f49bb88a248624d6c715247d14463748510934308648e3499f80a24c424cec7b52649265e02a92de8d93016c364483d907220f24cac21323f5057e0c1815e9317484490641c78366071a0f2c1b503c907ae0da81ea930f1a0c8c6486790c2219a112c2130449088e10982228453084c11441c9836607220e5c1b30395070e0d981c2838b06cc0e2447b88e211ea240c471090126161dc918483db06d40f641e9836a07a20f3c1b503cd08ee10a823a847b085411e4941895e4c3a071c94101c524a64a0892891d3250447448dd92822372468c94111a125be4cb89949277265c4b748b7927622da4acc9bb12b125464dd8950929f27044a7491993822462498c9cb1261227e4e5889e92ab272c4aa493393a624ca490c9d3124125964de896491d726f447548bb938a22ea44bc9c3112d1d1e4d687468e3b268438e46cf933e1b3a4c1c99d0d9d19164c58644930326143224935930e1912499c9810c8924c64c1864487eb24cc1fa48c3926a0fd244fc93107e9038e46180e28017227c0054897912e002a90ac1b726614766394849ca3a7185494d4249843209228dac2172509089e3798226a17b1a5c94550b78d264852859c06d23b1429603691d291b706dc46d40ef837603ba145c21b051507460db81d083a706dc0e941d9836e076211bc217046d0cee10e833a83e306e40f841ef837207ba846c72d26a10aa610d82a8a087114490d4ff380de46d2464c519092522d60a9824101b10b1609d8020800b22d4002805f26a642cc26885dd093d001645a88c900c21cc425080051fe6429445a84d1216d0afe15f83fb0589409e07881a89fe722d412c88c89313131c25048c9a04e42349aa88c9208524de32283f5126e26224dcc4af2505232645a806309a2232499992e4919322d402d83b3217a0e140d18005254223fc4dc88c9263604dc06f80e11fe600ec9689338a63722d426880630b82127a987c03525054be603192db8e5212821d9c4d10bb60eca967c70525f124de4cb8936a5770cf408f49039276240a95bc4f10a5948fe10a82cf0f7648fa954d23d0e6d42ee3e68736a16f217485950ad8e4e1d243724f0b801e035a3cac6830f2922d67858005047e129c25d90b3116a013c02a8053211a409c39892a8916b3c2c002823f096642b425d90b3094e22d42d58049092a1b4438490bb093a176c95b48b59e16001411f84bb2166129c45a90998bba4d2245acf0b1fe6009c95d8005047e12ec85984a7216e426481380e102ce4b3c2e085db217a22d409b88c9137223fc95092c521194b3e0028f0b047e12ec85984a7252e42f4967806f211a4bbc95c52cf847e4b2e253849ea52f1cb494b52bba14a3c2c11f84a7000a12cc85684bb257642ca95ec99112d3272c4b452bb800a214c42390bb217a4b6c2ed872d09454a0e23886ed257942e68c18462847f08fc821d35321653ece397839b23b926ae03691b6933703b42c0498d85c649ba4a2c06f236d23e62d89282916b0e1445a423f800a4d1c85b90991e164d5411f8055116b094c8464799842a0b6411e423f800a4b3c11f8799204e01b49aa8f0b073a4c3c9ad423f8f32409c03693551e16001445788b526be27144c6908d128a240410a8715047e0dcc8f58ff3004e410c03691eb1fe60014396935123ba130c85d90ad0dd6163c23fc47108fd1e66785879925764d6a3ccc005115e22dc45a89c5127626344cd89ab1202) (q (ReplayFast.packedGroup 6 0x3cec9c693d11f2200941368257222e437c38c93db094e4a7c7ee82d9047a2404959807302e240fc9f6c06d23a94a7e253802d1e7601a48c293e50b8244ec25684b7225e45149709177253e40629edd14f04ae437c0168f3b27a23e449c693db22764f049f28fdca7d713d49f4c6f908f94f9639193b8a7831c6401293c0a7b7453c12b90df04c643240168f3b27a23e4401293e527864f6a9f3c6f704514f96253802d1e764f447c88025271a01dc45791a727c6131489753e38df24b929f0c4ef0ea54f7e19883aea7bb45dc0d753db9fba4f663918370a71b00b479d805504ae437a080d38d02014f5e86f93d58e3208f29e9d145030a42129e8c26d222e4f3c8a7825721be1c640168f3b00aa098c864826d222e4f4c11e93a9058e0b6481f93d11fb94f4e0168f3b00524bba9e8c06524dd4f3e0168f3b279b060c84253cb90b645129e4c67710e54f1e48093c5a56601da9e1c71900aa4f0616c93bf80ee492c11e53bd896245129ddc17721094ee62658370a76f00b479d816702fe4ed681f917722894ece8eb91d52276133c27e909122894ec60168f3b04b645dc88b818922894ebe785903ea70f131424942a7854e102a785c16d210900b67858039005a4ebc88b81a300c613440444f0b805a13449d7911704b2437c9c390fd276240fc02d827122961c5413290c91f2200bc14b899511da036c96f8fdd00ba08f4163802d03463c2c04453b19f224ebc88b802d270e43f4132827104b243248a590df0dde0a5c38a93ad11e2477c48889a5276244ec3e78737061e129c167914f0bba47629d8d0b3005948c60cc9230a75f4ebc9cd519b88fa466c39b53af805a139c9a553ad805e0a5c63553ab806a0d1c11453a980b60dec9ac53a78bba42aa9d2c595274725ac4c053a18c8e17aa9ccc42923114e568ef89a50e6d4e463988988a713193c35c537f8a8a44bc10f90fd1f220afc295829709fa2ffa9bdc0370df2028c1a393759296228411450c3852e05d207fc1c11605028e2c5847e805b00b402f9145270e43f40518023007e00f401d8039225e432480c8f910b160a5c07f82972186409e257817481ff129c0ba40a3805a451407f8fdd00be4e1c87e902721be028c25384c709a61334897914b22761bb438a87cf0e6e4b444d28f91234e023c9c089412192406410b9162a18747548a5502780be1cc42508259222e134c9c440ff805a451406180a309a6452c81380fe8147017c0448197222e028c9c449c380b20b3438a92f2824f1eec9cc40a380be4752016d38721fa40fc0168f910072028c7ee805700c6049c8a584d304ba461404490df0b82058c13882cd222e0dec11d88ff253a4e8409c4127a28a049c38a80ff81fe437a093c0630146049c2e093910b82409c855412780c640fc0518fdd00ae00b47c88039228a4e1c87e89c321be0b3411e88fb11fe469c94e90270112058c861912f26ea049a9bbd2af21094dd60ce921b2211430e4a0937ea04f129c9bb49c381fe4512479c54915e9231628c913a824f4214861901881ff09649ba40a3805a3e448a280a301fe437c12c825d272903fe25388c52192131c269912f22964dec38a93808147451481f802d1f222314864805d00724e1c87e885b222e096413890df2296016c37780a3135a4e62051c127096a44bc89d88c90da20dc2016d03f228a00b47ee80a301fe23161328269272903fe02e809b270e43f486482bf005e0a5c59f8127225e00fc04481631386445c138819d2296421480c89950382181c07088f3118a03fa4e1c163007e270c90d885522a1270e1db90c9203203841a38b3904460db44798709118a12542c1810082eb1be4635919f08fd049e25484af2276475c8a540a3a28a021c253903f270e43f405190df024e445c13282712192452c01782970dde1c544ca91df134a1cdc26687cf2275049e1db817506f60ec457640a381364e1c4e190fc805b026c81f9145270e43f4046802d0146076c043812721be270e12c824f222e432415f817502d70a5c5734127a70e43f44e1871509a6452a051c02d010e00b4046903f00ae026c26384d3099a44bc8a5913b0a5611c401884fd249e27cc5948af31286049c44b402da70e43f404d903f228a00b40318089007a00ec86482bf20320a5c0b58ae6805b4e1c87e80c3207e45140169019033a421488b845b03ba028c2368b248bef100416040a383de07c498884490d3a2e2c5ca85f7172500b69c390fd011a40fc02b809b01c200b481390850382099486482bf04260a5c4f180a3001722f400553a183ba42129bbc4c7099a4dda9cfc22921914e7681f931b87624c6a9cdc85922954e6696d914ea72f4b848975395a6ea452a9c9c0630b7d4e468db90dea6ff4dfc80c529fa53e40fa9c7c4f50ad94e3646288f2a717215c8a2538990ba452a9c3c26f229609ac9c2c859222d4e0e085842b0d0645529c0c0370dde1cdc4d291a723be11f463584f5051a4ac29bfc85d033a445a9bec85d22894dee02e84cd22761f3c87e87b9229e4de6173926ea6ef44ec89791451fba42a487e826b26eb217488b52bb806e11fc1148583257542a638a90a8a6e7129c26184c9225e44ec3dc928a8a63248c1c4452b8a56192c2985091806a42429b8c2f30e56470a968d2d1249d167e2d3859e826703840b48132a6df160c19e811ca6db) (ReplayFast.packedGroup 6 0x452c377802d1e76014c06580011f2200948a78711250601da065c1cd2296263481f80cb21921bbc2e840cb805a3cec4c6903f00a600047c884a7039a452c25c913b09764514259912f004a3b5438691e10096142428a8495055616ac80c816700e6127c45680db019526360e6914b005a3cec25c913b097642cc8a245d180023e440168f3b004a014c2e888c19e1601ca2e8c02d1e7607348a584b3225e12ec8a284b92276129c0008f91004a3b5445788ad23be036c11480cb25961744155850909421b4436c910c8ba314542d2848f113a1c2480c834d22a1032e0e6914b229e01bc03490df01963f72155c5d70ba2196a000c1cd229600b479d8001094e12e425d84b32276451489780450a324fd48f084910dce1b4438490c90b0616ac85291510052406481f834d02ce0384080c101045100068a781cd22961c440168f3b0556432437788c10002015486f898d04a643f43dd8737255726a4959807a931b00b40e682ab04fa00b479d800100a23f7402a90df009e2632000c8c1039a452c15590c90dde00048a78711005a3cec9418078a36f13d423e48c1839a452c15590c90dde453c38891b711824a0e95989a926b946de0168f3b00a6015481f90df210a06148a285dd1355230600087e9805a01dc79d42ab800200b479d87e91fba014403b87e91fba453c0e6914b0e2222b495982ab136a26a487e87bb25161cdc89786c50dce4a0c9fa853722751fa63f490190086085c00081cd229600b479d808f00d2008406f925b03b64aac8db8079115a036c46388c10b82053409a903ea36f00b479d805300aa40fc86f814d236d4aae01693bb1e751fa60168f3b0086085c3f48fdd00d2023c01080e5207e014c0008077115a231c06d80df039a452c92d80d71182076c16385c1026a4a6c0b890df137b093488b48c180d2035c25282c70e624fca3f4c043000223043f490fc918300b479d8051229e07348a587110f760b4c03b88b1256624444d4830f25161cdc146912f0dd646d41b291508fd300b479d8051000201dc155c02d1e7601440e6914b229e22b406d824b21be032e16c929a800307348a5914f005a3cec0008023000600a40158027219244bc80c870d27ea44ec3dc82ab137a3f743f4824b21be0b6406592ab25351fa68a781cd229644ec3dc8711005a3cec87e87e905a64d1c5d280cb21be130c460824d228a22c488b93f9831201ea4dec70d27ea023c03489bd05621fa45dd49bd937a02da155c02d1e7600ac897802921921c349fa913b004e40648a785371fba023c03480d723d20b1c072903f27f200b479d8027203200ac897802921921c349fa913b229e14dc7ee808f00d247a407380d724b6114c0e6914b0f72008c3888ed50e6e1bac8a885b306ca207411b84310556102a9fcc02d1e7600ac8978001039a452c4d189a901b64acc94d807b21be05cc39893f7a28a130c25053f589824c7a9f9d29b21bd4fc64289144a7df1c449ae53e78df2028a9edc6f908fa31ac27a828d24d94f5e37f84d7263d4f4603b80251f214ebe024921aa63f0114464529f8cce15dc2aec50712b224d20e6c55d005a3cec9f2913b039a00040298055207e437c8bb93b1228a12dc03d88af259a469c8ef912f11724f9489d802d1e7645dc8a284b7043201a49f193af1f224064047931e839b453c94f90fd005a3cec0e69019004e4edc03988ad01b60ba486f88af23be1574966912f11724ebe37c93ab272f096c88b52cd80d247920e6c55d27ca44ec034802d1e764b340e6802b23ca44ba966c02d1e7612dc25693972289073694f90fd229e15749f2913b00d200b479d8077115e22b445891a701b624444b282e921be08649668f91011e01040e6802101ca40fa966d1d5098a44bc9f188b984a243220e6c125229e4a7c87e82e921be08642ae80690e46023c02081cd2386008419b825b075e092406e42ef826e170425242e98e324b320e6c041253e43f48a7855d27ca44ec3df8ed5058e0c3c188828d08b222e4842845b222e073417793d6839b0734020808f00d2462c01080e70206041c20582e9076a0f8a45cc08f27ca44ec03480bf09ea157c84291d50d56133c8a2455da53e43f48a7802d1e763f742ae91171172036c3d1825b21bd22e62ae911727a200b479d929f21fa014445688b900ee01cc9ed8f91011a4ebc9db9018a75f4f6c7c884a7005a3cec9f393af225d4f9e9e886ff0092099c24990c909ea0a5c05353db894e00b479d93b7203201049ed912f25c2451425b86ff27cd4f6e0168f3b275f12c48a29177275d4f460168f3b0052099c864455d805a3cec94f90fd229e4f6c7c8855d004600a40158027219244bc80c870125c245140c493d1115a01ec25384b727cf232489d53d1805a3cec06d87a321be1b2e03791e48abb00b479d929f21fa453c1698051276a22bc45691df01b626d43d190df0e4a4f442ae86cb0f62094486491670f4245423d1c719132d1e861a493e68abb00b479d8051253e43f49da914f27a222c44b284a70996133c89d91450f7e1aa42ae46cb8f421b2c3d153d1a7a2453a9edc02d1e764a7c87e914f05a60144012808d276a22b445f80cb27a314dc9e884cb22754ed60168f3b00e606240b893b4a7a300b479d929f21fa01448a793ed207e47540b8806f00e6437c456871901b6265a94fd14f005a)))) (q (q (ReplayFast.packedGroup 6 0x1bdc1a6807311de08a20b5c2211306452c14a802d1e763f740e690fd00021cac02888b9219200a49da88af1162469c8ef88eb0f4245440b5903f02e24bdc1d2912f067a0d1c37c9019073e4ef408e416b805a3cec9e6806b1306452c0168f3b039a43f445c90c900523f7402893b5115e477c3d091510dfa469c110829500021cac10c83a5067a0d1c80c80e50e86129c9a08f91057e05aa9a0d341008244bc95dc6f925754f4634e81f49173260c128914a8443260c8a582951fba00043958163044244bc12d911711724bde37f83a5068e0d2480c91510b66012426284948443260c8a5802d1e763f74028822122a24e5c0168f3b00564ed445791df0f4222e2110c02d1e7600ac7ee8051039a43f40b180010e560a544c1914b25ee01d445791df04a2432437c93ad04423e429dec1bf210a077422d820a8443260c8a593d3005a3cec0158fdd00a2058c000872b052a260c8a592f700ea22c447588af23be469c23e84f51306452c12890c918d60a3411080bca5ef1bf42538742873f00b479d802b0b0616b49de847e8443073487e89832296088481f81631fba06fc84281dd0416116c9cb422182c6260c8a58295005a3cec7ee81cd21fa0004395821900a23b54035825b222e0e7c8e18251058e0bc417590c9005201cc45788b1234e477c48887a122a21bf41d2833d068e40640ca80e5210a451422d830b04420a5c7c89341225e12c423f858325ee102c9e5c7f906754d0602085b30042125c0568120874b00b479d802900a201cc45791df0f42454437e83a504510e7e4c1914b02c60a547ee80010e560e7c45c802d1e7601440148073115e477c985c2290dce0e9637c930b225d0e7e1cf83a5052a00043958ed52796102c1759340a79704f40168f3b1306452c12d911702c63f7402893cb27a244bc0158073115e469c9f79019068e22e29f7c02d1e7600ac0ca9145096211fc9e9c6f911714f461fd833d1306452c12d911700d6086437f825121920d241a39151203201242d993d0a7970fec19e813d1306452c12d911700d600b479d8fdd039a43f410c80510b064f2c89786ff04a243241a3901900924f4697b8021208a125a9e5c583067a04f40168f3b04b6445c0b1802b00e622bc8ef825121920d1c37c9019275a3e4497bc04125ed260e0168f3b039a43f47ee80010e56014403792d3130644bc0158077115e22b48d391df118e4f2c25284a10b8213248a289b9258e40648a893d127a6037c072903f02e64dda9e9c6ed005a3cec015847f0b0623dc864871d257601047c853d1930644bc37680010e5601bc969802d1e7600ac7ee8051039a43f403b88af234e11fc9e584a10992451425285c11372406414a88ad117e231c9e8860302c600b479d805100ee22c447588af23be217488b824d0326432481f9085132a0774184820ea7a30004395802d1e760144305885d222e2bf40c983d9207e42148e192af03ba0b1c00480c8a79700b479d8983225e00ac000872b00de4b4c3768fdd00a2073487e8077115e469c23e84f508fe160c8ef8733052a3b5489d87cf09fa3e4425284a109ee13a430f82ab0c36177481f8c4902ce4f2c0e79018989331042a48c48a79700b479d816702e2406488b811d049a0cf49cf535392ea17124c1c0010e5601bc42b93f6927301142484127824e1f3c260913a8e8f130c9a942959fba073487e82d105291c7637793ac85a30004395806f05a113de049920485a31ccc42b87ef228a132425042958f6200b479d823900a200043cb8ed31dae452c3a087d90e7a094412d913b2192445c109802908ba4ed445788b12566469c8ef89110f420c4c1889151051e0a5c14a82d11f224f2c8978471095a1be423f822908fa160c19e833f09ee207c49c87f10e8e1c744c153cb808a12542d493caa7770c442309084a6fb12942ee937ca6e7187c9c5534792220c3a8a7c6ef131926f63a8828a839b073412b914a8ba300a403b41cd84a64e12065c6df0da6207a000c9bd0ba240fc06580011f22453c0e6914b0e2200b479d89a925664b2c7ee8065268e00b479d80011f22032c4d492b31e154b6637787110f764e549d649bda29e032c0e6914b137a432437793eea5970094886c05100ed26f68a781cd22961edc4de9145221a4acc4d480cb229e07348a5871125161cdc89786e70dd6012c96c9150937b443445680db229e07348a5802d1e7626f486f805505d24b2a4dec1cd229621744de510d8ba240fc06580011f22453c0e6914b0e2200b479d910d009e4d1e02a90df00f64d1c89d87b925a244bc9e9935d8bba130c8c653478e6200b479d90a527a54436065802d1e7600049e84f0b804a01da2e8c0cb005a3cec0008f91004a014c78585d1219200b479d8053019600047c8914f039a452c38888af2566469c4d4910d22763d8492786e70dd644bc8a8804b268e445c42e914525b34dcc96c53478ba243240168f3b229e014c45680db268d443645680db0ba243240168f3b00a6453c0e6914b221a451442e9117268f097c12690fd05d2437a965d0fd10ba097c88b510da56626a42e890c925961ec488652cb8196453c0e6914b0e221cdc94586e70dd644bc8a884d50b524a0e0258494a21b4acc4d480cb229e07348a587110f6e4a2c5d284d5225d3c2e78580789ec3009438887b9131b3d8403b45d1839a) (q (ReplayFast.packedGroup 6 0x23ac1108459210a060c4c18437088a112418581bf041608440ee903f067e06543569144867f0884072806d02ad0c2e0168f3b08b200247ee80510b4644bc0158077116624b445791a7044205ac86f85b10616454437a92c708fe45140ca903f100e2312185c459001200b479d8fdd00a2168c897802b00ee22c4488822102d6437c90d833f2192011c3858237051a0c84185433fa43600240168f3b1fba01442d1912f005601dc45791a7273a11fc23e866704420e7c2d88183116223ac8ef8ed31dae31ac1148415067e4abc10582110d1a077481f80e5032a04848a280410b0a3e4427c8293126d4abe146921b005a3cec2d1912f005600247ee805100ee22bc8d3939d08fa13d4110839f276e0284090930d1f21486e9ce8009005a3cec7ee80510b4644bc0158077115e477c9578220930700b479d9117210a060c22c80091fba01442d1912f005601dc45888eb115e477c8d382211306486c07286a1042206fc2d88195228a4b1c8a8939d073e4edc09092af867a4aba9dbc02d1e76168c897802b00123f740288077115e469c23e91df0442011c02090c91f220284635536fa32e207290dc02d1e76445c842818308b200247ee80510b4644bc0158077116223ac90d85b1037e1094105846506362ba40638af4a43708844c1802d1e76445c0048fdd00a2168c897802b00ee22bc8d38195228a4e7423f936f24354e76004802d1e763f7402885a3225e00ac03b88ad01b605ac86f86c30df21bb496f90c92296098c87e536f805a3cec2d1912f005600247ee805100ee22bc8d392c722a2477c1108603077a2dcc957c22906ca432290dc6030be62e140a58bc69307421488b816b21be3f7481f83b103de0dec0ee8b228b6300240168f3b1fba01442d1912f005601dc45791df234e08842d8804721921be423f936f045116c6004802d1e763f7402885a3225e00ac03b88b3125a22bc8ef91a7044205ac86f85b1067a231481f80e5243e4aec2c190c908fe0d9437a9150918b05c41bd83cc8b6300240168f3b1fba01442d1912f005601dc45680db115e469c110816b21be04748b68583207e1b2423f4009800200b479d85a3225e12cc8a5871f094e12742e084b1228a45dc81f816b21be3f7402885b1115a22fc463908502da0774957813900120dec0649117059a09b487e48c1825e226a2d8c5a3225e00b479d84b1228a12cc8a59177207e00ac7ee80511181168e110816b21be00b479d8fdd00a23b4c76b85a31f2216c48a292e10b56452c4c190c900520b5c03b84a70972231444e42d78dde00a438a8051115e22b48ef80db132a08a44cf929b26b20cb420a82d505ae241649789050545260e11080490b62451438687468b6316c41108049098a486c42691508b47088402485a32296260c90d915127e2168c8a582210092260c90d91510dd605ac86f8715005a3cec7ee808d004a014400085ab092a124436886d30e1a13d4864939d115e23ec03b823d132e12e416390fd22761f743d7539d805a3cec01288bb23be02943d08229037e445c9cdc33d2617068408e49839306130c8a249d38db64cea4c1c5a30b63215c8a545a38dfe088497080010e3e012426284950b4616c432891d5093a01b42f545b184421bfc02484c5092a16c49c380010e3e026c76a852d11f21f6424e86950ae10e9601384b10145088680c802d1e760e9488b817d02d6437c0138fdd00a201cc45680db04424b7c87e8983273609e24c1c02d1e76009c028817d00e64ed445791df00021c7c13190c9068e4c2a110cfdd005a3cec028816b21be406401383a5222e05f44c1913b00e604cc81f88af234e1b0c38a914b22ee451425b939d044104ce45688c701b622bc10a93a906f60384366823b13a604ca9ced3b7229600b479d901902d60e9488b817d098a2bc49ee9117273a437a9dbc02d1e76406401383a5222e3f74028817d00e622bc8ef922321921c34025885310ba45448a293418b52130c24a4983930643f480c9341005a3cec1d2911702fa009c7ee805100e64edc9cd90c8a76f22bc8ef802d1e76009c0008347244608a48a586f90e3e4a54897539b84c64e6a185d0fd059a0c2a9dac0010fb64e6a9c5c3470445260e80c802d1e760e9488b817d02d6437c0138fdd00a20b344c18073229622b406d823b06f640fc26593eca68300043ee87d921fa260c8a552f78652098c1468c6b21910e9680c83a522964e2c1d2914b130643f40b590df0e2a00b479d80271fba014497b8077115a4acc46389a9268244ec9cb86ef04be43229cbc7cb0e6d4a0e3869282a6ef177425251a3a34617229a0c001005a3cec39484c9214a127481f85c101c2059c9bb52f7805a3cec01380510002129c25c913b0e52429424e903f0b8203840b38073115a231c9bb498382d6437c0168f3b004e3f74028800125462404959807300ee059c0bf84b9207e451489d872921490e969db83a491731f6494a43a5805a3cec0138fdd00a201cc0b590df005a3cec13390c900021c7c0138fdd00a222bc45688b1234e477c06d891112ca09b487e82cd25be07343619151275a1bf47c888b9228a0e9425384b70e861f6489d48b980021c7c26787430f624eea1d2c02d1e76009c051912f25e24fd402287b122764e1c27a86a90abd0a5625393c48443028c897416b9306452c0b59396839b) (ReplayFast.packedGroup 6 0x3cec0158471024e0024364837b139611f409b901909fa037c023926b1f2104d60168f3b0056451425392c722a2022c39f80090df24f8c11480a308fe3e4419e90190b06023c40f80410dc61fdc010869b01ca17aa093c00101161c7c004802d1e76013c0298055271a40fc86f93b105e609447f9820d0996131486484a506b244ec0a5808f26fd022e000802d1e76452c09c90c90116013c0298055207e437c126872b26fa445a045c1392192452c0048001005a3cec3948069041a4b4c0939019004e1fa445791a708be44ec04590fd04be4de488b8f9110ba493c8a284c3225d022e8a581272032117c89d80010e52002403492d3005a3cec01387e9256626a445791a7094a083418087cf0116130c2ee861f0c3644bc81f86ed08fa4a2c0b38c490e2a0b4486f408ba296049c80c845f22761f3c09c90c900021ca4004806925a600b479d80270fd24acc4d488b1122222b446380db115e12942e0820d228a13a40bf885110ba012c8a89117049a0d8486f91b5042a1c5494d9359051a1cdc163837306261b1c22c83e3118640fc07081351136076c04580dc9187051406c445f80021ca4004806925a608340168f3b0982132422f4127a2964e1446181392192011c8a580010e52002403492d3005a3cec126825f06be437c87e8715024e268c4d389a901b62444959935906e60f8c22c87cd0fd200ac4754127a29604e4864824d21be1c5412f90fd11860004394800900d24b4c0168f3b12264acc47b812724e644ba47bd14b00021ca4004806925a6083409c90c9005a3cec9458737225e1bac2619151228a16cc47b80e500f605cc81f4913a29604e4864824d21be1c5412f90fd06be230c02380010e52002403492d31202244c9ac837307c611643e6928b11d744bc8da828d06252316073833a9187452c0008729001201a42529373041922d64de840a8b47019c9b8445fa25e082c8a2439f8dde00a445788ad23be036c4ca82292536105413f8380870700a4921871c8273087c0048001005a1ca403484a502723e44047937904fa09dc9b882f306b20e5406e869d03e50d669b882f302a6037209cd14b00021ca4004806925a600b479d8029043e04e4180871d04fa09dc47a937125660e6403b8053207d04e60008729001201a4969802d1e7600a487e813911ea4acc03d93cf222e094c86f829f80aa01da09cc001001243f4173914b0e5201a496986ef005a3cec0148229067a0a7c86f8253222e1e841a39151203204e445993b50f5e1b7c369835927f2451209cc253222e0024000806926e20dcc1738729094a17040168f3b116a036494e903f03b6014c0b88138853f452c0168f3b00522654149829f0dde08a4000800901861e5c7698ed700aa4f1c1c0c71500aa4a6c9ac832d087e0b7448588c2867f1c5437787cf0e6d0c2e02080ba8443115c34f887c84231054196843f04fe0fd449283bd0711083e34b887c841b01a496d420b804e4d3492089b882d7163c9aa4009841600240168f3b1fba01442d1912f005601dc45680db02d6437c10690c904ce097c8a5899f21f908360168f3b0b4644bc01580091fba014403b88af234e082c110820f03424514963939d08fa11fc8428193207e07740b183b723be03c40b590df1da63b5c6358229082a08348a5826d21fa0a3c9a28381070624bc48a8350841b22c447582d70c060284106420f841600240168f3b1fba01442d1912f005601dc45680db115e469c110816b21be3b4c76b820f25be43f4108914b0dda11fc2c1830b023a097c864884b05ae454404d936e8617082c004802d1e763f7402885a3225e00ac03b88af23be088419e835f273d08460b590df005a3cec7ee80510012168c897802b00ee22b406d820f25be43f4136820a841f082c004802d1e763f7402885a3225e00ac03b88af23be469c110816b21be1b0c38a847d229613d413390c918d60a3413690fd275a3e4402092bb003602ea105c009005a3cec7ee80510b4644bc0158077115a036c45791df02d6437c000820b041e0dcc9ac823b0d861c5416382cd1189083e107845f04220cfc0fa833f0442039434e806d02b90846110845f222e058c0ca9085228a24b4004802d1e763f7402885a3225e00ac03b88b111d622bc8d392c722a24e7423f822101ca0e7c90d830b0c060f04108492d844200240168f3b1fba01442d1912f005601dc4578195228a4e740b1820b222e22b406d91df02d6437c000823b268a217416388c5a1fa452c3ed92f688bf445c004802d1e763f7402885a3225e00ac03b88ad118e036c0b590df207e0dec92693270e1e452c462911702d6437c81f837b005a3cec0b8820f1fba42140f78be8841f445c0168f3b02d6437c22f908503061144107903f06f62bb2107c45f005a3cec88b90850306114419f8aed03b6088407280091fba01442d1912f005601dc45888eb00da05742ee91450d5a0f04107445fa22e00240168f3b1fba01442d1912f005601dc45688c701b605ac86f845f207e0dec92693270e1e452c462d08502c607740d68139099e170424e445f82c6445c004802d1e763f7402885a3225e00ac03b88b111d622bc8d3822101ca06548429145258e45449ce921b073e1ab4185845f042116c636f881e861708840df93b70241082e88b8009005a3cec7ee80510b4644bc01580771162))) (q (ReplayFast.packedGroup 6 0x37342808e9aa8bb0ff420482c1037606f44f08020a8b706ec0de8dd30042085c72d829707fa102416089e0a8b31284a2bc4c7098a09daa2ac21900414e569ca8994a8a70a646e05451837a06ec8f48dcb004600f40238d971b7612cc39b89a92566513c0be824d1b91513e0de81b9027203546dc544d8256079a910c67d085a4882a25c0a10391512612083d904f51db63b687790dc9511e2a48661014207244d39436a88b1c1438185b4a8871d3c32d54418436086417a543f8cca4212a1ed19700825072a1dc20704122b8a0a8c14d02a20082a1cc5790c2e16daa15c365285550de33093baa86b1ddc3b586e4a867203440986e482a7113c34e815303e550c636d86d1103d050e227814303dd50be29d9427914a25e20a2c69d028a07caa07c619284d314658581fb164901f63ea807c9113503c4448c50a6af174c32d4ba18aee17d42ca488991122c9c5d0935717155076342941ca85310441819428a85b1a142198870a78b1a149e2542b8e1608daa0fc685283d09161ec824504e50bf634d887c85f30bf420082f8a42b043490a542984fe0a8a5d0c88917422e2aa0cc57712654dc63d494249aff19e435e4ba1964e22246bf8ba1253f19e49734e7780421b842794ba1964e2e743498545284619e4a0c81b516d20f1c34b93710aca2e6c35d84ed0c3a2e842308887174e10cc94f88730fc639daa13c10d0b6d4a7e219919703aa21cc04d8b9f0eaa4a7aa12c45510fd508e33c9170a83f042ca0e541991122c9ca0f9418a84319dc973541f8cee35fca0e81a1228950762199154a83710cc8cb851d08dd5066963940f91122e2a6bfcb0d03f22e2a444c8891afe503aa0bc805100e35e2a0ac44b2805504e4908914a82320241a8540f87c211b41938ba4a437112c2324d7f91122c9c6bf921aa81b1d54a02521ba436502e21283e12801463e223918ea81315445ce4d7f911235fc8acc4270cee21c48a29159280f109c3f45405884e21ca9a2c679084a45542258697268a11a2a01c42107ba11a297bc62325ed50062258468a7f71a6c90551c188363b4c40488dd13a24f32517c87110e6285e38185b18b621e3a444ca2f11122c9c9fd8a1703fe4702482c27f1209470621281b7174619e447591550082112c34b92e70d7621f4901865b0b3e174c63dc0e9186f1fec2c04a17942e223c61b428f851e0d3a63cc39900d64702517cb2718f24fec50b81f7145e262c63d53ff884211a250bca171316220c61d53fb964e4fec59393ff174a19e4212920d26861f7497353ff974607fc57853fda7e60b7263ccc7917be07ec61b4c7983ee07fc63c53fb95e207dc58653f7913e248c1c353f391ce24324e7d3cd139e072a9f8c5650cea4b9a4e5c67313954fbe193846ca7bb0c6c23553d3888e0c7c235464386a2245448e892f1276190c2ca53cf84fe0c1415153cd8ebe19b443353c5886621ca9dec43303a94eee2768506a76f15dc2f985c8a76b1c0c03e53b3848e49f29d8c829105e1dec3b786e491132224593539f864211b29cec32526854e3633b84310d2e1144439887d10fe1dcc95d512f886244ba9c2c22d06cd4dfe3928742a6fb229429f53798ca214b29b9c705092926164128984a6e322445d2536f915225c29abc20117454d562768502a68b068435d533b88821a44098882503da0e24993c92511c54c3630e86bea5ef1a5c57a488991122e2c0fc8201161a2e8c217867911222e9489692c7910e2e9a95dc72702454abe34b86b8a4f31a5435d51458d2e1aea6c0c8dd12e1308e34980c703d9222661184231112360433b887310e21fa43bf914522b31874906844b0d2e21f439391dc9b03108c9a191591aff220c5d34c7b910631ea444d21b089649ac211846b064a22246bf88831b0122268ac8889174d49ae2258423234211aa90dcba303f62c328d0d1970d0a0ad44395163845a0da279dc423062e3cea8acc3251749451633b88730f1245128a8c6950c3a1aea8a5c4ed0a7d244e36a8912a28b15b435f513b9006201469a4c2398462bc2897c677225b1dfc4394c2383fa2e2c1908163184607f49a18b8aa22f472c29f4ca7888a11aa628cb2703fa2bc2611c423085e3144611820303f22fb2611cc2303ee329a87ec69922d1437e396849ca19321cc3aa8506a10b03dc0e3503f8db21d0a80cc44b0d2e21f42ec872726753f7608a91549f2325ac2c84f3b888e11aa76bc67926710d0e0968388854b0d0c15249cb8d2a272a769c4150cce02845f4c0fd03952bd633986ba9397185435d49a792b223624c1c72d267d24b6279865a92271b7c3c548f7888a0f3c8ac48eb8cf24682461c67903ad1fa622283d708d11b1e37c93ac8c3f064493c445f95ea2ba40638ae485a31bf437f912c82730144039413582fa4eac016c8ef00f500260208121036e073c32d400180020024016820c811701948b1402d811613140164127903e20641989356805b00b489740dfa4864eb2016c02d1e7600ac04584a7024e000438f800900d2133c26587e9094a451489d88af115a17048d391df01b6231c9639151026a43241339117279e037c81f81391f2213f49d9847b2032160c023836501ca20748cb81208273022c12890df042e00b479d802b024e0024021808f004203940a6901901ba028c16386c30479037e0458267222e094486f8217005a) (q (ReplayFast.packedGroup 6 0x2c0c1018dbe81e7514c6358dc0813b031452f83fd08120b04079809d0046196432687290942129c26084c90a5e333c8cc829d113237b2667c0511caa3a8c66782cd2536492c9654ccf80a23a8c7328e9f0dd2037c729824d10ba3a2204ec0f3053a297c01183fd08120b0432c864d0a5a333c27f945f1d66012c3e2800504261c7447688f111ea2444959830f058e51646f88051013a04e2667c6590c9a14b414e83fd08120b045a040f3818a297c66791d70cb2193429686f3275a23d495988f1117a23b4109829d00460ff420482c119d2129c66a8073013b008c0db8b411606278c27f945f013a012444b80f31c1d33560038051014e13fc66a4ce98de64eb447a92b311e222f414e80df2596001c05384ff28be37c4262820c99b3200c6744cd5841a37c245cc71f1171333e062871f053a297c01183fd08120b0432c81bb0c9a195c0de90c5199e47a402387010466099c2978cd519b21404a2f8e891cca382c3ec817d00aa01cc45680db06fa3ab43fa881f0e8613842db4cd987fa19344398cd899cf06dc62c864d0cae03f407b8ce517fe18942db4cd9836e3164666864d0cae33a466c80fd01ee33945ff85b70c4622146734cd9999a100c2038e0910360ef43fa83ad19b1335632686590a5e0ff40db865710ea16f466a8ccd18b233a4672880901fa386266ac50128be3a247558e0b0fb20d2c669875919a9333e14e802307fa1024160864d1c9a015466788751cbe518c38f80710cb21934a3487d928d64a54297546b99d24a544028803009a333408b8ce4a8d31964326852d10ca33a2667c29d0dfa518c667871f0fb24a543a18e53094e1bc4a33c47d28cb490403b54638e3e140427f8e5311720012a30c58f19c943160628251218a4aae0de81b905e60372862d0c5018a0a7452f80231bc6333c04687d9255622bc45d80a70a02394c26b938ea557008ca308138a18b094412d8e509cab14048624ccf87fa102416086590c9a14b400284ff168126ce0e08e40921f163c1a68cce913314045a040c58812100c062919905f51c5e1cc92a68a2306ec0dc816302fa059c7288e1d0732055a062ca5f07fa1024160851128a603143da89b31132368438b890f1c991c5e28889b311321c5c6d083fd08120b0452f80c50f6a514c39891c31caa096c72892ab11622444189845b1c594aae011946300ee01ec02981892555518ea2980230cb219342539461027201cc6f180531c3a4f948c6814b0a5a001427f8bfea8c306240b892ab9cae45dc70e4e5580463684398827d1cb20e6470e80531caa01dc03984b302ce394c0248e029cab1c4437487b511624acc48889a9198e1cdc6f18a5b894e0dc24cece5500ed226638b83fd08120b0452f8511018a514c3da822711e226c44888cc7133a06f40dc92ab28a6297c02481bd037203741fe8409058206dc6ed8b030382377a38bc9b307fa10241608a5f0a220314a29864d0ca6196432b9153004637046cb86f318d623b406d87171b861fc602a82e88e2f1d143da8dc10de6008c63588f113621d948ef89a511ea4acc47688c70426004c1fe840728c23744392825b2386372452d8dcb28be11c438b88990fe21b9437e873d1bae0da41a48cd28e2f1c5c6ec85af27ca373c6dc81890271296e6e48dc10426004c1fe840700921bfc6dd83670dca0d1c3f88a5b11321c5c4148dd8a8c31c4439b84a7096612ec6e58dcf00924d748c68ff31b7636f42e0837328a3014c0b3932093670ff420482c114be144406294531366370437987b5004631ac478891128b2331c6dc49b38c9a196452f803f0a5e0ff420482c10a2203143da9453037a06e44d9822711e226c4488899d198e4aae0698dec998f0b4c18749b3807e06f40dc8e530a02331c16980d31bc50316a298e5d0de63754011822711e223d445e92b31292031401f80491b66385c32c86530c9a195c0de81b9136604e406e91e2936705dc72240c59baa008c32c81b70c9a06e42978ea90a02331c62c8c8d08fa12040628db30076020c70b80f917fd031632c86530c9a195c25684b3014e3adc76480c527ca478a288ca5f07fa10241608659037606dc32681bd23d2011c29785111d52375470b8501053a31640e08e448a23193432c81bd037647a42978a5f07fa102416087b5008e00f40de81bb23d2008c1199451053a26cc6d48e0b0a223994487c2cf0e320154187890f047914460de81bb23d209341288e891d4605f4388946125561442a30c403080e129c25c84bb1d363a7c7f9918d0e6242942ed83ae93670a740db85010de226746638c59199a26cc167894908fa120407e8e051b3609442598e12a8a31ed43a28047007a06f40dd91e90046372c6cb8dbb0de251846e182511ba21c44a285461837a06e4167871900aa08f447d88fd1202469c4db92b3074a1e7c6e780dd1b7204e429b81671b9a42cc6de5453a8c2514c6e95461852e0a7472d545ba8b60b4c1668e6ea8b71964329864d0cae379416791e2a8b306f40dc80dc94bf0ff420482c10cb206ec32681bd28b63a046e2946114be14bc01082190dba516252fce4f054206ec0de8a5f09fe140473d8e790042086436b849309b2135c13b5461837606f4a30545d9cca0b346f6545ba8b606ec0de945d05320a746e09461842e008252fc1bb037a297c010545fa8be13fc27d8dcaa8bf) (ReplayFast.packedGroup 6 0x1da63cc7df0e85297e37d87430ca6100c3e9887e8b6306ec0de930089b71b643c940f381e639e401180070df610241fe84db1cfa16c43e9874914be369401e803b0576393c703878f0df2162c27a84811296228413893ab1ce9297e2d880070df61d243e984db01e6475c0388e7d1cf2371473d923318f2297a2d8c4db1cfa03cc73c8dc519c2369425885b11cf613f463c8e0702fe33348484c798962008c0dc80471c9e4f8c4a588b700f601dc0b1818902e6015473a89c19c4231e473145b181e639e426d8e7d19c236942588023000e1bec20483fd0fbe270402382bb1c9e1be467488af234e477c97a847d08fe08a474284f50b060cf42d84ce99cfa01ec0c28e309383001c3ef80f31cf2136c73e8ce11b4a12c474180230df6381c026817f00f622bc8d383a521221b0c27a8251045e398c3c789c10db20b649dc8de699c3136c73e80f31cf2193432b803b1c0e16dc2c5825d1d0610242018e6305ee51646f382d916b5136e39180f31cf2008c0038dc509b600ec0238da51c9e3384672c4e71cf5338625693e3129645dc45b8e2100a601da52fc04d0ec308bc3c744db9c0e008c26d803d1b4a133c3b082511cc5139e37d87df09c21d0a26dc0f3000e1bec02684e70e8603cc0268e79000e37143ef8e7b246613f47278e0707fa101c1388e7506ce0d1c5b540f38046001c37d83fd080e012c01f80491b4a381c07984db0e461d84731874304b639d41b38a5f0b5220743be91fc94bf213c742476180aa45dc8c285af1c421704743816701c222641c28761026d03ce2628723007e369407987df252903ce73e8e7b096e02760dc802d911238c2003ca5f013a3a046e280f31cf200b40258e4f05420124703803f1b4a008c11388f111ea22f49598ce11cfe339473d84ff0972029c003807699cb393c11388f52566369467280ffa14a03fa672c73104ed33860258dc5009200fc6d280231c9e3a0411388f52566381c8bb80ff91323882016c03f1b4a39f401684a7097603fa08bc8ef00e500b601f8da50092381c73e817f0096393c016822681e702746e28e8114be1bc428080f30542393c01e80471b4a381c08b8e7d096233660bf83a5199b252c5ffc8b700f5045e01e8da50046045c23e894b116e011c703803d1b4a06ec0dc807b02c6059c4dc8e20822f129c25980ffa3aa39fa079c64d0cb211dc297809d1b8a3a042808a5f07fa102416080f3007a011c6d28e0701fe39d40be8bff022e31661198ccc822f381c0db8c5908ee193432b8ce701fa337c67284b30b6e18648c28e7e81ff03fc703847706c233341338ce71cfe12cc66f40ff9c0e11dc32686571d0a16f4a3040f38c9a196423b852f013a3714740850114be008c1fe84090582393c0798da5009a338407f811706c6339443a8cd91d09338672785010de2089c47a827d12924b8c23e40ff8a021bc407f81630342064c73e8e210962014c989847c81ff140437881b7023a160c240894b1142089a079c1b718b200ec70381c11c61027652f83fd08120b0404e8dd301e636c401e945301fd335627e8b4081ff00ec70a81b701fe390a646c1b90f91243e8cc8df68f93222472140f3a33202741fe84090582297c0798ea70046374c6468e5b008e1f2476384b30dda38546fb80512596082c45788ad25663afc8d380db1352493c9518eb51cda243c85d4ccf89924b6a487c7131daa176c264918c8f934b8c7538c8d1cb638543e488af115a469c06d890f199e16bc000825104ce39b41be8e94999f385475381b70c9a195c75f85b72122162c27e8eb5099633840508c76921f01541288e6c8f931f2444c890f1d7d32366678c8d1d8d333e36388f5256612cc965807725b237dc02a8ecf28b20bcc7364c8d8d8e23d44a492b325c64b2c9f18df727ca3ad2079c023009600fc02494531cb636c470a80f30f923afc44c8e29191a01cc02a935d1cd932360dd81b902c626e62ee8158921f45dc714489980a6059c03947c982fe01ec09c84b7097637dc75a93e51d8d03ce6e988af115a22c48ef80db122231ac38e938b0d863b1c74a92f104b61ec4736830f00aa4b7c16394591bed031604680a6813b02741fe84090582297c06287c901e60a7432c864d113211dc280852f037232340db8c5907fa100c6cf81f908d6336a44cc3fd08120b0452f80c5013a1f24079829d036e36a40248d9b01fe367a3e4c0f3053a06dc01f803b0f92382c07f8e368f93193432c803f0a5e0a7444c40f3804619641fe864d080e365c01f803d007614bc6e594531b8236ec0798dd10f92243ca2f808304e22ffc6e4836707923332487c71f09ca1f648b347c99b7637046e583fd0c9a101c32b8dd706de16f448740f3932a23d44a490a7137237346e784e325b502760628a5f0046027439487c91ba21ba466a94531b82333c07988f509424acc25384c10992513c6e58dcf0c1605d266ac7c50e52008c0dd81bd23d2011c6e58dbb19aa1ca425084c91b9e26e40bf894b116e513a66acdcb09661ba46e690a71296469c45b89a500f61cdc0bf8713094a373c2ed8dd88f93031404e872914be008c0dd81bd23ae37343e48ccf23d2372ca2f86f1095a11f44a389650abe128426786a91b9d333e04e8dcd0f92297c01183fd08120b040db94531b821bcc07988f111ea24449598313061e0b1ca2c8db90272))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7a4dcc70513711376119802d1382215c39984dd1bb24e6c72b4dd98992375e8e2827697ff135428b87618b52123a26ecdcf199e338a119c02d1382215c00382331b9e37343e78dd91b821bbc0148fb3256626a439b870f0e2642d426e42338cb219340de81bb1bae47a429480070e0e085c5ff802104661d243b04d73858e5162119c6590c9a06f40dd8dd723d214a401689c117fe215c3998e550f9e08cc74f84e909fa35ca119c02d10ae27046eb8e550f9e06f40dd82170042011c32c864d23d214a410f8bff000e06dc75d8e0b1d524c0438887370dd63aac93d88af234e38749428707046608bc3c786df0db2207c312861909454a1661f8be3045e02846014e1d82c6059c70e527b804a01ec44c81631d7301347114e55837a06ec8f48eb11d6e3a6c3dd8eba9baf00b44e088571bae1c7496c939b11ea49ec95987cf250a3ada6ebc02d10ae395c00287cf1bae397438892d11ca6130c9894dd7805a00143e788571cae27045ff9285115e469c9278e5309862e926b8c39904f931d68cc8dec97ff2704003802d10ae39546eb87330cb206ec0db864d0cae06f475c8eb12736395c10b91e900423a7c29484e9008e493c27e85b71c22252c63a8d7101f22ffa9cdc38325b201540288ec11cd24aac6f95313837222247164eb98e663954003802d1382215c6eb8eb90fd94c2e36f8792a60300944d289a9234e4acc03d889902c638760268e1c9d77009475d89a51352469c9599301249e01ec44c8163009a389275dd2d525161c3c38990b51db53ae63d8927b004a06ec0de87490e524a1445792b3234e26a498582170e0e47a498086e52626493c945816b0e263ae43fa8ebaa62720fc4258ead0fea3aaa985c005107e493c26e8e530bb6130c2515301837606f410b91e90042011c707924f1c1538760dd81bd1c3a38948f4924f1c454a16012807b259601dc0b1805500a6013470f92ab1bb949ee14b871d070623c447a805100a62444959830f00f60b1c0b1804d28b237726ebc7b11b9e37346ec8dc10dde00a47d988af2566469c8ef89a904520cfc6e182191bae1cdc6e587110e26130c6ea84dd0bb64a126ebc7b1067a370401486ef07fa193423f92d52516160c4038dd50e1e1c4c6eb874909ba048c40e4fb3a89e01dc0b180531f6537660dd81bd042e1c1c8f480211b96008c0238dbb1bb2513c44c81631f6701346de4dd9915e4acc8d389a902d64b549458dd71baa1c4c38a87491bb2370c3fa92509cab001c3ea87b1005a270442b81bb037a39546e78ec10e224b6472b821723d2008474f8047251638447b1c9a9256601ec0bb8e3e9cab001c3ea8ce3a3321324016840907fa100c20382fb16aa516c39891c3231a42942ed83af049a0f5415d8b8b06062cfa4e0c6530806270443f4c339112367a4e0cd97138236a442b8dad005a30cc6678daa98671f3492791a7134a4a2c3878713216a36da4e0c8571b5a365c0168007081206ec1fe81bd23d20aec6d082970dde1c7496c91df1b6626943a489c10f621cdc3898715109621646db8da31b6a369c532c5db1f65270638281bb037a1e3c28b8dab0f9e338c5328487004126e628b807c89bb3764730838325b201540288edb1ce64aac6fe416586ca0482082c74924a103fe0dd81b70c9a195c08d8f63023103ce3828a5e805b00b407988571cfd00b60798e7f09ba431408280231cfa3714003840907fa193401684a702ca369425984b91cf239ec02580490a2e0aec7278e07091e16a472a822911ea4acc07f86d910e21e4a0b2c03b1c0e38c40e091991bce020c0db81b9009a38840b281dd17a501360dd81b9137100b60798e7f09ba43140118e7d1b8a19640db864d009a00fc01e803b005a39e47278e071cf614a492784fd1296228411492231cea068c4e080f7010a31d24e0c085186501360798e7f09ba431408280231cfa36944e0807710b2013473a50c58dda1bbc73c804b1c9d013645791df234e008c41f8e872176431473c804d008e381c0b58e850fea0d8440f404d804606dc727804d273608a2862c023009601247278e0704520cf41a692691d0942ee8ef91a70046160c23f8e790096393c72a8228938306ec0dc805500a6398c71085dd02c20ea41cc8e87108e39d2082c4dd0046004c73e80f31cfe371400381bd03721b9c36887050e0e1c0c73c8e4f1d0a42ec6d2804d096643142c1810508fe252c45b88a10f4239d403b805500a62702862ce7f1b4a12cc72781b7218a23d411487a1067a4c2c73a50c5a56625249f18e7b00ee014c8528e20a1773a147278e7907fa193420386570076381c2de836f0b1e0d345b744dd837a06ec73e802109ba16c407992d3042e086413b802d8372138c0164e19837606f493d4a5f8a2e124a26ec0f31cfe3714003840903760ff40de8e7b0042085c10c86d70dc20aec7278e63005e1bbc38a8a5f09ba386439b89a523be08a472a84c326e539562d585a91c0e0d347424e198dae129c25c84951b4a16a41d98e8510723a1a26ec00701e639fc0de81bb00421b5c37083fd0812085c15d82191cc61c5452f8735042e086413b81b909ba00b252fce7b1b8a19643268e790a5212ac96887b10f1d03ce0de81bb01e6297c0104ce9831201e252fc21707fa102415d86e1043203cc2d880070df6297c3a0878f0996515c9194ce1915a) (q (ReplayFast.packedGroup 6 0x2594126847b0ab63a4c2c685870a6a14cc1bc8377126d12360de81bb043200840118dd11d6603d472c80471c2613f42568731049a3a4c0be807b115e469c84893771d790bbe02980e102ce01d445688c705dd121e0168233198a060c6e88daf0dea3acc75184ad09fa06f40dd82190042008c07a8e59090e011c70986590c9a14a466f8ce718b1121e0de81bb0432237a005c02d0dea08cc0c18daf1d6637440de81bb198a086401080230cb206dc326800b0a523a8c27e80f51cb2011c70989b3161d03d625692d28017001c3a48233030637440de81bb198a08640108731005a10241fe864d0e0a47a492882bb1cb2084c14b800b0f26048c20386571d9a1ffc909848f0986210475e400b8092384c6d78dd1004606dc27a8487091a08346fa8b451606278c028808d018a03d40054183998a1bd4003840907fa1bec0c187490fa6094415d878f25e248ca0c1ccc504b64b8c0c1431386263a7c2568eb0862712c425b8e9a830747543a0802d0dea35cc8ea84cf0cb219348f2852907fa194c20184670d6e365c0c18e8d1d2e3a2474884fd0f7e1aa46c24183862601ec0c481831c7d0c4e0db88b1122236ec75b87bd062536ee3e888b1122206dc189c45d18e6355c05083129b2f193432986b71b9a37546e48dcf0f7e11743548d6a9ae7475426791d11b59344e4448dbe999338440c48e08998b332497186f5199219640dd864d037a331468991e90a524ba2689c007199233143e987490dea1bec32c840907fa193415d8cf90a521e3a662cd731b461bd46d58d97199200b420481bb07fa100c0de82f71b660b3c3df8d1323d2131415d8da1052e3312689cdab1b2e196432685291b5213f468987411a3535ce01686f51992001c37d8659081206ec1fe864d037a35cc6e180551b76518c294903f00ee22b406d82e9289e3752a31cdbb1ae6370c02a802d037606f48f494631b82375403b924b05d136ee6b98dc30dea37340168cc9037606f425684b71b96373c8f4946325c245dc6e08dd51b7636f40b3945e9ae733249718d72a8c7332467c8006a8c3399c2568e64a8bf015497782e8a8af3adc2568ea8a5d3001c37d840903760ff40de944e9ae700b437a8cc9000e1bec32c840903760ff432681bd1ae614a4974944f8e921f4c3c782bb042e237a974c025037606f485982170042011c974805500ee22bc45691a701b60ba475b8ea91c2e13f484892eb1d814ba685981bd0376085c0108047004a1c8c7338e651c0a13f49bf88af234e42449748e68a6ff01ec44c817f1c3e45dc73450b3804a42cc7338e651c9a4b4e363919f27c542ce012805500ee22bc45691df01b60ba472e86c71d5135ce8f28cc899f31f4c9784cc98dea08cc01681bb037a37446d78eb31cd64dfc02a802509fa12b403b88af115a469c06d847d0d86265c11e8d731be91bd6119802d0dea33e46e88ec91b5e009466492d31cd6015417488fb1202477c9598077094e27046fa90b30b6201240238ea30d8e3962969c1bb037a086439880210092011c7518e590d8e23d495990b31bea270425384c900f63af40c28e40a1674b4c9654cc9846633e46d7802d1ba21bd4764840903760ff420181bd1992270417d8df505a642cc8f482bb1cb2430e14b8b36a16700b41198cf91b5e1bd466489c11ba237d47648e131d4642cc8e28e6aa16711c40468051004a08549e082e9096223ec75e889b216603847134cc99c26193432b84c9098216dc0168dd1094e130475184c91d7a162c8618e5902fe06dc03d88af1162469c4889091199202845894cc9837a06ec10b80211d9200b4a2794591bea0b4c1178cc8a89f3b2401682c7289d430e01290c2a89f1ef418753b9837606dc023835f034204623b0c4d50ec14dfe75191e904ed33e61fe840919f20aec10b81bb037a237a8d8c2f728b140fe012802b1b9533e637a8007207e33e43ef86fb0812100c8d8937f05ed46c68d883fd080611aa8d8c0070fbe489c0164cf9800e33e43ef802d0cb2102420191b123320bec9dc9227a44e50ac59e8305172d50ae18183071695489e59b922716c14ee6016840908060bec00387df07fa4ee4a2d825b08c94ee65af927b911e2d82913c30916a540fe81f84e10ca6001c3ef864d0d7615ba81fc0070fbe1bec81f878e99f31f7c37d85170f1e1b6494a40a7a44e029a1a5c34b19f138764cc823c8deb475c37a4dc1805200946e046f5800e38744dc8233005a37446d78ea3004a1bd472c86c70df223d49598f6301be4b2c02a8df5255639aa37acdaf1ec61ca43a487d524f61bd402892ab1be91bd6383807d09ea26e47518077115e469c23e86f51d964ee47099091199e3af29dcc04728553876003840907fa387415d539b904e1b92989c653080621f2980c7d526114a168cc82f4a4f7102420181bd03721ebc06a82f4a3a3216c6d34c33837230ca119c23319c63d8e25392da9d773aec25984b91d353aee6d584ab1b5138ae0508b3699c7194c201887e9383102420181bd037203748e8837089bb22bc03942339d7627040168857046613740de81bb23d2085c010804719c638447b190b4826f37e470b8e2b133e03840b38e6f026e0dcc8e150b59d824b5474f4fb380a2014c6f990a51bb93aee26e8e1d000d395606d899e9c3b1d2438382170ca6100c39486e5094a209c43e4dd9999e) (ReplayFast.packedGroup 6 0x36c403181571b62151432c864d013614b40dd81b7037a1b3475384fd1566092a366c09b081206ec1fe81b7037a14d48f48a3515660b0c0508a60849731f40108e430076070470a41578136055c125806f0015092e0ab80510d9a3b3c12582571cb61dd476346cd8d9a3a540ab8025013606ec0db837d0496095c9658e5b1d8e22bc37791a723be08a49f187a124460cf47538ed11c2a01242d981208d9b094c0abce6d00a2023404d812f1d9e0df4965924b02ad0df62a286590c9a14b425c84ad1d8e3a9c37f9387001a001c10ac7db25e1055e04680511cda055c7148215004a4b2c45788ad234e477c06482cd1d020df49ac92a10d9a3b1c44d80e104da385474a88bf04c6396a45fc5450cb2193404d852d27c61e8475382d100924e1a1bec02506f63a541368ec704be396c3e58cd082af39b4012805102c24b2c45788ad234e0df406d935906e6055a1bec6c30e2a1c6c7638ed5211a13149728ea682c312e425b8ec722ee3afa0abc0510a8a06ec329864d037201b40b081570bba17a4000837d1d2a390c44bc6b907c21362097c2d90e3214dc8e340c9842a22fc06d823d04760324366812f112d3356313861d0939334625c8715229d33161668b56917706f40dc806701b913660db81b909b206dc0dc88ba98b32cc40fb8b1697fb01748cc4a6d9cf63adc1748e6694bf12cc25d8e9e94b3031c588477589721bbc7b045298a6e375226cc4d91602080458b44d9840e07e45984465837606dc96b43798f6a0a46167932d05d100b6005802d05210bbe0dc80d8852301a46cc402d801601b46ce8da500de368c16684030186102417a802c8467096c6d3422f89f224ca016c1b91b3e077458f400b801608bc0438085005a10240dd83fd036e06f40dc8021042e27744ec89d5057607dc1bc89e0845f001c20483fd09b208cc15d8231045e1dd410b85b11c321b92119c00b037606f4148800b005a0ff40db8403037211941198529052e289c01d80831c0607045808ae303fa0bba513c5b1094126ce37d8c788a5306ec0db81bd0372278458e8b03004207dc0418ae68467001c005823308f638dc01684d908ca13d40188e2d052e1b1c47888bd018a14a246fc0370df2237c3634529a332377a232cdbf08ca102420192db14b11196003800b046600b41fe840328b236e429482d3059a37546e187d504b211949134529837606dc0de81b9160a2c7c4f281f70042020c57444d9800e002c119802d08120ff40db81b909b200f401d8083057626cc03e8a2714be51642948dd51b720b4c5748b0503ee2c7a294c1b7037229b414b8b1d0a522b9a536c1b71cba378c70182d303822c1252fc233000e0ff4204800b09b200f415d89b300fa100c52c4a278466001c1fe84090016136401e82bb136601f401684031b7e39145138a5993820bea513c03d1c5a0a5ca2c8ddf05a62cda4d9c6d1094122ee6288b948a5307dc58144d9837606f426c86d7004113660dd81bd0042001c119840907fa194c2018217057601f443f447b8e0a00fc26c8a5e85df11ac5854233801608cc10c82ef005a10240dd83fd037a096412782bb090e00840028e8d07fa101c01d8e0f06ce0d1c59c42ef8cb219340058233043214d4294802d081206ec1fe81b7080e06f445d825d04b2093c15d8021007602140418367074e11ec25582ef1c162c0c57380f7167111ee751847b1cb1237e8cf847c9177002c11982190a6a372c0dc825d1ba212ac45d80851a2522ee0dd81bd00411bd638e8533a68e23c2243cdcd052e0012177c2ef1b950de61bc8dbe84674664119429b898e0832119c3fd08120a6c15d8233001600b4003840305ea14cc243945b0b0e163414b85c30e3a23d44a486f5249e517237ac9e10a69170e6fa82cd1cd5163672682cd1bc5161e3a49306890f14cc201840905ea0ff414d82bb001606dc24386dd14b2289c0508a6d131248ca243c2330806102417a800b037606f424380208a6b06ec0de803f004114ce201840905ea08cc005802d1b8636e416681bb037a121c246c9e50041121e32c864d007e14a45ab8b590a8e02145aa447b852e33521d3cb9b161a028459f4379852e38b21bbc409080646c2177c2971ca50a6e00581bb037a0a4610b803d004108ce8cc8e671b9a002c016840903760ff420181bd05ea37c416689e5004200f415d90c30009060e37d87d3245502a68cc91e280171bd4119802d000e10240dd83fd037a331410c80210046060c6e88daf1d66002c76487bf05221c148f48049057639647098297015213d414d82ef1d7a05fc03d88af1162477c488938b061e3a4c1638ff306e60e641cd8e271d9a170c1d342ef837a06ec10c80210092384c9ae84c31c4e463424781670c322ff214dc4f5037a06ec10c80210092384c8f48e5907fa101c25384b70aa646342478ebd0b521854765836f069a3342054cdd1037a06ec8f48e59052e086401080491c263acc011829b096e3af49ae8e270152226214dcdd1037a06ec8f48e59052e086401080491c26008c14d8e2726ba3af40bf807b015322bc45d89b301510a6e39882ef11320dcc45891c312224c5a148c02d04661bd40c18eb300163b243df8daf1b2637440de81bb198a086401080230e6206c475184ad09fa03d472c80471c26121c14d8291091a389c029816705de01d445788b1234e))) (q (ReplayFast.packedGroup 6 0x7868e28da283bf381c2c58e7882df147492f4165a666324a071d22f15c502961fe864d0f221e3c3818870813f06ec0de86e10041021639387ae800f001c0428eb5013e13346d8409f814a3a9c0b28e5b006e001c25380851d6a132475f816f013e01e40c28e42813f05bc1058e1502ca396c0428eb5000e132c76384c91d7e029475386f9006e084c23884a71b2a19640dd81b1036e194c32b81b9115e469c8ef847f08fa08a44ca85830cce161419e8415024200240068dd3052613e4050809f11360cbc8cc8df716020784071864503be390a0f0c1e103c624da105c0851d6a001c2658ec709923afc0528ea7094e082c0b7c04f00a2243a0b2c0a51d4e001c25380851d6a059401e80471b62385426484cb1d7e3b1c0bf8ccd1281059600380851d6a05942658ec682cb001c0428eb502ca36c42718ebf04ca05ba0b2c0a51d4e1bb410b8007094e021475a81bb036e06f401584c900423afc027806d041638a470a817300f222bc8d3847f25ea160c0b28ed082df217474a40a5810a3ad42608007800e02940348df682031bdc1a68100814b001c052806d1c5102961718ea7000e00340428eb502de02946d88029004a396c6e9870d119105be29a8e6d05c63a9c003804f010a3ad4329864d042a374c0468e4303ba05bc03f8db1073e16a445680c905b23b3c39487dd0ae2335435d416f810a3ad41718ea7042a374c0db81b91602070470a8007001a1194572816f1d7d16a61718ea7000e013c00685a8873f021475a82e31d4e08546e9808d018614d47368007009e003420483fd08063a0417a82c1059a03d459b80c91d2a514c45691b511320e7a2d4c0731132058c0b98e1508ca3afa29ac06f000d149e01292cb011a0c5606488ac85c706e43e480a51b6200ac2588ebf000e01b4714800d0a5a39b494b8e4300020ac638d89c481eb0b340b8837b0272492c11d40a580c6001e1fe81b7080e03d476382b11ba6001c0528ea705c632342598db1007600f41358e151cb6390c74a836703820d1c58342e3a33206ec0de92db004237dc10c8e6d0812100c17140a5921e06f40dd80a50042086473684090806030c96d82e39d9e0bfc16c89e4814b0ac46e981bd037647a472d802f007e01246d88e1505c613d48cc8df7011a01447218177038201cc05288bd11610b8e0248e15007e36c420482b107fa06f40dd91e90586396c6e980f51d8e06dc20383a709763afc17187091da20dbc1a68b07167202845b542e3837a06ec8f48e5b009238541588dd3010a3ad41fe81b7080e1d84768836f069a390c0e08b06856303d476380851d6a06e410a8ea7056200e46d884b30f910ac607a8ec7010a3ad496d8ecf0e22085475386ed037606dc0de85b1016e14b40108371051a39b410b8df71cb6016416c80370629092e4cc8c6a842b011428c925e82c310241fe81b7037a02e405e8043057903d604291d71d69021612580851ba6011407a84c700c6289a07ac0851ba6092c02282e31bee03d472d8d95036236c40148051056214b4736816100ee4f0c16b8ecf042a3b1a0b0c5271d2a092c0428dd3008a14b47368db105c637dc02880f51cb600a425c84b702c23b1c75f8e290dfe1d1c0b88e15026601ca293c2b11b6214d425c85268a6b092c0428dd3008a14b47368db105620b8c6fb805101ea396c0148d95036201dc16b8526856303d40428dd30a8a10241fe82b08a5b06ec0de821900de0082293c26d1d8d092e2a2864d0cb2149c75382e31bee03d472d80851ba6092c92f828d007236c4256805106fb1be401b924318d50c5670e8c6a85c702146e9854505c63a0412581bd037201a418a80d285c703d40428dd30a8a10241fe830105630af4125c659036e19340de80bd016e011429340f5810a374c2a28659037619340de804301ea013c12582e31cda02146e980430a8a19640db864d037a018c034806d1b6237dc714837d1d4e149c01580bf05623a0416690a900ee3b1c45680db04760dec1338e9486fb01b403480631b62013c6fb8e2904960b8c73680851ba6010c1be8ec70e2a493474a825f1d020b344cf87cf11fa240448892b3061e01dc1468027236a0e7e1af8e1486fb38a46fb8e6d0812100c20384c504c6099c74082f51d2a0eac166837b1a01092e1718e6d0496013c1be8db1097212b425b81611d8e3a9c75f8e2900d24b846fb8e15004e099c44c81331d290df6031824a85c701bc125c0851ba606f402185450c9a19640dd80f5a3d2149c92f4085813602146fb80f506fa0b8c73640f581ea092c6d885450cb2193404d852d094e12b48f08ea686fb03d40428df701360df4763806904c6001a1bec24b1b62009402a8077115e469c07a80851bee06ec0de924f1d4e01a48f440f5849636c401280851b2a06c472d80f51d8e12e4377837d1cda01547b0807707060e7a1bec0851bee026c171c067000e0b8c45d40f59cb603d475385350dfe092c6d885450cb2193404d852d0ca6101c32b84a7096e0df424991fd1d7e454c00680130e4616bc2d4923e8a6b06e426287c881eb092c6d88025095a03d49f18e811296095c45b829f1cd9092e0428bfd1bed055e38c87b909564b42042c5450cb2193404d852d037606f40ab8db1049614dc767872900c614d42508ea709fa02144fa80208a6b018c01f8535098e1b5c249424b82ae) (q (ReplayFast.packedGroup 6 0x46dc05f40a9800e0114291925e814b078c0388007036e06f40d880a5004600ac01480270a5a16141af80bf0a6a0ae411f40a58362078c00380a5015204dc28880a9000e161429692ab008a01040218ded1d36382c72980511bb201dc0bf88af039a477c1058eaa826f078c05281370a5a011402080431cf23aa43dd8380826f078c0d880a50152001c0dd81bd05ae47a429a80051d6e39ec73386ef026d0b5e732919900aa0b5c03b45358e0a4fd216bce7928b60b5a054c0070b0a003492f40a58362078c00380a501520034027806902de39ec2e18e66815302940d88007015214462328e6700aa144429a91990b8737c49e3899e8a6b001c232c40908061192288c0070812100c73d8465a50a0e7a054c0a50dda11dc0d881e300e202a473d833f008609da19fc16f000d02a68cc945b0152014403b82d7915a4acc06d89a925361192054cde5015204de02a89ac814b078c2968043008201bc37681b1000e144409b8e071c06383c96a851d1c2e1d2495587d51bb601441be828d014904de29681e30082010c376851100de06c400381b705ae22bc45691a723be036c46386cd08fe05ac4a08137067e00144ca83a9851a02f219fc007199e395c761820b932a1c0c146807c826f01bc29680430dda0ea40208071081206dc201919905f63fcc13e83d9073204dc7278e7b1cfa08a426480fd17bd04de398820b00de11dc96a90b51d6e04dc26485c123190b5e296804100861bb4288873100de01dc03d805102fe05dc10592ab01524b54718420b80a23ecc6f840a98cb2194c3268657015106c60f1820b0a6a00340228041008606c416b87cf067e4aac1c086ed0a224b549458e5d1c2e1c4c09a8edb1d2e0e6c93382c70b86251c4a58911116e2284188807b045211640b191da8b874b540b589411db2299485a4511801a06e44d289a9234e477c959847f00ee01ec0298163075237fc38b804d19910ea62e18510870306e47298e0b0dde3aa43888737134a26a48ef92b3244601ec44c8e8902c61c5c711433f8f9e01140218041000e0e047298e0b1bda1bbc0288077115e4acc8ef89a904521cdc1a687130e223aac756833f1d510e063e780430082001c0db83a9245213d405e828d0ec222bc95991df1352265496a928b1c061c4c0b583808ec301dc03d80511bb605dc6ef43a98372252c8d388b7134a01dc03d928b00a2014c0b187131bba37f41d492a68b8703ec11443819cba398472f833f8e921fd4381925085af14d486281e30086393c0228e7904160104703854500e2001c0dc8e31111205dc274807b115e469c8ef90bb02d608a4742833d0e06207c3fa883f1d0d06c60f185350082003410581b100ee01ec02a805302c6381470f804d02fe39a20d8c1e30a6a010c02080450026082c04d92b31352170c16b805503610b5e95989a9115e469c0038e631cca119470287cf0e921ca40b5928b1ce21c4c3818e730fea1b920d8c6ef115e477c1148995082a4acc4d488ad01b606c419f8cd1253636443dc827f05ae0e022e1ce531c9e393437687cf0e2a1cda29ac20b03c6001c0dd81bd0a5a1d8427a85230f461f2403b88af115a469c06d85c32452394c7328217133e008403485348f9306ec0de804f00aa008410b8e4c8f4714b43bac071043e09da3b0d25f03c5082e0f18071000e06dc0de8023005600a4013852d06be1c1429192cf092e02fc26182b91cae082c701435f9ca6382c38382b9046e0d7c13d46cd89ea138c2c245c389ea14742918e7b245239e22b8c1b7037a15c22d4c28d017d161628e85231d3514d60db81bd1bda14d46f14571804600ac0148e791c9e14d62918527857202fa27cc1232625138e376847c83c7002c038806f03c609da197c4c101e50b8e73f84b31cf1085638c82e9047a0b646f341e38806002c034840900de0bd4036804f00e2001c13d82e3073e08540f18e831cf2398c6f38e7f1b8a12cc9e041e3865e078c6fc8df51bca49fc6f641e383c622b495980db135211944cf87a31d9111967358e6f25aa399210ac4c104290e7e3a487290faa1eba197c007094e085481f832f073e12cc52f8e651c464ee44cf8e0b12024acc44c439f865e40fc6e88e271cd6170c751808d09620e7a197cdf5096637b2171c071001601bc13d840300d2102417a806d009e0034171832f08ca37d425c8df088cb129c038800708ca12e475d84bb1c4a373473393731d62009404682cd0b56032470788ad113111966e88e271cd6170c7598025011a12dc1cfc0c91d7a22b49dc88991c250cbe034806d00de013c1978dd11c4e37d473585c30a4d0cbe027806f00da01a418a81b9065e516c58f8b5516b2126c5ae839f1bca37746fc8db902560094a2f439f83c614dc4568e551cdd0c566f88e251b9a399c0f18025011a0b3418a432f8032001c3a487070e521b94034806d00de013c3e7832f1bca37746dc8715004a01dc45692b301b626a495c87371bfa1bac3fa8dfa865f01b403786530c9a06e40f188af115a469c06d92a31b86387c9278e651c5e22240ee816d0986225c57241e380f64b2c0f142e3801601a4037806d0032001c7318de71cfe37147108e7b0e2a009425c93c325963a0c45788ad25661d2439491a701b626a492792b91cf23a1c95f8e850dd64e5a10ac51723c1082e2d988511cbd078e6df816d1b79) (ReplayFast.packedGroup 6 0xe0038003005602cc7328e9b1bda04bc754435f814a14b404e945b0806102417a809f094e001c9678407026e5184189945728be4a5c1da833f095a37b47118ead0a6e0e14682433f9c4a05b471d4137813e129c003804d0e4626ca04fc007009a1bec04f87df0e4604da18ac2d3268d027e1af9199014a14b404f805500a2379204fc403014a14b420482f5013a06f40dd835f0042085c04f8315009a001c97d8723260a0cfa1afc315009a001c97d80a50a5a027420481b7080606f4027806d00d20bd42c3945b067e0ae413380bf09ea0d7c0158077115e22b48d380db136a11f453686c3047a379473786c50fa214dc3cf435f9c4639947548e890e32493219fc35f067e3a6c536802b278d0d7e0db81bd1cba3aa4014837d00ee0a3445780bf234e4faa19fc1b7037a1efc19f828d017e13d41af82e911fa24044b292b30ab601dc29b802b1bd90d7e7268e65005251949f4433f852239341be8e64862b02740528007009a1bec204840300160c5419f852d00d24e1c1af82f524a64cf4a2d90b316b214a46dc435f814a02740058315067e013c003804d0df61024201852d00da01a49c382f5207e01dc457826706be370c6de8db901ea37221afc40708060eac0dc835f1cca387c6f2847109fa02344f98b2911822df21afc3a506be388c1c08ddc874b3a246f4838189fa33121afc403080e0edc1bd80f5075637b427e8b7c862b013c296806d00d20c5219fd233001602740528007009a1024201833f0a5a01a417a8b5519f2516a19fd233098a01320efc1b7037a0ae405b40b3805200ac0db81bd016640fc729851d0a4d064e033925a830706dc0de80b90f1202da07fc007036e06f405c80b709ea0a3415c8e4f0df203ce23e919f18d502ce26b80f2813b029400380b3013a39f425b84b11cf60cbc73c409d8166129c04e80691bce02942968e6300aa0134391800703063a0c07f8dc5011a04bc67240ff8e464bec73c84ad19c902ce04e80691bce02942968e6300aa013400380b31cfa133c0c18e83278237142b893c2816702740348de708060294296840905ea398c02a804d0e46001c07f8dc5278202ca07fc09d00da38840b98403014a14b4204806905ea398c02a804d0e46001c2b88079115a036c10a80b3a63a3a0a04ec0a50a5a398c02a804d0e46001c0dd81b7037a002c010857125f6085c73c8e4f0df202cc19f835f1cfa027407f8e2102e601e445791a723be4fa463584f50b5103fe10b807104e639f473d86530c9a195c07f81930b6e077c71886b90d562b2a07fce7d037619340dc815901fe50e470381df02fe286a04ec04d000e1c8c00592fb1cf202cc04e435f9cc6100c20385af22ee133c74383b51c420e1454540b38df6129c2568c791cf502960268007001a002c02280a51cf202cc25684b11cf639f439184e6816700340058041014a381c0218e4f008a39e4011804d0166096c73a937b047e39f402991771c4102ce052800d004601340038e6301663a0c9e191ce81671c8c00680b3001508fe171817d256a23d2105c1b924b5078e103820117a502a60fd8bdc814b0034005804d000e02940d892eb00aa1c8c0218041008a008c009800d000e1bec18980a903c6380c03b837d115e22b414691a701b64fa417484f5267a385a0f1c045062601540218023000e01dc45788ad234e036c17481e3074a11f472b8ec109ea0df4146933c83c7010c00386f91cba02ce00986fb07fa19343a487d309f21e2c059878c81530c4c02a80071c16394c74f80a9269a517c0e688ad1d523aac06d87490dca1fd4756871b132e31d2052c04d001a475c026800d0016010c05281e304160114011823f04b60d7c0bf807b115e469c42d8e8927ce39421afce9f1cae3a4409ac6f902690b8e37c93aa85af0b5c57580f9160d0b5e07e80fb15c508fe026800d001602940f1823f0082082c70882d704b6382216bc00d0016010c0208e03008a382c37c8e0f00460134003818900f622bc45891a723be24449f48c6b09ea0a3499e800d0016010470b87bf0812100c16b82fb1bb60b4c29b87411a450b5e0de81b901ba0b1c700845b062108fe020820b0372222412d8e01037222240218e2d008a08fc7448e910df2336211fc3fd0086101c020836700e20d1c0be81af1825082e00692ea83c70294026800d0016010c0208045004606e47328e051c9a1be49bf88af234e028c73484cf111238ba0d8c7230df61f7c09bc4cb0e8502a60bf80a91d3d029600692e3009b01c400381e3014a129c967804d1d760cfc00680431bad02a60b181671d71013605281e3000e129c96782e31d4612b4759816f09623af42568eb30056129c2048403001a01047b18e131d9227046fa82fb00a20134039945f115a39ac4638731231a3fcc85285c106e64c84713404d82c6059c0268e26814b02940d88e6b00aa078c73f80a91d4600ac00381b7037a082c0068069026e37d403b8e59115e22b415c91a701b602fc96f84f52651082e05281e3037606f41058e59042e010c010420b8eea06c605281e301523a8c0dc852d0082010c7098e590df204d40d88e9300a6389c38b8163033601ec75e88af234e0e920d8c0a503c602a4751852d0086396437c802b036e01dc1be88af051a469c23e84f5017904de0548ea30df200ac0db81bd00ee0df4457828d234e)))) (q (q (ReplayFast.packedGroup 6 0x1ee600d815c8f471fec372479f910635aa3cac09505151e36110808501811e1e24186250b751dd634f845711011d8608a81d88e8f1eb4372471790521b92389c7ab27c1143e215850e8def04c434881e88d9b1d7c7ab46ab8856455232cc281057904ce02d8132839b00cc0e6447f88b611fa232c68108c90c562238314825f016409740f580aa03d232bc41b288d0d6602a8ce880d701ac1ac461f806e409a2e1c4ab215116de007879483bf01bc0ef40b38dee02ca2d8c579281d16be2a494368b530814a1f458d8d2251322c5c0271131161621891a08ae3105c842455b8852458a0bac02f27c5028e01b8174806b00d4051453781d63fd229ac05925bd14b620d84068627107c18944d98d421362294c03727d10b4637d82d08a4f109ca00451f89624bd228bc05f0c3d144620e93cc8a1f19fc7ee44f98cee4512273c0490e8d137e036935c89af112490c449ba21220e4423884522150d6e0db898683ab10940ea42338e0e08ca073c35b01cd123621393c8890f112c90590ad10f911fe34f80c1044245a4393883488cb145c284924710e5116e2248144880f19bca2543f18cde42e4a2543a98d320e9631186ba871b075ca1e80ba871719a407c841f038d0e06120927c86ef1a5c94843758cea159435b435fa41207a21a5c691025607a218ac31f230e119a189c67103910bbe3c4846e85b711543d4887a84931a4c43e8879086e1e5c88b81ea848b0fc421c846306ea0b6a119c043057208da10ac50f0a3e196a105c7030209079e1c683ed0715078634991cd03cd077e39884a50d3a09240f941bd8d1e15dca1785c681cf039c9e5418380aa4a6a0b7c4df2695059601b86f908fd03fe0fb81ff162d02ce1a68228814b1c145ff409d801a1282011d2a90479000e00384090806000c052809d005a36946d680b31b32008c6d580ff0e464bec6d484a902de368c17a82cd0306059468a41838a6e4c746d94165800602746d280b31b3205bc6d182cd0806102417a80ff014a001c0dd8407037a06e40c181df042e099c010806d093636741d5816483bf000c052809d01fe001c20180b3081205bc17a8da51b32368c1668023030636ac0dc81df00da126c2c38d9d192634849998db302561d0412287bf1881077e201840905ea06ec0de848c830736946cc8da3059a100c20482f5005a4bec6d48dad0c9a195c0208d9b0b6e162c68f416f814a000c04e8dad004636ac07f802d000e4bec6d484a90a5a09440208da11b364dec11940ff814a000c04e8dad004636ac6d784b51b4a1f3c0598d99005a001c0db81bd01fe14b46d182cd21524a8c6d488fd0a46244405f828d061d03fe6d68dab1b5e12d46d2802d001a01146d484e921520782011c0b3014a000c04e8dad005a001c20481b70806147407f816f05ea0bec2968535004601040218da91ec6366c6d080bd0b160a340ba416f81660294001809d000e05bc0c187df0e4a0944984825b005a36646d28db305a6369c9eb8da90e4a36b41fe864d080e195c29684cb0082459c6cd85b706ce36d42c5834a830705bc001809d014a36b46d2802d000e36bc0c18db30f761c442968535008236a46cd84af2559060e0b780070e564c020b7c0ff000602740598d99014a36b40038da300b2368c0168da50a6a11946d48db302de06c46d7416f8dda12bc4d640ff813a000c0168007001a05ba059c06900060274105802c813b03fc0dd81bd042a515410a800b0372496c10a800b01fe001c0ef8183094e497c29180b3037a10240dd840305ea02742c6848c813b060c253800701fe0854005816f03be497c27a8523037a06dc05b828d016602740dd80f309a63a8c74d80210f9e281210ac0810307060c031800a830703fc0c180630b61060e00380ff037a06dc05b925f0f0e077c0c1816f014a194c326821500c63864044852d04ea0f7c1f086b9103613647248e4110a238fa079c6f901e5085600380ff013a497c0de81b7016e1e1c3a140a5814a018c26880ff144d04de04481a304e902960018007036e00b46d28137094e132426784c31b5636bc6d487cf0dda085429680230082010c6cd8da1014a36d438182ef134a4b5439b8db30e261d2492887f51b6d0bbe8d391df2452027c27a83a8842b130c6d484cf1b5e36942648dab0f9e129c6d1871521524a2c6cc89a300d2036c10a872905de129416385dd047a016c6ce421580d20dda09bc137000600b400392cf1b4a06dc10a8daf1d7614740b780bd001a008c021828d199e27046d089951b66366447887bb0629085601686fb0e4605ac04e874282d700348ea4137800630ca07fc00d0072002a079c03701e502ce7278e79006e03fa052c16b069a4dd204fc0370df231aa04ec1b7037a02dc026c7810171000e04f84a7013a029402680070812100c391852d0006002c036806905ea161ca2d8137093a2d640598313042a3adc25b8ec0842b100c20482f50016013c203821512024acc1af83ab16a20e0429b8e2506f63a321c0cddd06f637a21afc00b009e099c9298dc1166e01cc24386110a6e37ca189c6530806176c44040b39cce379429b8e6e8007027c253804d0006013c8ea4003813e129c00392cf009a194c201800327ca01a410683130b5e2202001c007014a14b4026840908060bd42c380a50a5a027c2538007259e013400193ed06bd) (q (ReplayFast.packedGroup 6 0x39d6198908e9ce750ec585820515dd206638488189ccb39945924d638bf2180c6b14c5198a2081c1008b009ce3200c6164e6f96ae0c0c5a04e6da2ba485a735c2d3059a4132734c603177d399e36d86d11031399658e8303163d398e3078e629cc339840ff82091649398e3018c289cc32b941008aee9cbf0dac3fa898786ce261a72ec3c115d9396e34485c49cb30f0c5bc47b9802a1ee2090c017001a048216ac443036a0b5272bc691026207b2690c4571a41101e050875d080d271e07b812b0c02110c4e34e5588860d2a729d42d276a4f12728c67d242621c26ffc8071bfd393e3008e2d8256271e44b834a870f38b44e342d5a2ba248449781e505aa0e1a726c8230f2e21e2724c4252685391634281228ed311043b44e4388963892720c7ad106916c633f85b0847f00ac11f48ef80f223bc6354e3b884a500271bd103109e44da19dc3d507b60cea717c0d30dc9348e075840a916b006c19b88b48747115c0db84332316348a084c0af02120742075c3a301d538b6110842524ea115c34f81f3073a4d8406081b701d6102c1908094937b003c4de40d5801e003406a47a38f46196a714d26910f934860dc918b1a41389e84d8857213903ae07587fd067538761968dbd888236f25f4c41717d1050ea0e81031c3a050a5f4c66b17d1375e1f0939e81631a0c08480b0827b04f46eb4e2587b64ffa4a3c69d128d388e2c289c69c43026c8cb4e1f865a37fa1a7c40f06a10a4e149834e816302c40e94e1da87a0342164c2c9070d250632889409c3303ec5d0476991c624943b44e1787c24fba70ac8e11c2709fc20a889e938f10944e34769865a0eec3b44e118832219a707c3e108d9382e48b83509c13003c00d811e9a3f4f14a168433036e112493a9197283a11ac1ea80e706360c8468f4e07888a0f542344e0587720d5252fc01d0032297a45fc891117d380e218840a846308c415f4e0189de02126ffc4171b6e370a069c01d0032034a6fec7730f0a1c5a6fbc4570372462c6fb88729bf7006c00b80d68d83108c3604df987760e226fbc773198937b62258dec9bb7108c1909342919318044644dbf81ee105c0d98dbf069e18dc6ed4df5a33a15c26dfc41701ee36fc2b843ad86720eb2177c43105dd37ce8c18dc29b6f03f46db4df1864211246f6c42308d5339e2f68ce69bd31df44364de58256062a173c0c105ce4d826f1c44727b9377607e880706a126ce19391ac880f4f3c4d984069bb724641fa4dd9884e11a22dbc5b711ad375e19b83809bab0b9c194409585da02526e9c31b08d9373638082be9b9303f4a084dc3882e19ac07e81c68def110437b4dc18da2206a6dfc8d712320d3a6dec1310d220e2499381e89b770c7c92a4db9802a0a2a6dbd19d06a130b6338841f185a0c4a6dac01d002602e266cc42d19b211a26d9c5d520a536c697f852c9b4f111c18f91ac9b4710b451a47478f561d1a6d0c00d0235064e17d819305ed367e00a800d0175367621688150cfa21d26a1d36108a6350c2354d9b88424f4a6a1c2e7018125964b28d429b2f11346cac42114cb0f3c234496592ca29926a1c9651a85364e2239402815b0a1c05690449b2310e42314d8f8dbe1b6441a4d85890646ea6b9c72f106935b610d821905ed297e06a94408f3f297c3cf4d6b8cf6479a4dec00d01ad025604a89bc9a471a149e28cc50e920302690c68108de1dc46624343904a0d0a2dcc5790b7a16e430b92ce912f238c2dbc8cf03150d6e287842b036e1a0c9c1835b0b6e225c355436786ce1c2c1b5479f8f3e35b2680c27f1a0131e634885f518f1018613a827d00c2470a68fd369081500ee01d811a9a2b1a3c8d589730a7e18fc2e44d058cd63412689c4fb0a51341607c860b0b3534063cd889899f320942bb85f302621722616c8dd185933a638186fd0fcd339e092818a95971c7c5654ce5904a337e2bb835f8d220d7a664c66b19913366a0e836328593346342941d06c621d2666c66b0826332607c81c6828f051c9d94cc584424aec0604c9381f22e82646c42910261e1443740998ca202ac04c4c7d883e45ca63cc57706bd31d634d942498830cc41d54c338f4e0302616c9d110cd013602682ba983f07cc03281f497ff10a408980af03a12ff68248fa305b2415a56cc2cf210d2b2e3908880956700e40444a8b8b02196a536c92111a529961e18c2c94c325a4466438fa64e0e3a45dc455117524de2fa91788ed304a41c447618cfe1d823b3c69f08ae24da362c7690d8a1d9a45dc7ad0f5622ea52fc8871122363a51ac77d08dd289e0cd81f28cab192432a852e8667087419949f38a0243fa4e2c64726f10b16142840a8283050416249c188ae030c9af48c78c3215e494c40d181a2231a4dad4291367241c46c49a183ea023c3e4499f8d3e45a24cbc0950f91261e40c836a820f041c089802092cb0f2c1e08c1e928f05440f9494189e21f2249bc9a100ce4d7a487c6d1265d2326096818a816b010405a4847880a0fec2048846918f033c01048c183e645fc0ae47ff866a1ffa45fcad90dc90cce1998020917710a48ba918b066a1b9244cd0b708864ff238bc82f0e2d225e08380208617455418581d6908f462c9b1840a90731ea406047db866a102a3e8c6d50da220d23e4c1f303ea019406b4355a2be118a153c42906aa0a9a24bc045092d) (ReplayFast.packedGroup 6 0xad493652ab89421b64279498980c626228f7c5ab23dd45be8b78b8aa48300a4029807882eb05d49208f0a8ba301542e851ed8052060c4ca82c723d9008e16c805900454aa63e286f1006e0a649ca513b900e08a269bd417227634da953c5790c2a16d20e2c0f90389273e20f80a1139d089614c82248deb0a5c37a52a58e0e0412950c0112549255e4b58956a5371a5c43c5299a44218b2948c45110fd4a1620f81ca97fb030c5fe5275944e49d293fc69f2415119e22584669cd7413c84382d91f592ff67358bfca4fb11248424ca7864e329a934c3cf0a4d071e07881c6a4cf106c66445378a6e102a92fc44b10f5496e150829721dd49562138e06a04f113c0f9435586aa3b3a302c605204d3d5e27e84fb1ead494ea1685ad28393b1e8318ec720d9493620d829d0391101e20d840688cf109c2335199862e4662923c66512c5474622a91d092c708144b1410f821e42da921c3fb243548fe3be93c4a4771a7c22b93710f91258e35889630b51043e08786b0a4670e74236522f825a423a915c0f7031548a685b84ed018e152488b517b8cd6201c8bd438d8d0a10cc9e28a350719488e218877f10dd44b6218912c871b1dfc1c652099b8636042ca51fd860647a613f8899818e22628f3c54b2775478e33e91db8efe50128e8c7a905f519663bf8658a39f1dfc9e251c7886607621b5c42106d5471622b8144a36f0cb41de88251b790dae19883cf06d546d63ee80c0a04f081407c9026a363035c9b051a58ace1afa8d0c677255d467e22493d0a333111c91d518d8d32461e33c86baa3070a6404f517f8c8e45528bcc423273945d634d865a845700dc1155173866210a49c2516386324e628b0c8d712d6164a8a9c4ff20cd453e39387d7261122f637988bca2171b4436c878ea213014425c8076a1ff014c87f51038dde1cda87fc02902e201e2112c6f3135e477c3b1822510c60cf440d50c5884a4f4a861c6990d75237e27e88de80631bc4018501fa0421aa480f4dcb8de6372a85dc67712b53d0638a87cf1e813b861678ee0a16b0b3c0c14ee180aa4efa018c0311dc142ce2bb93a317413e3e8d286b086f301541bc4c5981fe316457d4f8d9cc22bec5ca81fd16613e167398afb172a080c58b47b3870a2d423b2c7450f661d927c1c02b214d3dc61b282329ed31bb425993029e833d0439b40e581ca06540ae4f4180aa2672770c50108f91b1643286c49dbf31445988b9503f22c5a6e8c4d1274d256e2138870805b159c2b287d9017a256c01692f91dc100b64ad8565017a1f742b38dd1005a1ca496d849d002a48146e788571dbd37462b392f89b970a646354dc5802a13ca4adc565017a1f643ee856712b63dc46e2872925b6127400a92051b9e215c7b7495b8aca02f43ec856712b61ca496d849d002a003434a92051b9637446e78f8d09623d047c24dcf8d6a0aaa6e5c4b30976373c35a86150922372c1554dcf8d2a3e0c6e78f418922124c47c89c38e123eca4add0b30aca02f43ec87d50fba159c2a287b1167e2e745cd8b0d09da256c3af8ba70cee21cc24683f707f62e2c1818b55041a0bd24adc66f1f1e3da4283820d12b63d0446e89c308c214b2859c567258942b63dc87c88eb71d6c5e8875f17611d6e3ae875b176542a621281d0a1231c7c395827680471c5401142d5887a103c196846305aa24f2847c0f90b6e3322842c423064a11aa680c0c71a01415e0f98888a09b1a64824c44903e523be09492170776225a115c6f9045522f614c88ee858b10a48ba82c50f5d17962f290de818b14d406288bd11f9017602e8088a08b19cc9c485b4a07f30fc60180a117c508ae11584809b43005c6d05027838a3fd64b186b09fbb109c43749478892251a7d9c6730c2a45827c4cc7d25fe07a27b1c42714693d8622a887a901f19944078f33911e2c62760c7230939203e3328ec1101e1df432e940511262c2a792c77127c13b6e06391169db3105c0e34cf98d2233e2767c1fd1d9d395e2208e56827b0f6409e4ed5884a49d2389c2890e250ea633983a8816700cc05945a9882e16a2204c40900061d541fe82c0945f00a400243f18cee28ba1b7c03727b5032602b80c88667106c1f841078856041c199836e9d9b17747664ed19e4a12ac7994cd78a5a335a767c43d06953a367468b1e9d9b01b42514ecb808a124a24bc523092d21d621688749d930ffc1fb83689d8f14047a94eb9842e3ae2761c68510e93b06331866516351d86215876081ff1a8407f480f8cca19845874335866a203a75fc4b322353aae1678eaa9d77104c0e44eb984360af275bc6610cbe354a75ac6610cbe2eaa759c299052e3e22758c70325921e4a756ce6f17193aae38c92f29d373a6c2484cd1885a3342754c0f9031531fe33286610cbe31fa07fc0ff15ca081458040ff81fe07ec5714ea7885a50cc43a4e9b8856044c02281d09d2f1b549854e9588560ccc1b58369042e041a749cb1d160214b45944e9193da279418189e089b71b4426d4e8d96a21bdc5ae4e89902e0da2407c80f24b93a1e1ff925c9d0b198c3308bb293e71dd422b908d03e5078e4f991068153078c05481e317d6081462741e38412078a054c1ff01513a0e382848e892f1c1424b4e8187fe0fdc1b743ad88a220a41d64c438c1e310a73fcb9110062e6273ec10f03d1310e2fc86031885))) (q (ReplayFast.packedGroup 6 0x338438e8dcb094e3d749678000818b00a402a84c5018a139c7d682cd221a22bc45691df01b6372c11e80010d864b3c9d68f5c89cf08342e89086818b139c83d84b7018a41c2273c4c50dfe1c8c01484e71d9a3fbc811858b02ce22bca2f91df210e4bc46e587d3000106c616686f90a36372c04f8001051a1c3c9189081267a06c48439071095a1742918c0550966060c06d8ce08e1f13d428e92e320e1146e16680551c9623b447a80db25660ba4951823d221a421c840870f094e12c4256907b20e21f64902849d0556373c28d8568852300dc16686c7011a032447640c5a7ca3eb4265816f27ae3c1c7ae8029052e031445c9086818b016438c8291018a1ec49c74ce18052338202fd31b00be48c4044907b04e206449a69060a63709c48118239263641829a6d37b1fdd492e0318301043e08e40b784c72102022437789ad04ea065c02d90228ba3174492587f0a697214c830534790ba41ea999c85720f54c76135931590ba418297cc17f02e63fbc04590229a9f418482c846d08ba353a322c66d09da1912902c0930a1a48122d6d41d285a16b427c4521836e1a6c2bc85210b613b0e2198ec2a5af18842b386b68b3b124c24a85150a12167432d462b8cb60aac359862aa59300ac258931480230044006815ca4b7115443e4cc5a4b63db2514ca2919891e2e801878aa56b17bc9644ce5888233920e2c66b0389273e33789cea2f703f48bd47658dd21d92680c3051a014a9e98e92d6999b080c66651ff8ce64a9a6e4c6fd072d211e20088468a27144c95a48c1899a4be21f3cc1f118109161f3824487e3109c1f848b5837622d21a1c3c3068523261e188c881bf107c6e4402f805e037a4f9c69f13e53a6e2878e9a9bef10c46fb42898d3647fc14492bca6071a6c95e887ca5731a6c92bc427089647e6981920aa38f143c1c35003a006462a8cdcf4d13d9400e2189002843b086c10e8aa78896102a53dd19b14f6220c553519b94f62a8a053c02f014e31aa83ec05b05d2421c95c907c9c0b10f470286f6a31728148c5889113d9462e502918b111e28028c5c0190cee48349738ccf09f140163aa93c4869f0ee4196834ea0071dfc75c4adf803200748d846598432086c56f41878862196205bc013003a02dc6da8323030d3f961b183e29eeb1a5c43f4adf88aa2b7a7b2c2190026006410b856701121f743ec82768d9b02843664f4d910e28226b6cd6d0f913d2630d86be95a32b447a682991e9d3c861818462945306e45144ce5826233926f4c6811bd13bee181833295bf1ea417b4adb8c16423a53dc88715bd28e636e86d70432004c00c821701121d0c13b4a2988ae462a50dc893110e2b6a0bdca2902f6286a514ca29147229ea506c685238d1e264f689e106122812005c44b001502fe40f942c8017004c10d8019043a00743c48427263a102c001800b0eaa11bc05f47898dae1b8c3c489e1141a1084212881b0026085c00e8efb10ca282277dc0b715093bde009801d016d283610d821d141a102a0e0cf750382400a542ca8505420a748504a859eca0a647ba4a13950a20148fc47898006462c21284210f1211b24f4c4ab23351e2636b8013003e1b8c10b801d016e27644f489e107c2495c4ea881b0f1203dc7a48ff9052e400a506c013003200740db80b700151e26504880513d1061e3c484311d7105ee50980fd141905de0958fe482bf057c0bd8185030e3bda0afc15f1e4205e477d415f82be05dc802404d8846004c10d8217003a0c940268eb8947303dc51c478b8dc21b5c8ab842f0f163ae2997c80106a1297e22a8a5ea45f17d49174a2981f203ec514532d8d2204ac975532993da07e44ec53278cee430a32cc3190cb14c862b086bea63b06dc219918a95bf224456f53178d2e4dc2989cf9f05423eaa568c2a1053a4102542ca85100e2b421d5c3f7075547e64018a7a9c3f224c4428aa69bf30cb46fc47538ed6387c43f86470ca221cc1fd87529c3f0fdc20088730c961d4a19bc71723f10bee41692f485eb0ee470f40ab889a0a0417d81b7085e102c19b833905ea02ac05780209893152c8a545598ab250245d245598ab215345dd475b8eb62d045a58759169930f63508c3d189230fa61ec5510aae30f24b7c96f124d4c2e5958549165135b617d8d6d01a102e600a800d01714c1e2248699183e413426b81b9084e12348d68469055214da8b5c131077a2094220916a99cb17cc6724f2590c219a4498463f8a0a18fc2c9428985123c92982c6fd123d111e223831b22b54c0e907887ca54b109433c88c3254a455295ec82d27354a96826808b09ad46262f785770d624af42ca45af91c2255471085ae85eb0a0417a9189254a0aea980c60b0796423a97dc697089621f297ac69b10f14bce33b86baa5d707f421e8897912e07a2974c42d10e14b9634b867710fa483c43f4edb9db642da904c679228931e633580fd24110ade0958c78849700a402a824b26b10ab615682b708154b8e01584ad00aa519a045c08f0082022a96fc4b127f14b6e1fb81d6a5af19dc34c843322aa230ca1e921903e6023c045520f8e4e483a105c20b0e92202c3c9524182ce4902969c069093d4b46951924b02714b2e3a487290dc90096028802500e54b262bb86890b8d39f63468e7d0d614aee73a8834a56b1d2c957c09309e5344e2568d12a55b) (q (ReplayFast.packedGroup 6 0x4fb4811817327b2009c0d890810d96413c0179059098a4ebc8448029020241c40c4826d06924182080c02703624204365904f005e416402a84c5275e422401492e120f612dc03c88af23be1e8408041b180be130c999405f804e4ebc8448853004e4ebc844805f208e4a0c2d5822480bf04cc8308027275e4224112802f20b209ac14880270092392c0d085ab113a4dcc00081b104be017a148c0271c964b14827802f20b209ac78384bb097241ec83881a10b56017c44e825f81d2142428a862a844b214483d41b19e0e015438a8029004e4ebc84486eb20e21f0c4c6405f809216ac8f7889d02360d7428c851503ad009e013906100be216484040a5a132408a013c02720b2017c84081a9004e4164052819c826f1704a2840a5826e01147ae8225208e06c412f8f0700aa3c2c02f90810dde22bc95991df1352029439b82758f9641c209bc05f210204dc4259088826f04dc384934084bf009c135905883630894823802720b206c41358f068363129c02f9081047204dc02a84b920e206c4007800d008a333c7ae80a511da036c11e82c701ae39aa052c1371fde02cc1139089014a00020d8c1371c960cbc00081b1051a0a847ae931f0a321b4449c8d9f2406169415584a283630cbc000805f21023fbc0198239026e009c82c8e4b132a23b447880db136208f4163825f210e39ac3b281b109ea1b44249425f8fba1ca43d7849d0da6175c2ce4225804e097c82c420b909642020d4c715033b094c8274137a0f6017c025c8572101009e02f9081004e012c91c9089026e411c132934a8097017c0138137208e09940ce9080804f04dc823804b1f5a017c8408fef1c963c1c01381a90416129c25c84bb25064784838907b0b4a142415592d28417413c7839081044a06c41058729210d08960348f07209e0154840870d042e41c47a086e900ee000445680db216a060c84382c70e521d2425280d908ae4c0a105c7151dc106c62608370835304dc823805f210209340bfc85920c104de0258fad00be42047f78033026e05fc0008705035226948ef871d132a3d7414680450a4649b20d4c02f209e420410f83010e62296c0d4873100ce08642d1874904fa0e5498184a482ff3c1c017904f210200cc10f83010f8a372c47a91df256626943988a5b220649043889023210e35c42d14137805e413c0339390809704dc02584c71e0d012e09b84a70096411c017904f00be42047f7803300a244341c1817f115e4acc7ae800123be26a43828523092e2654059828d2112082c0d4d0870e221eec8814137809604dc823417f80be420402590471fde00cc6e588f5256600bc827910d0b1612ec81184df20f505a66e582990a6504de01781328097030c7f7804b004e3c1c12781368097012c783824f00963c1c0618137a09e0b3402f90810602262439482f904ca418409b9347098e426209bd061209e017c8408fef20460ec40b4837b10a6301c84492390351012e386804b00be42047f78e4b026e05f40b3817f20c2408c83d824d209e4a8c48092b322120a7c83884a70b3a175c9a44137a5a2413c09b84c3049a067698a907a826f4b44099d2c5209d017e7f792cd1f5a017c82c816f1e0e009c365904f005e411c8f2806d204603d409b405f83623fbc966819d1f5a009c028826d04ae4184827805f00e604cc111d177204506760ce81b184de3c1a0ced07b259a3fbc038802702fe09b4131825720c206bc8238347031241c425b84c515e106268278fad00a24f5c7ae8073115e22b48ef80db044608a4113828d0d86000411e89b91cd504de1339060820309b483040a781c2040202fc18902fa41ec9708fee807f06447f7402f80be41a40178f07033a3eb414d9087014e41c40b79081007e131c0318301043e08e409b924b096a41ea0cec02f1e0e017c834816f2102029c83887cf098e0b3495186f511fa3d7448892cf061e0a6400040a7805e3c1c02f906902de420437788c108f6421c00082cf0f760a643a280a71f5a4a8c47d88fd135e24443b188870619029e0178f071182421c02f906908f600043a2816f21021eec01f84c700c60c0410f823906e209d409b808921561b6c368819d032e48dc24990230af241f49a7822511f5017e02f81b120e1017e0538fad005e3c1c02f9087041a129c26988df21023d7438a87cf2701017e0538fad005e3c1c38c87bf0522237c7ae803927024204269805e852300bc7838063094e12ac8ea90808363029c7d68037005e3c1c9f288c12102421c0d8899511da477c06d89a520fa4b5481184af1ba241ea0d8c28d05320a5c0008f5d0a3a4ac2053c02f1e0e00dc03180a720e2170c2df9080814f00bc78380a71eba016416680c308ee018c1808239099a2304559908705f20ba45aa88fb23be372c04f8001051a14745ab80bd08f22d6c2d890aa814f016437c802f1e0e0a5c363808d11da029c06d84fd05d241c4062c8c1210d00be01480c520d2139c8408723005e12c4256907b20e242949f290231f5a06c41488f5c805f139c84080c520d21be40148055005e3d740d88fad27ca41c42e892e306fa421c27a84fb051a4cf400044e7818a41a437c802900aa1c5425992a9246226b47a08001058e421c1cf9070818b00a402a80c521021bbc27382e92546421c7d6820d094e13047a0907089cf00a447d80db23be) (ReplayFast.packedGroup 6 0xe4783802b0046132403790711f06252c45b80a580ee01e602984a50bba408a025c05f2102009c83492d5210e010c82780391e0e012c000885d20c201e402880531f5a408c1cc85a280f3017c840885d20c2010c82780391e0e009c8348079049a411a03cc02b053222f4305861e8097017c0138039004617b42748043209e1cac03784a5073e0bc417e4043804e41a401c8f070056008c02f90810dda3d0483884c9266500e601184d1006341ec02f804a8047017c840817f018a0294013906900be4204376807900463c1c01c91a701ea000439b89a301b600c401584e309ea3da42c191df0086411c954809f04524164146875f067a094c6c18573209e0fc48f64043814a009c834805f21021bb403c80231e0e04d48448039234e1cdc4d492b31ed2160c0158361020100c601390690072469c07a800100623d7406280a500f2017c84080231e0e00ac27184f50dda1cdc4d180db008641643ee885920c200fc1298323063a05f46cf926e80870314052802720d2017c84086ed00f21cdc4d492b30072469c07a800100623d7409a908900463c1c01584e309ea3da42c192a9221a411c7d6804306e249b4733912f0ad503d609a9089018a029403c805f2102009c83480231e0e00ac01c91a709c613d437680f50266421c7ae885920c2055c3f1905925b226348238055049a413a0abc079174904d602f820a8267017c8408133208e01f40bf4133804e41a402f90810dda01e4052873713524acc0118f07005600e48d38f690b06477c114833d020350c41b8910d1f5903d6394839f0faa12742b4869524b5029602f80a52101031603c805f2102009c83480231e0e00ac01c91a709c63da42c191df0dda41c427e90a71eba000442b8859109641ec830908900fa411c114833d28623b348118053131a029638a813280fb0d84119407980be420413a80231e0e00e48ef805f2102009c834802b234e138c27a805f2102212c3e687c10f6e422482c8001210e1c0c03e802720d20a34159809f208d00fe02a819c807300e482c89a511f6009c83480231e0e017c840885920c200f494587c10f961edc0009071210e0e7c02f9081058e0b940c1904e807b017c0d4908080732694457802720d2008c783802b00be420496a910d210e08347d640238046413c02f908104b205fa01ad1a723be14a40b2809f09ea160c1468eb08047008c823826120b200e401a8fac8073009c834805f21021bb42e1805920e226b4062403580c6008c823826120b200f402f9081004e41a4376820d210e26b496a805b134a408c8d38dd120f600d401f80888047017c840802f20b2008c47d826b263a418483d8fb70149008e031802f20b2009c834803700be42043768e4b234e477c2718165132a08a427a828d00f2268c06d802301ea00043c8910b09460404838924f1eba00e405d80bd012650740e7931d055641ea080c23911820dc47d6805902f903d6011805f2102009c834803723be26548d384e30eba2e92011c05f2102009c834803723be265414691a709c6008c00080f50ebe2e9a011c7b1005e416402f90810e2a009c83486ed0fae1f8c843907102ae008c7ae93811f5903d627a802720d200042808f5d278a02f203cc33d051a160c27a805f21021c54013906925161ec43ae88070002285c844405f80f23c1c080805f209d01e603c906101ea099c82340f58202413c03c9061005e09b482c40798202413c02a802720d200ac07a816f12024acc1ac807920f605c411140f5826a411c01390690056040482784b1095a41ec838917727ca098c07a902282df04048278055004e41a40159465026a411c080904f00aa009c834802b02ea408c8bb806d20f6475c28f90712112062436186f1047a05bc0004189804e41a423e803509f613f47f780011ee23d720bac135208e04048278055004e41a4015837b27521b2411d871908fa0b1c8438587000213ec838826327ca03d682c80f51f5905be1638101209e098c2c38ad920b104d6080904f00aa009c834802b026a08fc7f7816f115e22b48d391df013e1e84146817520e24f9484486fd051a009c834852909ea036c080817d00fa00040188f5d1b3e475a0bed04f210e39ac9ea4175804e41a429484f50202413c017905900aa00ac0ba8d131eba0004020933d255a421c9e18fac82df04048278055004e41a493981358202413c0179059004e41a425384ad20e21c8c3f29167109e4222080c02720d21c9412e825104b63c1c8239061005604d425384b1095a41ec838917727ca408c7d68171027222bc8ef87a10202459c8444135804e41a412e8f070056096c830825720b20944823817d115e22c48d391df122214a46e5809f09ea0004146933d210e1ef422e8135099604046a7413584ae41641289047004e41a43638f5d026a3fbc12e8f0720e205bc169831082fb04d47f7802720d20974783802b04b6418412b905904a2411c10c910d21fe3eb481193e5011641c446f8f5c826b009c834825d1e0e00ac12d906104a2411c0be82e311ea4acc09c8fad27ca41c4256813482df009c83484ad00820dbc7d64101804e41a43f287df20b2460c000405f84de09a482c802f208d009e0138f0702de131c02f9080804f009c0d8908125c20404823826720f6418426293af10aa4222080c02703624204970907b098a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aec349888b152e482412c426984ca159c2b08545141609a434989fa84d309a4135426f8d2206d423a84730bea3c941374289959e04545414275836a11d423986910c0224c4137c97504a109ae43081b508e211d4239866d1266254c28185050eb2026c55288eb04b109a64458a0684cf19d48df426584ae1afa12cc2590ce219b4519425990c206d423a8473126a22944fd84730a721e5c90642578c4e275c310861b0bda095c4b4825904ca00e4348825112fa23a476789ee84cb186c310825712d209642f6869104c619741328ad30cda2adc2b092e684cb06d423a84731e4a282a131c69104a225f44748ecf12d206d42388475046621841f78ad315520d2c2c981f701e23b5c52142598bda11c423a8ac904b22b5c130c8030cd2164212cc2590cce19ac55c8a3d086600e454e8a3511222b5212bc6210c3617b4470897504ae18cc1288ac90cd219ac56b8a3d086600e454e810104ba2a4212bc6210c36095c34986911581095e4ba88e10bda06d41288ac904ae2b5c12c897111ba00e454e8ccd020228f4548825f88660976228817e84b317b423884750b2603c407c941d1479095e238847508e6218440182539f222602128c4750256171a126c5970c6a166a125c72d131108fe1c2824a847b183c613423b8ae229b46fc423388e611d4498422587820f0c1de8c10844701a48c2421d9d923102062ceb31989029605280c4843719f40d842198fbe4642005c44b084e1a040054217842e08645ef80fd1869086607b80fb18ed085e6328c1301f234d2105c7030e9600ca005c00b23f1073e00592568363002c95c41a980164c0a0d1c00b0511022e005808a833b002c19b419980164b2a0c4c00b2579060e005920e82ff002c97240ab801602aa0bec00b254905ee0058946820f002c083417580163a9a0b8c00b0f4505be0058e5082cb002c7224151801637f20a0c00b0281050e0058142826b002c3a3412380160d6a068c00b01a103ce005871681a7002c9d840bf8016121a05dc00b02a1029e00594348113002c3b6407b801650ca02dc00b2719012e00592be807f002c90940398016262a01ac00b024500ce00586e48043002c010403180b64bb2017c5e710e1007e5c68b0f03f22ca200ec1dd15c9006601980a68027167c317400b806a00c4005802f0cf21a6401c804b003e075c35e803f0432004c10d8019042e00742b38565011202ec13b87df0579007e00580310072012c34c803f0026086c00f801d07ee01ec7b28d6c80f7002c018804d8d3235fa025c67908ae1a6401f8219042e07cc8618a27033209ca01cc00b01e600d600593c5001600d48c54031801600e4018402f809600ba018c04b007e086410d8019042e00c433c804d026a10bc3c588db057a4b9c2b387df156609da026c04b009a00fc03d80d31f4627e44ee80c713c901ee01f8a5e8063012c026803f00f604d40188659017d00c606989e5007e3e8c01889dc826b00fc3c486591d2101ee025803f200600ba01cc00b0072012c009801d00f648548de80f301764fc401740f3809629ea03dc04b14f6012c01781b70026006400f86e3003a19e434b93f1241239dc30e8a8a809b27b44ea81fd13b900d6219803f0d0a400c00e877d0615002e01a803f0016108c75c87550006087201ac04d007e085c01a89ed1e9a400c03d918b13b2278456893f1262e27d405b89e480f700fc7a690031ded013601f807b009a400c00589ec809b01ec01f86d70026086c00c801f0dc6085c4f6800b026a108c026828d057a36d429284f50a4605941f083d507b628e408c881b094e03cc2dd85bd0b721884327815d20923162079c6d70dc6206c009801f0232085c0bd8a131ff203cc805416580f627b401f846c80f71164994919b13ba01ec8c541578ce618ba09ac03f0436085c995800a826710b440f410183fa485a07ac40f1c0902fe05f8aa3111e2a7a062cf571ea102fe44986e10dba1b5c37188be816f02844da852c814b3b1c7ab915280fb19cc96b407b8032007441c91b080f310a473a40678d324c5c3e4405f8aca1af2025c1b7084a0872021c4551ee900fe0218a05007e220c5044043864e27b47a6803f8dc21b7436b86e3003a462c18e8327064627944f08adf13ba38bc1c689d9016e4ca4018918b042e3cf498980a10efa27d201ec5790c2a17aa01cc6d70dc6507c9de80be806b280444989ec8063031c4fc402f9c3e286c54f40278e4601b4252402380be42040bf805f2102009c834802309663c1c25590711182421c03184af20f6129c37681a304d62acc82c8f5d0f76099482393ad005e0a5c478904f12221cc466383711f59008e02f908102fe009c01c803520b241a4783802b007e267402f8027004600d482c803d20e241a49ad90808047008c2648030806b010c82780391e0e009c834802b006a26a4959910d1f5a019c011805f009613a439880a480ef45fc0f9404b8046132483d8035134a009c83480391e0e00ac4d492b3221a3eb48ef8043209e086403d92df25f241847ae824d0d8e411a01ac0c50002012c83d8043209e017c840802720d24b54843872b00de017c840802720d2008c264907100723c1c015807900ee22bc8d3924f1eba392c2528513055621644259061211201f44348035208d0316025907b0086413c02f9081004e41a496a90870e56) (ReplayFast.packedGroup 6 0x17c56e865f08e211d411088231cb625d44b4859301f62a1c12b88931551095e22b8e2484a3094432f868908e211d4a1683a3100216444b489910d6229342a8854914aa48fc525425180be0e8c52941bd80be11d423981b50d2204ac128826f12ea25f44bb896911d206f40f483ef1302197c50141bd80be11c40ff8a3f15ba5074078942d1002093202fc47d05a6160c02f8257037a0acc51e847b04c50bc6238847508e6128a159c2b305e2134423e447ba68a18ba159c1bd05a6095c2f682630be248245184263837a017c9048a3c837b0b4c02f8257037a2abc30381bd08f60b4c335847108ea0acc131447b88fa0b4c02f80f901fa287ca0a8a7e84c7098c0de805f08fa48343cb82f112be2b04239853d0d26030c9b08a5084c706f402f847d00722b5c906879703660bc4169847508e63c944af8539158106f60de847b0d220b4c33581b308fa160c238847500724bec41185c5046625d4430896904c6288c2c9941501fa2a1a23dc5f305a506f6169825708f629242f981bc88f70b4c178847d0be211ec0dec47d09ae030c16982f108e6413409281bd0cd611c423a92fb1046172c4ba89690b2603e407e8a19282a29e223dd20d25f61e5c41184cd14990e565638f6315690bc62a282f10cba4b9a178c05f04ae0bc455785450d7e17b423e803925f64b9c55888230cf2218451881b3072a08ca178c54525ce19e433a82f10cee151435f85ed08fa11ec4fd868f0a8e2af497d8861104608ca23dc05f1572151c56042f1836628cc2a3847a85a70b4c4f782f10ce61a5c35e86bb0bda017c4ff854509a34bec411920d0f2e27ec266c47508e61a3c29c94270b8908ce23a823285e300e497d8823099a28ec17881b315a6218412b8aad00be2b2423a85fd09a2293c348823289a3095c1cf44cd80be095c26693450c5e4822266d2090cf24b9c263c6b30cf24ce447581b7241a48142cf44c183ee0d2a1c5c4451b290d1e40189ce84d71114532405f80be131c33783470c3a18542f682d308e211d44fe89d7098203e44ef859303ee25c446e838b04d6282a263c05f068e187430a85ed08e211d44fb89fd13ae19ac07c859312e2237426089df03ee0e2c9338a0b05de278a260c34708fa413425ec5df25f5017e25e805f0a8a1a548fd89f6897b017c2a286951afe017c12b8a310a8e28da02fc05f13b611f41a386150bda11c423a84730cf223ac99c809b01e227f4251c6670a0a255c2c9405f894625b44a889db13ee19e41a385ed0d2a095c23889f1097a1cd402f8a068947276c1a3861513fa11f433c933901e20d1c2f6847108ea164c1268669100242ec50544878cea1a5402f426188e211d4130437da5ba177c1104259888609621a3c695230e1a541a382d3090e0df427c888315510df634a8347090e095c90680390f2e272c35f8545110611cc5638ad31562181c1be894d073e46ac52b86930a71121e23e86bf13ee281c4ed91792416278c050802c88fb0b4c4f7447b836628da1a3c69507050b9623a82e485a70d1c16989f688070c3c0f443f195961d0a1cfd361041a27ca1ccd41b28410d1e9f88346872b1a3c55543838cea1aea1bec4710e6a153c25e403d8d2a00f21adc1310dee0c3e90385c685fb127424f86d1001a124a169c891061e0b4c27c82fc861f0d6c1699209061d0dee24991fe861f1a5c9b88257061d0c3624e90df06190c3e4f8838313be27ec4f3830f0a8e09621adc69905a61aec33b835a861f07e44ed42d3861e0d6c89786770d2e4dc416985ed06f60df431189fd13ce278c050839503f24b9c4ef802d01810e56181843b0cde11c423a852d11ae0ccc4b5884f0b210df61bd830f06b644bc34b937106f90e0e21d843d14890df64eb89e713c60f2c101843b1df50dee16989da846708cc9a9430d8f4e4a6a169c2d309ea0dec186825706fa1e9c24e437d8cf206dc34b929b10fe0fdc228915503ae363c957859e861b0dec31182d30bda22445108ad506220c3452a437b85a6224412b862f2846281c1b0835a861f095c44884f5061e0bf21b7d1ab12cd0d8633c92e7036e1a5ca1693c5232e50c4381876b0faa144c0b8929a85a7185430e85ed05a6185427a861d068e0d241adc88714150d6636984f2869319e40db8695285a4f14381876b03124a6c3d380a700f6489428984f31c1228321a3c891140d0cde2478e830e1221b2169c2d313b50cbe9d1859286231a4412892071d9d0c3e2b6942084b3031c12c429188060ff40bf426588aa05fa12bc25705220992186c457254e0bf64438ae08523224414842578d7e0a442f686210c4e0b4c12b42e3900e31e2169c47108ea27f44eb82bd8cd603e48b08ccc84af095c4ef804d13b50a4623a89ef05c60b4c82686990336049450592fb10460a4441086bf13fa17b430d82bd13fd0a464f7920d0f2e0b8c169819b141619c426b80c308e211cc2a2856104ca27dc14889fa85e319c43358ad285cb08cc4ba85c6857b0af414f85ca85c727bc169817d13b50b4e12b89de857b19c4238847510061642159c9690b250a8633b86bc853f25cc4b3419b884e19dc224904d0d3211a435d819b0c364c1a14dc6210d750a463ac853d24ee140a135c03913dd09a6219817e84b311cc34991cd03d5095e12c825709f109962b38a0684b309942b385610a8a282c12b8269156a)) (q (ReplayFast.packedGroup 6 0x92c02f866508e211d4239859112ce46ac144920b14f21e5c178428980be0944332847508e216444b888a90366105c28c80fd0d460a241f98ea510b20d421adc4d104960dfc02f82510cca11c4239888f099a146c4ad8fdd0c8e1d5490585030f2e254c8d5835a8a371b4c26886d10496109c0b78251111e2b3c02f81b308e201ec3848a830a3203f410286a3051238342938a2103423a82268c251110a223c570437f86fe27ea129c253158d0dfe12886af0aa2152426684d106fd139e39d87ee89a31b4c368824b00be11d42138f6306d605bc400807b156e31e453b44cd8496094455d888515c2109c340878310e50dae3bb8fdc8497094402f836b09a2147c4428aa915321a2c266887f018221ec3a9869b148e208c54e81fb0bf2146c12585450a922a2454b80f319d237a2266c51f09a209441b58a99110a2aa402f87970f4e1e94273867d02de00fc28e912d07f237a43aa8777014e297454b81a924ba152432b8a9d10461ab426644e784a20dac28f87a50f2e134454c868b110a2aa402f84731536139c29181fb0d5e1484523853903521a7c0f98961153a04944bb92b48a470944345805f0cca14640f48a750a9210b451a8a968a43147c128805f03f608145238a1504421a7c8e291690fa1147e44982508a3b19f401f886c89a3094444983f704a20dac4428aa908ae11545238a6b04a228d454b84d100be09440fd82591531146e02f82510cca11d47c78e5a894b129490080692661092e128868908ea092a0ded0b7018e06f228cc05f08ea0b8a28ac67d10e221b41fc87830ee203cc0ce925d0269125e0fc8dbc891315f43ff441983f242da126c7a50ea5043607b83c922f9017e02f810d140501fe041813d00fe00820ded1cb0a85043608681bd110a180c2fc8893148628ec51e821b1459092e09886f7240e173a086c1bd110a043412584e309be4714284824d0c062afa126c68b0d0a06c40de810d036a093410089ee849b465c9e284970eaa50b4400809b283a03c4238847508e638e435286a912661574831896728362adc23884750cbe1662125c60315a504360de8885049a04349de813f8bf22b5a086c24d0bda04342d884890496052409f80210af219fc0db869b0cb6024c90a410d849a18342d888c70e1204345588a0d08323b2a125c5b1021a1a6c961824b034d09363078a230bf2093450f44df8c1e137a284c603149d139e3018a9a89c717e43018ac889bf180c50e44d18a922a62251ca61031506f60de8250849b19fc0d8847d06d506f61298a0b037a224c1268685036227ba23ed3c5285a1dac01f845d8f4e0bea20cc521021a28321b7c69d233e11248cb941d011607ca0dec1bd13fd0d6e562847305e31a2c29c424d80be28fc23e805f147e28dc34581bd147a11c423a84730d36482c126844b0f2e21f4442888f105a209c5218a41014e109c005831110de28cc51d88010a9216441b78538849b017c51f865d0cc6073c52141bd93b6017c50181bd049a0cbc4fb835b283a03c408689fd1c420bc21bfc88514150d6e2a489fa865f282c129c05f110a280a126c1bd065e093412981d5141622344f74253849a094c50589df270622341c389ee84a709341298a0a85a711d41ad4253836a1a2434188610cc60b94098938310c2223412984250fd24ce454780f10511094e54d825314e9093602f824d15b90ace22980d103dd093602f824d0d220b4c529424d80be1a0c12682b284a72184238847508e619a44048252849b017c2388475084a07548b887e922aa2b345408a9301e21064404832d049a259c4b889731152171c2e2837f06a10cbe0de805f140648fc344832f06d7224c4478aa4865f48fc9e2847103aa50748cb941b01e2148c197836b0512223c567436b9c721abc74e432f9c6a1abc74c428988e211d4239865f065d082651a8a54837b06f44eb41e988e614e44ae86b0837b06f4092812b25ba277a0dec251037a07a41b5820913be347c1b581e913be471c4428ad2841306f4128836b03d208241444245848a0e22144c47109465074144942d1536494c2d99064851311d434485c712fa2344a0e80f1031650f49e2942d086611c444a83c508ba0a2491f92631c7238d482882e50fc61a9c83144a391261a242388a471552218433182e51c6a38f4261839e841308244f7436b83d228ec1b5847d912628b21b5ca250d3e0c444428a42862319f40e742638d3e002a0f4c4750d12171c4be88d111d206d418881ff03d20fbc172865d0cc2198c1318a2d1466290c7b1888f1481098e0ff89ef267203c40c583b70a4e282a128c05f140506f60de825113bd098602f8a530a922932128c25104c24b7409284750442208c2e58979114a03043cb82d326c2030c23986890412150c54c4261a5ba049423a82211046172c4bc88a512ea25a4060879726c2030c2e0847108e60984344865f0a86164c2c880f1100228dc9b092dd070e098c854426180be28fc1d1826115b9098e047806506d600441ed8e9484a306f4128805f147e197c34481bd144a11c423a82211046396c4ba897712d2264c2c986b101f628ac1308a43085a34845198549146d0946128826313be2214169447b88ae1a7c4d090a885a703043cb82211046017c23a847315861a3c2e28979114a27042a142b3910e2a82131c26314ad09be09292dc84c7) (q (ReplayFast.packedGroup 6 0xd14597823303f6223c58a8bc9036e507c9de91970d0a50b49e2844b1b4e1ddc3b590c7005e207a1bfcbcb110e2e4c1048883064e2f221a2cb2f04662be40fe81f703fe2e4c58a8bc705cb3b5c4758679036e1a5c90692fb25ce482490284c718f6196a104c345172608241bf81e884130e54172834504122e4a1bfc37f05ca0d145c98233072a0fcc59781f9162a4ef41b043f3868a2e4c1728233072a508c58a81f904122cba1cac37f05ca0d145c9823315f207f41018b2f162a115c953437f97960d144438b92868b11b41f0823305ca4d0c2108b7108da37b45a38e49162a00e45e5920d25f61c9c225869715f207dc07b8b2f100a135c8268c1f139e47d41ce8bad0fa200448f58263232a08dc9408a85202d0b961198bc705ca2e4c1008207165e2c5496e9361111a2f2c197d41d0116465a172c24b05ca2f2a125c44b235908ce125837f17924c5c5ae8233072a2e4c4438bcb065e2c549e287e328410cbe1ca8b93065e2d1c20888871796092c1bf8bc9262e2d7421d823306021a5c1a283f7085a42f443e8b71229e1e9c3d283c70a3a118c6f98bbe872b092c1bf8bc9262e2d7411983010d2e112c90692fb00720c943cb914f17962edc5a391e9165e09841318b1513421b345d6437f8496220c4488bcb04a300e45c9423384662d1c197825117250cbe125888711222f2c8978bc884a308cc6f68b468467092c1198b151c922e4c443843b08220c0c5e583a308662cbc12e8b830782118c128893c8467092c20d832f1726221c448843b06062f2c5e48345085a42f45b887a70f4a0f1c1998463175a24fc3be88d50a3a08ca1a2c24b110e2f2c33b8891179228d44398bad0eaa02da197c2c704961a5c225920d25f600e43cb87271796220c5e48bb7266e2dc4402832f165e4134131846d134247d45d680a11eb50cbe338827f216e226447088d51392493470842c991c2238c44f892505910bc6349832e85d71d7c05b424b978e0bac1728bcb05e20bbc5d68bc70496203c58a844b111e2f248ed832524462edc323867d08ce1a2c2a4887d10fe2efc39387a50c0601ec8ee8b7107ae258c57c432f8f36031c85b91cb18910bc65e38b4705d62f1c125880f162a0b945e5888f17923d8c5d68bb70a5a195c2a4868b11aa1d544c894050d6219f4734424b978e092c175c8931725092e5e382e517960e8c59793c50eaa2edc4478bc91ec62eb42d7824a85cb22145e342d386820d147e0924d10cd0a263b4921684eb1a642248427260e49d497942638cea159499a4261884a4d8434f8457037245e49058ed5070e350c04a835708f5096664688bb0e4e021416283311b1d09468ae90b7176d092e85b8da716b908ce6e18bbe8413035c4438bca81af1a7c8b48457183e4d840dc80390cee05fc5c990bd044208243938d8f0fa2035c04b8170841320e40f4c891179106f639684a4827f1a6c09f41518d3615e433e886d10e6204409fc3f707fa06a4a21887e824f1c2424740bf8e46131424e405f84a2223c503824b065e109c02f844b08d6054409f87a70f4a09643eb803304421fd47ee405f84a2223c0a8832f027e092c23a844b017e1a7c110831110461c9c0de812703d206a401987f51582396c4ba88d5158a0cbc431824b00be488c531852d072907a63d28ac4824f0cbc125869f062206f40a8879700be0944332868b024e07a20dec24b04a2138c22d84de824f0cbc125826304a215244fb40bf817e092c2258251111e05443cb832f084e04fc02f866514aa08243d387a514960d6c0d48a4d04c2138c34581e8817f092c2258251111e05443cb813f017e06a43d287ab158a06f453840bf84a21a3444781510f2e0cbc125805f0cca02fc56a8f630f4e1e9455c835b1582152427181e8817f0944346888f02a21e5c2fc82d3017e208c0938a95151a1ea40de8a68824f0544197824b089621f432394050e92256c32982510bf21a34213813f00be19940d9812704ea0b940928289005e494409a823307610a260a8824b080a0ed41d782eb04670f5c1194127865e092ca0282510bf20544213813f07de066401787f9024e04941da83af05d60f5c095823382a21e5c50881bd1431049e128868d08ea100a05fc2510d1a17e4169824b089605441978427027e017c33281b3046627ac144887701e620a40c18311017e1d4432681271fb90a262388ec51d5e1ca4261849c84b3094402f81fb13bd0546125925f02a20cbc213920b0c8e094e396803482a3017c1288151040a07ec197824b241649fc92f85270d36283c1eb8d8e82a30cbc125825104a6482c92f86470d36363ca0281510eaa1dc4447825100be2aec562865714cd094e3a9832e837b094402f81fb04a21a2c23981bc827f092c12886d50da21b4c14486ad0d52221430782f106b6134409f8a2304a61a6c23f937114ae0964539435b884e05ba178c2510512180c44786a90d5a092c27184df159e116c34d93710a122afc12c8a6e85131b541bf835b05120944129868b00be199423a888505e2295c0fd82590d6229cc4c782db26e225cc411869b1cb62b5a178c251110a1a2c125805f0cca11fc0608a230f2e08140f4428986b60dfc36986d10daa092c02f82510cca109c3bb836b02de5014400807b0dfa1c24323828914fa482c55f87970d1607a44b181fb143a11fc527428984a2) (ReplayFast.packedGroup 6 0x410c2a985491956353411e8d41242e04a41e188e3119e062c3678d5b0abb488430b855c8d9f03e407d8c6f1a5a166e2cd942c8b9f30942ab8c2e8b0b07a422b85a3074609340d490430eee054436f85851aa615246ad45858b9e15242c245cf98de1b846a045a383d2147e28f8d570a92357a28fc5510aae3542124cc250a92309a0f4c8930492147c3678d0918123244330904319fe11040f442499126092428f85cf0ba21b3c3724249a086168c22186cf0a3e092437786cd1a7e183c09486e91cf91bbe2d186cf0a3e1b96372824883d3183c0f446e58c1e198482184430d1a39f43588129131e457437245a38a3e32a436782492086328421f86610c1e223c1e18caf049a168ca1693c5239e1c0c64585c7031209fc371880d25ea1ac464c83e30faa263c19684151d163a3c49745a38c1e198462786e30d62258c4c88c9911aa168c2968c8a84931464612824917d50bc61788c2684931a6c3468661111e30bc1268c27216e031c276915d0492263c41688270d62029c28e8e628dd7309490b8d3e8dd3199475b847d18d91b9665090b71a811b8e345868d19551b5e1818c028c0b198430245978dae2f722c3ccd718cd147e449851b0a3e2bbc367858718da3544371868b0cca183c3588963132234ac46a859719b648849338d528dc7161c36646058142181236ec88f1a1d161e36784570dba09348218221035220b43bb851d1cc61b7c2c346e1821234b236fc42d102621ba36ecaef0d9e0884060882d2612054436e888f1abd1b7673180c10f2e410c330868b0d62263c4c991ab119e19640619331024a223c6398d451aca0f0c75446d7911e410c11080c1185e306441688270f4a029c28e8c2902123044216807b10dd1b3e44986ce8dab223c65746cf9cc2147c73946cd911e355a0f3c2cf03cd1b2e5d4875f168502be0578b8c8813047c0488a0c82c3000c0b084088d93031c363c88517791b0e4428b888d6722145b146ad893644fa354c88516691a9e5da8b7f162204245b642a78846112c6f682a708d10736029816703991a96a188034808f376c02346a3911e2ec211fc71b047d1a0e3d2860c8cff22146c54663937a498232cc68b229518ae39e80328c3f223c4428c4a8c1b112c0d44317888a47ca123c87310de19f4a1840ab862e466412380aa82c31d540b046038cca18122f5c6fb1b99028e25880a282f726f4224869d037207cc0bd80970ba906069478ef51e06060478245e781722aca023c0470b72410c2ee877f239e05442d1889316162de45c8810916cd1776449851a8ba322146ac45cf910a32c22e3c24d031200cc3d392f48b8722146b045bf910a34422dec8851a6116ee25d84af1e4516e644985b3911e2e5a2d8c4ed018e09222d7c893111e22146b745ab818e2e3a2d2c69b26e1168e911859b849a117403d459980da4b022cbc69d08ae21f40608c8d0f4a06220bac68102e9164609a81a28b0f15742ef92dc8b0b31b469581091a7d0b5e16b8b1315ee03dc5b7457f8afe15442a48bb08aff2eec2ab8ba88afb1a343458b2a8ae72d4c85b8b8e8ad739745774569879639622aec3e302aa41722a1c71b0df208fa299c12925d508963a7809709e505560aa82250a6505561128542829f05540a780208a870f2c1e38c0e8a6730641e48d268a532eac2a48bb48a4b23cc57945238c924e82290cb250a07221c59a43578c06183c57b432f906620ac88c4319803615fc4964187801e047c50640bb845a061a023c6a1008e02ec76f917905870a040fd8f3283a3223c62a40bb808e02ec1619179111e0742161cdd701750aee442888f17a10a064478b3283eb22144478cc083a32ccc0ff8afc819f2bcc0ff8b288177224c442888f1732473c5cb40af8a922e3a023c1b90d3a054c281842f22ae0d5c229828103ea07cc067832f017602bc5ff81d1008e0aec161840b0632244c46243578a0610bc290844908d20e1c34e844903e6053460f81b917fe49644d083572151148628188930a3f0e8c28dc885173114664428c308a0737c4281450993064b02281d1c51ce5138e07982da89bf005c006811e89a3223c65f44cda25e19dc01687e3217a21ca17fc40b279650b2068c0d105fd131e3fd899a894b1e143b9803288ff45b47f343a18f363122084c32d077a37fa068c3a10ffa35ca04cc453050210bc0848077056603440a0809903e901de09d810300ed072620b81c880ff1cf418e807f28910426217810883271ea422a83190502064c8b1447b8db61b7c3d78774848b10f41df812903ca2394471915d1216249449e824488eb03cc110405f80be1b3a239c05f113502960528ec688e30c9490d4403a16e35721cac939113a48421bfc6710ae10d160928251887e37e2056c0d1015908ce3ed92ba8413310c316905283d304a473e40d7846607a41bf92dd26c20cbc58a825115f2035c5e38209040e2e4a128c23306fe07a496e9361065e2c54102820304a22f1a104c34504120c944478bc8868b0e5457c823303d24d841bf83f31726081c1a243f388ae06e4213927f08fe02549918220872b0dfc0f48233040a0d161d18b1483d30e545c981e906fe08cc1a28b2f072a2e4c0fc8b15277a507c1008361178d0e561bf8b2f041208cc1ca83f3178e07ec2c28b1487e70dfc8ac8344872b0dfc1a2839522b22f1a1cac37f084e)))) (q (q (ReplayFast.packedGroup 6 0x60486286a906d6165c36380d68dd317ec34486b11cfa263c221915d1d191b1e2fd86610d8e39f422186b286d7165c06b812b0d5106060c08357864e092a0c0c44b1c4a165c06b91790bf61a2433086a902561b1c35883571cfa0c7c220836b03021ba2363c5490d8d061e0ce87a7116a05bc05391f3235e061c145415582aa0f8c80d4659825a04ac650410f8a92043a1b5c36b0bf61a241ab86b10f52263c4c8915d11aa19642c680c323a226ec9214789a7a611b41fd839b05ed0d5e2fd86890d62263c4c8915d11aa0d5c32c90b7110a318c9238cfc8cb3221464f857118ad0d5e2fd868906ae196492384c1088633da195c32b0d61138e12684e30eee21ca3c2cd8f1ec1071662a81c519791dd63dc933085071a7c22b899726c10946096825080f30a0c03c87b88eb315243ac476d8d1219846b28577126613b46af4769825a04ac5914765a85a204c9e281b7084239d447b874d0d161f5c0ce45378d3e115c60f92dd26c206e4213927f0a4e025429b4763a446093411080c10e4e01ea3acc5571b111d4e91191db049a01ec32387a724151d3e1db85268e8f34f42d48c86845f0f245b341c5836615dc66481c501f208ba39ac8071c311c7639382328b2713b45c743eb967a14b4585422f8b260fac11746e38bf607fc6f2432b8a9235720c0c99106560602366c5711a55183e44986cc8b2f1b8c06786a28adf223c65b41e9840a2c3a067c0cf0dc615fa067c1e90dc6033c30f871d074639cc4498596819f1b8c350856f03d21c742cd869d019e114c11083a303e63e142ef860f20d51cae33e944502a11c7637180cf03d20aec2138d428b87503432b41e98b8607a406785a50c09170e0f485c304021b8c38e888f185d1c76350861f0dca31622e1c1e9019e1a8434d84550dc6011c2e18c7510fa187c3d587ad0ade059405e8f53111e40fa387c88f112630ba371c5a5019d1b86601852d17c507a606781e903fe398407f90c5050107a606786a10d3611542d28c7510fa1eac3d686e10b3605940f446e1819e1694350856f0afe011c37082bb0dca02f47a980a11e651b8606785a518ea1eb434d80470de21b94188871c8d97090413c414d8a920532345c685278a442c124468388f24d520f4c88f03d214964498cae83d302a482181e90d1a198444980a90a3e1c3a0f4c68d111e07a2195c98f1322457446a92170ae214b4665418191aa06020f4c98f22ba485c5c341818ae214b4644414d8aae32ea067c1e903020cac0678047029a0d164428bb2865706040f4832b0dca0d1413082ba868b07a40c0832b0dca1094023869b068a2b9c57f875f0c3e482c9a180d90a4a1f5c3ee845f1fa90d160ff86a88657011c3508c59029a0d143508c5906560cee4428afe829b112c34d81f3029a467c0dc84270a4e482c43e8095104e0cec205432ba33e030c225869b03e604940a981b9008e08145848b03087e0f0c38b84270496482c43e83010f2e025441192870816242419591928c0b223c5fb436b83fe08144428c56868b2ba41028b04830307a40c0869b0896410c43e920b105a0d14681888f110a346c68e87a5047a0c440b28cf51a32042462f43458d3607a40c086610c0a06c4188868506d61a0c023860f0b9e1a2c3658345111e3492365c88f18c11a2e2ab8b608d07223c606436b8c0a07a40d886850d36112c43e882d104e482c3d28683014e0dac02380bd0096092c3ee80a48c0b1acc0c0c1810dc607a20c0c1e903021a6c225887d105a482c8218b7d111e22145d88bb30f4a08f4188816516d6180e5d58109161d06060c081e88b2b223c675434581f2180c0e2863b0c72236446b895912d60d121abc8851905060634d920b0f2e112c43e882d1046410c02386cb03620c4434283570e3a0604799857f0142101c2968bc315fa236446b860501f225644b5863b0c720d1628386e10b29060634d831106ae06c43428047047a1a9c34585490dd61ac44c789912356248446a81811d2614b40618ae316122c1c1a293308e4b04946fc471da086011c59d8b451606223c0848b4b047a2ce2365c2bb0e1a1b1c37586a904c21c5c32b875f0a921b2c57f4717910a2c6a365c0a10a5a236446a895913221b2c387c60f0d611b2e31d868b0a0e1b2c5de470d910a2d32382c1290786225a37cc5490aae3202370c7550dc11bd6442888f1b0d0a9620e875f10c214b405088d311b230b4497890705491bc6442888f19dd1bbe2a48ff48dd71a3491446e9910a31a2372c68503611b8e32e81b11d091b864008fdc8d9f33ec2d48c608cb3326c62985a917e119161e4922a8c2f2c642968b4a8b9f38ac58245c38aae2bf22d1c8610c89019e22b80668aa31a242a841818a9219620afc15f0301043620b810c84331bec10c459b8b5e1e7a2c2c04701ad15761ed881c85ab0ee416a45538dda27a22a8c65f231105962198164847b0934216824900f619244378777014e06243ff41e9912607a411e85d10a92170a124c42d00f621c211ec1e90d3608f42a88249015206dc3429197285a4f143bb85c70a264892124c24907460814636854918dd15462e7820503fe15441d18ca90aae32ba2a8cc730aa231ba11ec1e90b0a168c82186e3049208f46548d511a7e1bac307854d02520f0c4718d4b119e062c2a9855d1aa5154e07c80fb18da166c695423d8dc6) (q (ReplayFast.packedGroup 6 0x2bbc57484cd01821e9c3d2801315ce013457f867704910136181843b15c62bac1e3833280270304110845703721a5c33c804d231a159c4d092dd26c2074c2ef82250025133657383030b1a02f429b8f4f15fe1334a10458d95ca4a7c2a2858d01ae2bfc1a4c47d0691163634388e522ba229449e81070cfe1a442c686c789da031c29d46878dee2bb433fc18715fd19662e4897b121918d647088e511aa272445281c91c2213fc29d42f185e22bea2bfc66f0eba028429689a723cd0bc6268803905e1101e8db80d685e313442bf8afd0c6a22446128c0917f6101c5ee83a305e118d64488c2517f61d7431a8bdd0cde14b405088d912b2479c6134635886609922e8c66f1d750c261848ae68aff2bf42bf8891184916de16b8fe68b2b447489884b11e59163660d83c1184d15fe268843104ca19dc2bf8df711220bc61788bea8aff22446044571903a420a29bcae301422b9a268cafd07cb220c57f42e5a5f61a5c90681b70cf223ac172918725ce48149ab4345862e02ac37a4317838a02ac2cb86a103d20c5c1d1818702b6155c2fd83e5068a0d9e94c9020868b02ac0e28317030e0e8c2cb81e90aae0f940ad8154830f4f143bb91cf0d0a093421981b708a20e442718186862f07a429b42a7a6fa25e20f4c1c50156165c225826101ae0d148bc81e919b22ca45be91b716d507a63b28316838b02ac0f480ab09a2183c26880ab0b2e16340e282a7058b115c34f8839215a4b72153c5370b2e035c2fd80ab0d42056c1f29021253215fa0e2c59709a202ac2c680d70bf61a8429b824d038a0304110883926c20b143d388291bf626f405381190a3a18b415341c589a2165c055858d0d4214dc12680d70bf619942b8812b0b2a0714216922125320e441988367204116562fd868911a623548ae89911d9e02bc358458d912631b22bfc6650aae17ec2bf812d0812224c695457f912634fa153c2a71fd50d9e94992a1073a03cc90f8366838b224c0e24571912632a22abc8931aa914de05588930ba114ce095840489a3165c0de84d08a3f196411044d1868a02ac2cb86a101ae149c2fd83b7161e134494c83cf02b60f9481044d18bf61994594812b080a2daa1a2c0ab068910261dd8405881215c21f7c63511550f96096812b19450e46126824904b31b4412c43178d0a10cc2718316858b093406082210f4e0ab641480f3014e1b7a153c0f701f234e212cc7a7033907be1ce92dc83a3367440a874d06d20ab48e441cf888220941af41c58d9a31b20c0c3bf0a6502ae44980aa829b457c083c41108763c82068c7970dd502ae44780ab03022e5a055c0a90372060422480ab084e034476a8e23278a50b4a0e9197287a1c0c936878f03de1d34205839101cd03460c080d1040a3cca068c597015602a40c08537111e3ccc2c285fb0d3e0c442c280c1044211240dc8bc30aee0b8c12c8b74815702a42cb80ab002300442128449037203041109361070e1c9c04a823280233b5422481b90d3e030411092dd070e307c393839d00f200448fa82a7020d02ae0c080ab040a223c37440ab911e06042cb80ab01a21a242fd86610de21ba429688d51322053435840d19b1a3214676875f0cae3622055c1810afe165c06b85fb0d12198435889910b2e02a421180c104421c9c22481b9030216dc1198405058902a6447818101521dd45cb80ab03fe0a02055c2810b2e035c2fd86610d0a073c343857f0d62263c8ae812b1cfa110c220858d111e030c22593c5285a1c0c21981b7170e2d84055878f0e9a1d2497e80d124bd05362a4867e815306043ba814d01521b540c08597111e31cc6b3851f025617ec34681b50cc21ac49238e7d131e34bc1f792210ed905360a6820503fe07420a6c597029a223c2cb81c509a20f942a4868d0df2155c91092690d8e238446a8b870a5a33942ca45578e9e155a1f2c12b0bf61a343308e7d07ca2c6433086b1132223543a38cc90a5a48842ca44d18b2e0714447868d0cc232146768c470a5a23544c887590d610716367814d89a2223c0a68c550bf61a2433086b1248e263c4c88c9d11aa25a491081c48d9f223c33086a10a4e1614367854502560edc37c855724420f3c316815b203d155e2a4855711ae233c37180f71a751b3e09585fb0d1a1ac473e89910886110446a8b87079e3cec367477583020aea3a3c6610d62264446a92470a5a334a374c885190d155e2ab85490cc21be42b88d3a8d8f485c6a345b791aa22143a3440981ee16da0c0c4090301196641a80c10f4a20e4110845703721fd43fe922308160a2c3ca877488e322145bb44098b2e06f60de822086d7108c23843438b2e035a0c0c6610b2e1a840c080d71cc21a242fd8343015e0dac358840926e2191c896899111aa138c21983ea8813056c32c9021253205521b5c5970302035c2fd86891cc2198405786b1131e45742b98b24868717740c0c6a103023164129c425064e4d0a0c0c181084a0dac12686850686094c16d434383021a14126834304921e9c396925e868710240c0859701ae198418b8b230bf61a245908b1f26160cb421f86b112de0d0a204c181239e165c06b86610256102491087650dd215242948ce516fd10260958661062e1ba42a48b6d06b746dc5bf4317a78a1ddc12691cf084a06dc225819d0f4e22d41ad80a7062e0a2c007840886d7) (ReplayFast.packedGroup 6 0x48842e0815b0d42310c3169021025604c44498c18830717043508c430c5a0824810812b060d056603c80ce80371144198842d0b821a841048e310cfa367473a874d0f2a0a2c7d18015003605641d781830e3a2ff41cd81d0875f0cc41e883ae820b10b40548079036e1a14067942d278a204c406840308a239d49b5874d141a06741b181048807170435092210c5a310c0ad90210256100a273c0ab0c1d100e0988b87112a3062067c88f0a4902a606b8403015213d4a0a80ce880702a419584030d4510a62a68ba688071a6c00582ba8657108427340a99126155c33085630852081c03c8cad0d1a02a44428d69283e48846388d6303f6100c8ae898f065502a60548c2a8aaf158c21485568ac716e411e85dc885310a42dc451b9b46146a214cda30bb90fce0638bbc870f42dc47088d5249a47a2103cb4f110a0e1ca0a838700f20fcc103820103f63444a0f8c5c840f324464b82070ac50fce21480790b7e16f41f99221112634346858ce5055a33fa2dfc429047a0fca2dec8931921073e09881ce8ac7507c62643878ac60e1c6028079191e07fc442888f19fa33ec2d9cf6303d1158e1c3889319e10e1e721838689cf0f6c193921a870f0e1c214c8930db90e1e1c38da307e7224c2df4387912630240558d08810b1b6c6e0407980f2224c0428b6722f20a164478b74810b021403c889316ce0fcc238405f9206017a042c69f00f2224c0428aeb16ce07140058470810b01e44498387074616f202ec9bd00b901e603c845728060a1403c84e7238a10a404244e791260a143b1851a850b01e422b9403112616cc44985c70a35095e11a8e8880f3095c03c415d8ac6139a091c6e1187d01e634f8457112606e403c8e7326c24b7460f82830856048c6fd8e750b2e057203cc7750d3e115c0dc86a126c24b7460f82830f9237ec03c80970652489c2cd842d1cea05742cb8d6b0d02398c6d9408588ae06e40608221010a1c9c14282328eeb147c2ee4079808e01e23b6c42d1a411d9621a80948b8f10b412685c68eb317e406b46ef87460712165c6ef0a5907960da81290592079416682cb27ed0d5621e8354812b06e422b80c104424d8404a92dc862b1ea418a4531865a10fc70985308e9f110c611444d889a1ea41d6884705ed1d1e98486d123290d560fe83548e7712d439d40ef87f203ba04ac0951a4516ee3eb80c0896b12d42dd8594896b12a425a84b71e4d1cee7688f2a8e27012424946f18e4e00ca329c64d0ca61bc467142bf857e0b0438584011c51147e156842d018208f43d3851e8c6f0f2c19943ab87f20eaa20ac24d04420304393851c851f105448b828f113d1176126825908b90fbe07b818b07de10121f9c3f326c10fbe1f788ca871f04c41c786f687eb485c14488ef11c220ec1fa459182520f0c56d4515916a36e40ac43f5922e0432149c12b0c0210120e1c1b30872104419680f70442208c6fc823b1246249431b88d5122e0fd414981c28347068c28a87710f06202c09a819c820b10b40c18873020a47c2244d17b26de1b8a0d1c7130a2a147440887ad033905d60ba87710f0616440c4880d091105d634088750e2605d440987ad03451cae063879b1cae4fcc9434075894e01d238ec7710f0603ca37cc78302e91bd62fa908e8de3060c43e46e999f2481c72b434f849a0b6c9b8864700690a8e1a7827f0606246c4839005054514de12685368b8f08f41c845378c32171c0d4818910163a1a22ec24d0a3a00fc3bb8537014d05360a690b6872306e49b08457044203043ca871c847b117411e42ad849a0e44949882f05591b8e20b8ddc8dbf105c5f488071b6d13765f48d8122f503f607e919d17d103f607e86de8743031c1d0441983f236c420c447388e6137236fc807069d186630c86d78af21caa29bc0f326c90b8e2bb85f305c5013657d853700991b3e90692fb005a1b3a0bdc4d70d2a369c33b817a8d9f177c35f453795e60f94367867305ca48348bc853725cd1b3e57983e50d9e0b9457b917915c62b9c8e08e4315d51b3e01c8afe87cb2bf401c83e48c870cb407e86428cb345ec6c08ed28a7f14fc93b9354809b2bbc3678afb009a2bcc443865880274c5c00946598cb24c5c060801315fe44bca1085378a6e00b232cc65901c616b433f465981c619e497392090ace18bc1a4867e85bb15dc32c82dc8dab1a3ca0c46cf95fa22445774307860e1b5c6174307860e0c145fd468790fe21f44e98727010a20d42e994428a2310b40bf42f1888a1ea43c482da809b0bc40269179009a2bec17893170a222bca0bdc17b25e518ae2138ca68a2314441728537241a00b4193862a8a230b9401c8537017a483434b92fb20861e9401680f30d7e1af4339862f0e763d545718aff062623744e88ae710961442152c27f054918ae23683db00724d0c973840d0ce6157408e86870c561b3c5fc8c1501421d7c73846cf836620147f680fd1802302c60e827f087e0a92343cbd517ae2f645ed8be5100a09fc21f832d10c2391c4df85108c5700e49738c17184219cc0848c44809b013457740d388a20ddc43f80d3105220bc3d2862b0fdd013657d82f10d0e0132366c79725211a1e897867f910e2bfa2d1c8e90b4516360798376899b1dbc0c4404d95f60bc498b804c87f70fec143830a83a72034053404d95f60bc45798aef110e))) (q (ReplayFast.packedGroup 6 0xa0a144c5a50a6e2d44582810916b50a0e8db8b5084130934213844b0d0a50b49e281d5236650c43eb803524bd08060568f630412080406b4209815a3d8c19e93fb0a6e1e5c35386eb0c062df2100c35b216e238c49285f922d6043c5be41eb815a18ac077c0ad01de0bc435481b5015a03bc2be86b301b2080422181eb11c22354104833b0b521c5c2128ca6841323844e488d5015a410c06b83d71c760dac38b880f0e1a105c76c852d064e082443082d31c25082647088d51b86203c8ae898f067a2ecc5e281f30bf2082435840ef815a1b0c354828305b6169441180d71c3a03bc1db823906290a0e35481b50d860cb4056857d08961acc06c843f040207ac47082830d821c3470983e1077a37aa141c0ad0afa1b0c354844b236e035c34d887d10460a2419d42018d921aca077c32d08820e3a056c33d0bba224c05681b91072088422b83a3040239cc96e8283133e051409280eb01ae380c5a98b0b16f203bc59e42018bba02b41d18893171e2c2c1008b910cfa050c20a912d171a1d5432b8b3c84030b8c08480d7015f410c5bc40ad8bba093419e80ad08a2096418c80af18a208048cb8433278a473c16390c723e6029a057c0ad2086224c2ee845d1ac6035c12c8b251722197c1718b0b086648fc1a780af08dd02b644985dd067a2c945bc82f71cc213646288201232e0e349de8685285a4f148e780932862029c17c87f7015a0b8217bc893164a2de4220832d236e035c2c285a5167a2d4c59281b5171e15cc06c80c711c237847094201849a39841008c51277a0b6c34284330d4a50b2143cb231702100c5be4247a4461dfc3fa8247106901fe12c824107b20bdc226828700fd11be34486b1131e45742b9445f881e3642100cb1f04022d4a229c2250cb510a63c18771031110262fc82cb8cca0b2a182c44106090fae10286650bf60faa201c5ef021d0e861d091cb0e9d0b261e483ee81eb1bdc09881b5081e03d41dc832d05910fae096840887bb31fc34486b11cfa263c4c8813122ba235485b8d03040e316c6838ed319850a2e4c7899122ba235437b828a860b0c1439543cf8f4e1fb2151c40f232e507404d80f105450ebe43088092749043e330810e871313b436a89530d050d9e046847286c320e42cd43498d263b6a1a2d23f06910d0e0b185b2866b19ac649415d8ef2057218fc5ed09690bc618f82f083d3058c0f4431987fa194a12cc6d904b1041619e810481530cf405440ab89ea02aa0e2c16303890b2621f82c8837706ec18c424583fa091218bc5ad06c10c2e26a859c83e718942418ed9039203c404d830b0f0e1c0c0f9430b8c4a1e1c6c2857b103503160628004860f2c840fd8b0685ff25544b4863e85f32cf41008b1c85c345d406b40ad836a04c405642b3865a0ef499d428b8b0e34fa0f9c6552375050e3be841482830f8423440ef836602b621f832d0d120ef42fc88250a620e2432091a280ef01dc22981b9283a1a140a1843302060c2c14382fe80ef02c403b813b015a050203bc453056607cc08180770c9e03ba135c0a1065a0ef436f4249865a0ef42444243865a12220fad221047a18a20e8c0451389064e3fa8e4082b3112c29383dd19b203fa091c13116fd035621683dd1b75033e121827881770fac5c6401b867a006c06780d51e761c3c05d81f481ab0b84067833d0036074406a831709cd035635082ef0b361e040c940cf819e048c18b80d5065607d206ac33d0036033c9b8864705b6048c18b81d1085a48841a7887310e21cbc3aa880101aa0d0c6d3889302b103563d483170b2e2fbc5f38bf317ea2fc444986570a922fac5e98551063e03c417c8a0d01aa49b20fac8930a31048e0678da30bba033c19e8d9b0035033e0678123068a187a091c0cf067a006c21681230662365c22a865325fa1c3c34581c48247033c2cb92211886074419e801b02461a2c7298784824707140fa86050d1a30f4358899111aa223c09140cf8576074419e801b0d4210b4910846f0d0209ac3b8824905160b8438780cf02ea1eb43169077033a3d840ad8721204241cc094812b0f6e3522170c33d088e006a145d22102ea310a135c6d10da61be20fac6650cc22f8201dc03b06d9074619e801b107209ac0e885c1067a006c145842108a606e4060822105c207d2176c33500650b7e2a2921d0ab10a2e350870f0b361db4377426b83a2170419e801b08a606e4350826b018208843d6936105da08cc216859a84d70cf400d845322b507d63d6823283a30cf400d81d108424f4c0fa420988522ef20fac34301ae0aec0e88421067a006c340919f10e2108422981b908d20b7c23541d183a20cf441c801a83a3035c350859b0eda165a082c079020a006a0c1c5a30e9d04167218e60803702a403c801b020a112c21085c101b211a41e7815b08be48b47ca410580361084135801b020a0cac15d410580f202a42e0815b0036041409585fb0d420d9a082c38b020a0cac0fa4105830648840824183862e02ac2b741058b821a84316815b0bf63d8c810812d111e329200dc893020a006c054807917d605664428c3124420ab46148ce51831041600d88930a360c5a00dc5af0e1e006c17784e6803716bc03c81050152081c0ac832924421a840e8801b060e071434085fb08a210b42e0862d030638fc73a88730e3a1dc428a887a83a3) (q (ReplayFast.packedGroup 6 0x3fe39d831f01fe1654256912681ff12e475f40998d3611f404c40eb80362e545a4830316bd02c600d8b73078e2e52017c61d0d2a461a010c021005e364c05880212846033e08780e68163507c01040a79096450203bc6272349008605380770cf200bc2e081b70d2e115498b9209041e010c35e86271b1e1f443d6856d02e21d0c8ab80b10a1a13c411b92110206067c0d080cf0041029e03b8159005e01dc33c85c10d2e4c5c90486bd0c4e15b405886970cf206dc09e83d9014e196c28684f1118600841fc8146814f04f412083d9075a160203bc01b16e600bc03b8425231d01de054888700ed01fe3d48455063a01fa04cc685036e50b49e294310a26029a03bc02f01d6026403b836081d7006c5988bcf172a03ac5c2916b124e25ec9de8cf9178103ae00d84330d0a00bc27180ea805f03fc17280ff284602ac0178b77110e2d9a087c887015103fe017809701fe221ca0a80a881ff006c0178097283e2f3a068c01b166233945c2409780362dca017c5c101fe00bc0338096805f0344443802e81a3006c06880ff04c22e52033d2dd00ce4d82053d225014d019e9048067032a023c9084097a5ba04ec22b93610cf21a640db89a10f92485404b865b186e11ec2c040ff805e221c08782e5164a043c07f802f02462cf40a08b9102b3188c9044141836a19e4430866927e24b9c5c685450ace2e3c3af83891715048e0878679005e10bc8ab91bd22aa03c434881b517222e342bb86690be6164c1d7410f8152006c59881d5084a006c5af8bc117721fa406386e9170904164418cae81ff0344172802f11062e5a068c02f00f3006c4418bcc805f006c01780d1067a2d7c18b8b62805f00bc06886790b824b9c2b3830c805f006c5e780d100f2473c126801b285a4f143818801169210cc342833d036e4ef48cb82a3103e431c5c28451005d034603c80d111222f42068c0d100f203be00d80eb91222f32073c01b179d035600d8b5e80f3035403c80d5084a1fa40db942d278a465ca0e80e726d62a9a06acb990152034619e80aba32e4ef4a1693c50e061a140db8697284250c4065881f02ca4894902929a8153006c5ca407980360b945e7404786122bf200dc0791126043c023801b1649011e0238079803616e202ec1b50305011e02e8079015244b43239371040e110c32e81db0036473c628804701ae1dfc911824d01561d64156807b01aa1e9c09888791cfa1c842a287e6815302a42d280d705b6208c03c80ab1b464884156875901aa110409880d10d5e337c29440d181aa04c422080ab24423ad40ed801b01a2398473e40a980f2006c0558da3244208f415680a9020a1d6406a80d10d5e224c6728b9081a302ac9108eb5283e034206ac01b11262de2068c68d03b6006c62886b111260a2a055c01b00ba224c5b340798bba006e05580d100f20564a0a801a80f30344210805d00f102ae05582ba80f3350c03c40d18156017414240ab81a203540758f630412017457580ab16d503560689415218a0412068c10f00ba03bc7b181c501aa034400d8aea81a303bc08780d101ab01740ac830681a303bc087805d01a2035c06a80ff02460ab43a98b3b163a33945a2412380ba45e459c40ffa3c6488459c40d19ec6043c02e823d0b4a4fec5b68b2116d6034410340d581de3d8c07f828d021e15f402e8141055a035410385f902462c0459582cb1651048e221857d024614a42bb8199039e2dfa0cccce5050d048e4078e7d07ba048a0a0c05d160e2db42fc82cb16d503fe087857d00ba488429b8b0716da2dac20480d681df043c07780ff003603aa087c05d107201e2077d41501d7017423840ad8772117a044c3f316c5017602e85b900ba0cf4225808903720884060872725ba4d8407582bb084e149c125809508160aa402391f51fb9022602e8089015a03bc93582c281df02b479d805d050202b4044888f0b0a1a24177805d16c22ec42fc810f177502b622580890632109c02e80ad24aa0b0c342942d278a45548cb80e708161d346f190c6815b022402e8281015a3ccc37280d7028203bc37280d7033248f402e888f15fa02ac09583c91762068c5e1865f0e6a03ec251419987ae38ea0a0c6e501ae109c225805d028203bca1693c50e0601744478afd01562ec43b8819d13a60662056c05d050202242138de3015905765e18109170d03be44791b7170d02b602e927b0cca06fc346805d015a23848ae88d5131e370c0e4809b111e185c5e18bb10cfa0c4432882df03621d6435840ada16e223c5dd40898576017607780ad067a017421380950d3e0c447b1842701820884393883904c2011c192836b24461dfc8fa82bf0cc64cc202ec0ef015a098402e8717040a385c19d405d81de02b402e927d0e19017607788390d6602b41308717101e03043d28221104609fc04487670d860cb421f83271c1e0cec0f483bb07d608ec6df80d7024a087c30693310e7a057402e8276811303bc05682610e2e03043d282210e4e267c821847510520cec91e80d703d21a2404492470a8a0c9c39e87ee81df02b422589b30d5202b422589b301de07ec0ff80ad0676502c38b40ef83d602b407783431ec608045768ae50b2e101a100c0ad0afa07ac0778f63067a08241008b2b16462ca45808109165a478c33e85c31639080619e80ad0412080414480d71b4e) (ReplayFast.packedGroup 6 0x39606b806517a20134599815d15fa0394209818d01162f0c0268b33040609bc56d415d846218740ae418d809a2ccc11883c10796062e5c390fd15f9022e045815d846201945e88677009a430c599408b8462013459986990c46185457e80d702ba022c092812d204e2e1a0aec231009a2ccc0328bd10c2a09d45cb862315fa080c9298b18811708c43118afd009a2ccc0328bd10c2a09d45cb83cb01ae17b434c808b170e113c9538b1910fa14444118b7502a30fbc3198404811701945e8804d1666022c072c3a31631022e118862315fa0134599806517a2185413a8b97079619dc6fb92211696070c5ba40658392390c5ba880501162bf40268b3300222c6407b841f0ce208c482684d700ca0494431869902a22e1c0868915123a246449088a7139a482c97d837f0396219c3938823013637e421f8b6105ce3cec5a5875b053a19d435d85df01ca47740e041519c862dd4402808b15fa01345998011163203dc2248231209a218c97d839d08da11a417384231696273c1438bb081f7272c06b408b809a2ccc224808b28062dd2045c231009a2ccc87e8b8708b6035c0088b1904920ea45e1404d846201340ec80fb15fa08c4026808b03162f440ae86750ce62ec40a88bc28317062c026415d82ba035c34880fb15fa08c4026808b0d2e4bec35d88230bda188c5e1857722f6259c4b985c482bb03ec57e82310d2a187435d808b046219cc02680fb15fa04f45e88bc30cea2ec40a8d1c11bae2d2a026c15101ae2e5c07d8afd01160cf40ed8231005e2c6491a888717a2410c026815c82a308c434b8b9701f62bf404581db00422c6491a888705c62f445e18677074903ee07d8bd10392054406b812b0d22022c11882e525f62c6441181f70c020b220a8c23102a22e5c0c681d985ca2c620c6d043170e04a42208151172e03ec5e8808b046207dc338823b10464bea0a8c0fb059505060f280ac81f7058c045833d0462062c5cb81fd078a06340ec815107c6185407d814083b306345c3812901160cb40ec818b172e0f140fe843d081e058c0da81db01ae056c76783550552386c4708431051e2d2a0c6c08b03b2062c5cb83c503fa10f48218e4f01ad0546118867724f103ee219808b03162e5c1e281fd087a103c1188151178603ec305826504ba0afc5b08b87112e02b4196863d03c9054621982a901ae08c430a818b172e07f4045826504ba1b5c0a891a116c22e1c2a280ad031a50aa154c18b172e022c1188ecf11c624948b5825d170d076607880f7283a2c620c5c039046104f634a861d25e5022e5ba81db04620b4c0c5813d01162e5c97d838b0fea1762045c23108b2022a0c5cb7503162bf4a0a8b97059608c45ba818b15fa50545cb82d30d2e19dc216826510e62054409825d16c22f0c5c38ce50782035c30e86b70a8a06345a5814d17750636118869705de1dcc5d881890b622eea0c5c2d316ea08c415d8b190cf20b942158b9707960afc4438bd104ca4f1440a880d04ba2d845e18b870c16339415480d711c64574467893d0316063408380f100e22d2c0ec82b50572129484882fa857f08c40948b8704ba0b2a15dc2bf057604a48218b8685770afc5ba82bb04620a2c4e58bc2857f0b4c5ba80d7057e2e1c6728e4317862e5c40a82ca857f0afc5ba42d396ea0aec1188b7505860b2e4438bd08117022c91a942315f90b0e33b92e8857f08c4228851117a2390c0e4413d827a0aee7218b96827b08c422c808b15fa508c8e29234811708c410181fd16322ccc21588c3027a4d8404592dc85530aec5cb823128462bf415481008577505457e921705531a4c5dd42a381f20d1a14dd01924190a2e101841326010a26339829a815b04a40fe80ad05aa24f431e8e6c850b0c6c14280d4850f11244a0920d0f1a1d1c3698286850b0a1418d803916c50a164418284850f19d434b844b0372135c4d089bd25ce1aec185852e850b0c6c1938b6085071d6c246820903f61d741184261815207f40ea417d884a05f4129cde301a905f60be80e704a607ec00881ff046e11041258301064e08c437281e90e56035a129c17d24d6039a0bec25300f10046130817d00220dbc03c80e68023035c0108010849f109470340b1849e0a0c05882ad019d0a0e07780a8849f02a41e0823682170cc4010810b0856143ca0f80d726ce397c0a583b1049e06920b7cec308664db48cb413f8a161752026c5790cee1a5414881510c32196c3a5813f031205bc394929a8037006c02642818036259211bc01b170908c600d8bcc8413006c5d742078036184a102c01b0abd080600d8bc083ff006c59841fb80362d220f5c01b162d07a600d8bb883ab006c57d41cf80362e8a04fd127013e42fa0e4c887172d071e63981fd18a907164438b1a83532c340d48b0e83631dec11841578d2e1afc0ab86bc8353151c58841a38cf245c4017419f902e0cc41e8823504ae0db420681c6833b1a4c1d041998c161c120cac413217233320c1c455041d05961fb85f682b320e44de4141823a16da09ec6790d5504ee27680c70d2219c431a90b682070c0c482406980d203b204cc0990205048e33c802122a2035a081c6ad09364444424914c8133200441e849b22822154889402f8042035c01780cf0042035c9de942d278a1c0c34294310866032c01a9197013206a497a84552611))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3433981e9003603dc08688c9100242ec6be86951f66012415481190da606ea0f4cf630aca098c8e98cb522d635f20e8cb7b039e235c48c88d3124204ec0568b0d02122014086801b186a159413191d317da45ac06b413ba82a04ec22d8889039e187409e89cb103a34dc0e8413b839e07a487e888907ae11b4a03813b067a385c97b92fb241a207469b882f20be216483f87430636243a0f4c13b1c2e073c5bd92f7007202b458680d7049235dc4418d7883a341e442d83e120bd04eea0a8b68815b004c5c582e5039d004e4488ba500264fc40e7401388b2073c09d8b0d0346006c1e581e9009a2d540098b2703e607445b4840f015a0d545bd81f5a086035a0e8c459039e04ec58681a3009a004c59381d1110e2e9c2878345030e2e7c06b8ce516f507ce0f48b55039e01341818b3f225e4b1a09dd2c703d22d5421d81cf009a2e6c0df81d108b219dc8978b3f02760c0c1998755078e21cc2168b6883d70e9c016419587960652069c69701a507a60e7931703c9074644481cf08b207448b781e527e2004a0f2c891009907460e78889238a11640d180d7161a4b1c87e8b7b08ae14441d48b6904922e7a053c1d1109a20dc05341d183a24534420913e83a320fc42b9146834f345c85b8d7480cf019c009417d81e23b5c10b417b825a0efc37a4155a65e42ea0a9c48f092a07441ba413b961a2e2c59f8b9b016e2d5207ec50109fe4022075c3a70d9d0396276834881ab11241318699037219d46a1868681a31a640dc8677209a09d4993848d02f61af4147850b01c9025e0fe8203160101fe24989c3092101ee8b2870900961684277849280f305f4005c07b01d6054c44180d100fe03ac03c81eb01ce03f434d800b0412069c6ed80ea80f707ac03d807901d601fc0688ddb03f608dc04b810904020cb40ff84410366086c0738861110601342d281e901aa385485b40d1a08601fe075844b00f201ec0ff81eb01a20edc09d8097077a08dc36081fb00fe039c1088467009a0554142407f879207541de8237082e06cc4308883009a01fc0f480d5216e110c13f88e1113e23541a08c7c82770edc075844b27fd034607580d700f201ec09d809703ca4884100838b01a1079607580e71106054e195804c8277035c03c807b03fe07ac0a980e70ce2220c026813b0526075209dc1ff01ae46dc11b8259027601fc06a413b83d2039c402867101ae0b8c100833d03fe42dc09d88e1041223540f9849c82a701e40f5807b03fe03ac21391b7046e1fa412989c703a903ae03c81eb015203ac06b8891110e033c02680fd055a117404b82e3040103ae0549043019e218c44880ea80f301ec76f8c5900f2039c1f0852680f301ec62c8edf07c211b4193807880f701ec0a981bc82b3221c073407b83ca02a403d80ef03aa0564067407b83ca02a4448807b019d07be44880fc83cb07ac0f281f5044207bc1ed8097100a08844118883009a20e406a8237087e0c9c70781d5021a245496e89210e4907d60f283db03ea039a108c45d2086080417180d683eb092c21383210129079622481e51bb2039a0f2c44927fe07ac441804d06d607ec11088231072035434f88610366025c0f2916925ba08dc092821083cb025c40281eb110601341b581fb0d3e20e4431844903aa03dc1e489cf050e082433d846d0f9226842dd91b5256d069e0f4857f03f5055668081e8828718740d341038d2607a207ec0e701d7055402680eb1c2e0752075c15503aa01ee118804d00f644b433e8201244620040f580a9046e03ac76f82b705ea025a075c43104421d8c8e2824680f702c411b804d00f608049108097065a07ec05481eb082606cc21c853701ae209424b81ff1072050c20a80d501d602f415a87550b76371c081407b83d602a411b804d01fa200412681e505ea025c03d8c33056d079612681eb1dbe471434f80d703ea092404b40fd83f602a40f582371bd202f415a80fd03ca025a0fac42d047a4dc41c841e581620f7c7c0884b109a3df47bd874103e90556026815505aa039c0ff815981520e8c0f581631f0a08dc1df851f26c24b740ac809707c6079216ac2d501cd0b6e6fa810c85ab01340aa842703fe1124140c32708d50556026815506ae039a130c1db02c605f462c4155846e039c0aa804c83cb058c0df80f708fd0556094844102aa02a40b182810882076c13080d5056e025c1f1832d081e02b471981e4856f488411e820101a2035a0aac16303b609842d282db01ae056c4118155056e488410042d3825a26120a7c14f27bd0b2e1e48b74857f0a14236410b87a6042a15dc11d0b3e2bd215cc1f70a650ad610480a103d5081627e924f264a0812154c04906f50a8638c8798809347fc0248fb2853f2ecc14ec88717190a3e35a85d4850f207408e82d7248a401a118d41f005d07661e891728397443c88284ff1ef901b603683b5065e437a0e4d2972535071e32493888387071c10181f7195d0706880910709fa3dfa0cdc883009901964488064831b4a5c8ec929a8317031c88b874e82bb192c98c413f8792393a072c6990542066c2b6408b853e24da032c887198101360328bd1009a2ccc11883a31632115c2888b7501ca170413a8b9701162f0c17182490406062a072c0d7046201945e88677009a2ccc34c81b901ca2e5c826819b280a0a84979813f0ad9) (q (ReplayFast.packedGroup 6 0xa8c58e424f883e1074581424b88220d52123c0f305d9082e34b800a833b02843af850681f31fd4378404b8e4e012a065c00b01f2035c0ce8b8d05de2cf40658d2104ca097451a8b2516a62de40268305171d032e0ce8b8d001603e406b82470cee160c34b83f7086610b485e886b10fa2c2c5b380cb28621e5c26e917b0096026c4b394210a5e46ac2a28b8f09d61a3c29c419d81f2035c0ce8433085a10c45858b670cb22cf20cec00b01f2035c0bf826504ba115c5a98b79164a16ac37440f98016410c5bc80f9161602ac0d883a304d22bbc0268b2508aa04a45a98133171a06745c741338732002a07cc00b20862de433b869701f20bbc59e841b0d7645441be8aef038e2c9207cc00b2086091c33b8697171a04cc1108b250d76002c33b85830c3a186c00d8091066e004407c81f720b63f947f441338016410c5bc82470cee160c3fa820b026621cc409843116ce09ac59e420b8fea20b400582910cee1a5c105865b0ba61aea123c00b0cee1a5c436818f285a21c45b38b0b07ee10c443e8b3d048e035c821842916f209ac5c64247801619dc4388431167a1a5c1fb887d285a2c2c0c78b6710da137412480a116f21c745c6423b88461fa20ccd2dd018208849b0819908a508de03b800a8463221c5d9414182822cb2117c22f03f239fa117c14110062c6a10fc6bf0015065e0cb821b8016148c8a84217910e2d8a108c4a70e6d081e2538206802712fc00942098962004a102c4b300250806257801283ff153c00941fb8a8e004a0f9c607002507be256801283d712dc00941e98bfe004a0f1c5fd0025077e2f8801283ab12ec00941d183660a92056c1fd01590656101819481a70c8c069417b840605ea0e4c4c90391073e3aa828283171a4c0c541c783ee164202ec69300b906ee2558204836302ac1a2405980b20a82055d4230155069e19181b08333178c263418f8586002a0bec511001502561c8809481fb403407e8f4482eb18840e38d8482e7022459a416f8952004a0afc5410c7614f20acd3ed258105563048012829f07dc07b84410252053c31983f4829f0f2416d8405107608ea099c873026621b20a0cb1303f22e4209fcb7903f22c2209dcb8f03f22c4208cc5610015044e33382fe81bb14346b5406f80de023c0ef80dc821f0f2c1174097812e2c940fb8b0a821706bc0af801a814705cc051903481ff03fc27480128207155400940ef995e04ac6b340eb89fe078a073c6770015033e300864481630dd400540a98c36002a03cc4d700f102462b4856a805f07047bb84fb1ef1004623c80128017004401780eb03aa01e405880a9005e0044198800b085606dc73a8451012203bc0788363019e07fc7c6843d1c9e221c06b80e70d0a465c668816f055e05d41fd40cf80160e8c06740ef80f202a4077800a812301e4054800b012203bea0e81588123002c07780e7074603bc073800b005e044c078801108a206dc2158e7503aa01e405880a903fe3e3421e8e4f232e035c0488831029d03be03c810e81d7042c00540d58b9a18e42e54011819e002c3428237005e0354008917124421b940ff81d50402035c1308ce481ab00bc005868501aa45c40ea40d5801608dc34280d5074607fa06ac0a9087200bc00581fd0a1e1aac10080f102060662017c0790152033c43181ef00f202a407780cf00f2002c0178186819f01e406740ad865a10f41e2840f028101e603c824f00150126308801380262e2c0e780491112034406a813b015a2e9c906815711060134131927d03d503560e780491112112434e905701aa12f41c140d580922224224869d20ae12f402480ad1112112434e80eb20ad01260e78039009101b607b813e809301b402480ad161a03541bf8ba681ab390c5b44049839e00e406a8b27174e2e740e78049262e066a024c06d11a64574349921716f642dc024838b19e50356036804911a603540e740a79cce029a06ad04d015a4bec06a81190bbe03ae35f856d24fa03aa08cd2fb1046483409d815709ae15143cb80c3209a049406b86011a2a2e7206ad20d0f2e4bec41184d70186413409286990cea0e0c97385ed0bbe151406b8d151a6610841c580d480db04ec578404980da235c46781cf009200e408c404980da012446b88cf039e04ec0568b0d0ce2220c61c8d7b079218043228533024a41346594119839e04ec0568b0d187635f43008645024a04ac8268cb480db073c34a8049015a2c3420b88d7123204ec8218b7b065a0ef4084811900da04341a88c39186a03c4441861523a615e48dd8465187501b60e780ad161a0424036411996f604ec0568b0d00360434036c801100a42ec4e58d788093073c08c89cb0276035c57880ad161a03dc0368049082e235c4518919119e073c40283c90c020d4c0c792fb043e01c4411885f0e660c9c1ea827c8233073c19e813b015a04740be806d10c620744028fec80db01240e7833d027602b408c817d023a01b440e8d371fd901b619e81cf091a42ec3bb9431103e0ce40e7848d0eee1dac22292c500da128208cc0490c56073c33980ad161a235c46788d322ba04ec61d80f70792046434c904d19ce1aea08cc1cf196a4c5c0d3404983a22dec19680ad161a105c19e88d71232073c09d83bd021201240be81551af101260e88b7b039e0cf446b8919119e234c490813b015a) (ReplayFast.packedGroup 6 0x23d406d92b30fe244841068fcd0a6a04e438d8155224a423405140278342007413881c10dfe1bec39e873f22ee00f432585a7004e42c4318403da2ee068438081c104e21bfc002801d0df61cf439f86d100be14ac1b88ec109424a5c00b800b007a01046d080b505ca011a020c017008206842f680f1007a02d408f931107a20f6c0b4829916862c7459e8b3b0d26060202fc1a122ee006c02f81c104e20cfc6d5405f8e7e1b4c36881ee804f068400d8169004b1f1c026401d84b609b413881c10e021bfc37d86fd0e7a1cfc373801d004a43c401390ed219a3c548bb903121de4384109804d252e43cc3f9871b0a8600c43ab805e8033163c0b38018804b09b410c87010e7e009437f93e527da1bf437d800b21ee43e44328ec10d2a40a487180c520663f1c82993110d76077433a8cb884331cf439f8211121e4a5c97a8ec084233b042eb929724b5081e0cd816e83ff4a5c0c1416f82de01320f5c167207105867988209226d031627a826d03821cf439f856d018a05840f586d30da23b042508695002a13cc15586b883df3b042508dc5055507ae39f873d038209b406285eb09ea1b4433c80b90941031638084f50ada004437f86fb0dfa1b4476084a123fe367c0628b4483c73bc41048fd882d340dc836816d1e5d04be0978f2b21ae0a640b48379059a44d41068fd283831bec37e873f001640a40e081ff03a7220c5de41c18e7a01320ddc8871ac905be4488b9882031a4c08040cf8e2623e4368816f002a1282036c1f702561a44300806d01ee0f2406782c907da233441b8e0a833b0f2c1254193a292216488a418fa3b2437c440410b8216227407f40eb800a28bc01b8f22805f0704075802e82df1b4c24584f282d744cc766903682a7220c47b8327009904be01390e321da07bc78b40e18662095c12340a7a3aa029c25040df8cf2002a06ec1e901a902fe337852d134e0672049c01b00164fc41f2800a811f0f04231407b8ace002a023c04715dd01d6733809880df008406b404581260112035c1d3031d01a62c687a52521010e0c18193008501265f4919d01bd011628684f2804f009c0f5816f1e25009e78a820921c10096391801d04e2096c0128f0f004e3c4c0b78f1527ca3ba402287430dfa213478e404584e2096c78787b10fbe1f6478c8f1b0e32016416c874511fa26dc3ce40279b4a1c8c9788027009221344208f1d008a3c7a024c02725e21c8c0f183711dba3c5437f8ee9011a002c06b812f1e361f4c8e98152804f4bc49eb93e511721f7c76e8ee91e363c64113899900b1009612d820903d6007401487230092084c4268841004e01a487090e921d639e49f286fd0fea08642f291911f8643943ec86f321ce009402c8f6b11f6477c1148c6b067a0a3440f90df094203746cf406980aa0074014872304264bc403490f321e239ec84693af20624004070804506e23db41b38fc4808b4b3c02287eb10ee01ea034c055003a00a49eb93e5117201a479f8f7325de0162034d2f10fbe22e49f28723003a00947e58de71f9217940b5807a804b009445788ad23be036c113805921f5009e86790cb21a243349d7908d27ae4f947fd902b1ece3eec070805306cd007600e909b00d63c2401381d503d60824024909d000a425c9eb93e511723d7c7d8909f004a216c456909501b6096c02c908a804f01a40358f09003a426c05f802680d301ac784801d2136014c02a9025211601a484a825b213a2114037406980d63c2402a908b0e62014c812801d2136215442490a123ee428a013c01d213601a4047909d004e01ac784801d21361314265909700564b2403a90a1116625fc1038583260a06ae8d0800a811f00743998e2680df4804851406b80de023c272806a826f1594005408fa67e007484d87230e5a427442290a280e31b4499f4027803a389c005801d2136078c2e08137004e134c2658f0900e2023c84a88552142468498281111b9104de00e909b03c6180400d801d2641009e00e85c126a2009c81240bf830a4102047c08f017e425a047d201204a014c391808e80e348048128053098a425c3918071003a06ac047c163003a426c1ec92c923ba4282037c01d043d01ae00e8e2680d3210485140518c4e002a00ec2730992007484e80050f9604dc78482730016186c00e909d00d23ec402884c3212e1bb401589451e1209cc00e909d21161c540474069826e3c24139800b0c36189c002801d213a01bc84581bb1ebe130c4d58069212e4094015806b09ea154a0ddc00504e6007484e81bb0986425a047c211052a26a2037c137003a08e413b406b8446006a034c08f0e221c5484f908b00d201ac179806e84e704dc00e92c504ed088e0b69040826f0ecc851801d107e427202bc54b0099007600e8057000900769c98f09001645dc812872327ca3ec4820931119aa05b400e4057a2ee4094267939304e6096c845827d214600c447f929d070a1c6c78481ef00ae425c7d892e1044604dc7f84273a58a09ca13ec4cf252d015e8bb902500ae133c9ac8901256609c478481ef0b16425c9708ff084eb116458781a3003607f4594426b80162244026912f046109961f4889883330ea40cc406d83ee01b2131c69303be15dc098830f1cad098634790b284b309645b1425d93962eaa12ccb5b160a2d5c1518b3684a72cb459a8b291602))) (q (ReplayFast.packedGroup 6 0x104013912f009d009e015801f001615942a28053004e2c145ac85cf166e19bc2768ebb017e23645b189590cee4322029c57325fe02ea013c01f004e2c445818b0907820532013c01f004e014c5a182eb1779014e20c8047910e2d32013c01f0016151433b824d10e600d43aa882d016e035c5a18b3b0262031c013404197522e345ab8b0f16fa42dc20988e122ba235449e80411cde023a020cb8d225e0c8c5d988610626026c0d382c123021dbc5b5818901ea035a014c887177900962a2800b0aca007c012802b0082011c05e8029005a3d62023c00b225e011c027c21716a5011e005912f0a8a159400f804101ca4c3a020cba9171a2d5c8fe803784d62d02015c44b064e456c2a2800b0aca007c9068797004a00e40158089006e010427680e5017e45e459b404196da2d6422181d122f22d0a015d1790a8a002c2b2801f241a1e5c012802d00522ea45ab90b711ca22940af40298b9e02840728b42804b2c3c58280e51621007e00585650a8a00a400f920d00724bec8bc8797104600ac33989cb25ee451406b801b0bda07dc0958b0f160a2c4452c80248057159403d8545005607dc70b801a806f2ea40638b5680572c3c5828b1114b22c6c5818b130022199c34984ed0ebe14fa00fc02903b6002c2b2803125ee050406c807b0056007c0f98037248a20747ed861d061900de03d867722a20c32018c097003500ae09d80c7160a07e45a9401f8052076c0a0801f03f200ac11e81c4805707e4014813b00f6035c131813f055a071200fc07b00160c340148b0b03ee2bbc03d800b0aca076c00f81410022036430e823d045e07cc7ed81271f9d00a60ed800b01b215940da807b0a8a19e490482e5024617b400d81fd171a2e3c5a98693018e13b422180290856143c74d86ab03ae2e44078809b0022199c28281131bde254c47086d503da035c09480ae8053002c1728565171a2e3c2768b53018e048c00d81db01b201ec2a2831716ce2e640148b91072a0044404881d1fa100a606386971396035c159812b16f21b340c5402789da0782012c68f01aa13b4153401da7e2019a00cc62727e2006a00bc2e50015002638f80058e860006005873d009a220c37d86fd20521cf40b780010e7a48346e9890e800300940148041000a007412d82710e021bec37e873f0da23b0425093ed004e005c0048019059a000200cc73f27da1b442508ec10df60094014804104b609c438086fd0dce3c4486d902f21ba424c01580191ffe0684018833d045223d4959813902da412a018c6ff0dfa137c8ff800a80031cfc37e86fb0e0209c412d801d000a010401480251d824fb401386d10942005c00486e7006e00ac0189143207a4a5c00082b1210500c602086e70e7e1bf437d870104e200949f680271d82096c00e800500521b442508017001200dc01580310902250c4a580db116e14d409c871b00024a5c81d816d20e900c639f86fd0df61c04138825b003a00140208029004a3b049f680270da2128400b8009000e1b4c2c1858f006240ec7f181a109be3684318835d1b9e011446140318082163c2c186e70e7e1bf437d870104e200949f680271d82096c00e800500521b442508017001200dc0158031008e43047fb92970422068426f800107a21eca018c8ed11ea036c9598031027200040b6929720e9011e01586e7227500de7868f011e723cd401b9297000200c447d91a723be44ec2404009800e1b9c1048f0d1e223c0479c8037059a162424089431296036c06488a100b200c404680b304523cdc0008ee31dfa0cf490288770bc21f84004803d8ce6002a014c041000a4f9439f803d041200a47d380050052013c01e93e5003a096c3808f9f1f420a641bc8046809f4f9437d8faa8053010401e802b000a4f9412d82710df61cfc0148fbf03c645dc7cd82b1252e0002014c041007a00ac39f8209000a4f9400e825b0e0200a47d78fbd230645dc47a8f972566014c0b68072805300f402a804100561cfc104800527ca0074380873d1d824fb401485d70422011c0f882cf0f6a517c75581fd192900a67da8f9902da00a2023c73f27da00f4020800527ca0074380873d252e08444878fb91f3a3f7c14c8542807b010400293e5003a096c13887010df61bf439f86d10dce3b9c7728ef11de600dc8c188ed11ea036c4a484a1004e013c24082e90b1200f41088eec805300a408b8dca8083009400e825b04e21bfc37d873d0e7e3ca486a82d120ce01540058461008244ac48781ff109a44a2012c01d0e7a0092020c7bd1d5500f600e82710df61cf44878f370532460c47889b1004e1f1c36240278e7e001439e938e800b00f401387010382001413886ff0dfa45dc0208f23224640240e69034808300f401385ed0e02070400286fb0dfa1cfc3688041008e44e40b580192019011e0e0825b007a45dc020805f004e1c0413886ff01d6001400e86fd0e7e1b9c6e5829911ea4acc4a4807302c6011c24085830c5e176c051858f03d5028e7fe8fe1047e404202fc05500a640b2020c03d004e1c040e08271000a007437d86fd1e5e3cc477c8299069a163c023822a807b1c040e082710dfe03ac002801d04b609b437d86fd0e7e1b9c01e816100823cbc7958dcb0b1223d44a48481008f03140054041807a082489987c7025d00f688d911f1e46434c6e5829911da) (q (ReplayFast.packedGroup 6 0x2a05bc623001502d6310800a8167187400540af8d7a002a056c6bb001502ae35a800a814719d400540a1a17a002a04dc0a11615023e9228570811b055c005406380c603b202fc05f005502261b68517043901de39c83ce80df205c07c406d8aee17d415e405f82060132024d30d001500e60009190806f066c014c1bf00560c9c70b80370052112493e915b00820b5c92289ce8053385c01b801b037e00a40fb917904a500a6005931701b200a45918b2d02120cac590402980164c5c20f832b037e0b5c922881d023a3e4c01c814f005100e65b281c716dd00de00586730056002c34b86bd005b06fc005920d22f200b405080408057002c01b8b8d00722ecc0158b6b1106054c026807716f900de0158b6b006e11440be8230806f2df403b81e480570124594800b00562e3401b81f904e900de0158b8d00922ca4005805f161e00dc5be845104d208c202fc05f17560b8c08480d720862df202fc02b171a221c5d9805f009a01dc22e8b7c80bf00ac4488b8c805700ac00d8017161e0124594814f16fa105c03681f48057002c01592f7175500ae02f8b7d280e0f5c0158bb280bf017c5d9806f0335017e005813d0246035c1248b0e8093002c0248b8d01a22ecc02f819a8093017c0f240378462002c13480ab08aa006c5ab8049077e3b3c8ae893d020e00da03bc05f16520044005807728422eca03bc29d00df112c0379085168101be00582e5161e0c9c01c844b262e2d5c02f8b290886004434b827f27de0edc5d98671083e218400586bd0d7e456c33985ed16d62eac922864280bf002c98b8b5708ae088400e8823161e06cc0448b7d00be2e34068832724fa41345d9846d22b62d040928861076e14c45b5405f80164c5c5ab808916fa10fc00e8b0f00be006c03780d700ee0972037c00b003a2c3c209808916fa017c00d806f02f62eaa044c00b003a2c3c02f801b04424c5c5ab904300e6035c5c6806f08762eac03bc19504d639ba037c00b044201bc5be845d17660a74039c32724664132037c00b0442208c98b8b57025a01bc4be892904a22dac910832b053d01be005869700fa037202fc06f171a002c02f823080df002c02f80731682115c0a2806f161e43f45be80d708465054a0083a916d60edc1218baa80e7002c22b814500de2c3c87e8b7d01ae01cc5c6941507522dac1248baa80e72ecc039888b009901ce00590fd16fa10e422c828d25ba049422b92190186051406b8699262e088403b92f71d5a2d5c4118ba910fe2eac13f868f0f2e077c16e405f8cee1a640dc81988027011c5c683c9100a1804105800b00262c2c33c801d164a004435e40138cda2184105800b03660ae407b8b25044203044118b8f0f2e13b43478261172201f40fd853912be258446a89c9129e25dc942837f1c220354280816d0025011e9f8800a8083010459e804700822cf401080d700be2c0c0278b4500ce2b9c101828b20862cec0948109163a016459c4067827a002a02fc041167a002c010804981ae06c40f240418016010401080d70896002c02f8b450cd2200c441804d05ca410c1938b03049e2cec24393ef22b62d041db8b39065a0124371891d123224ec4e688670a020f846828ae680bf002c01080fa809f272c0054021809e2cf40108b390842002c01c844b169a220c140804c80a700041f8404f808e013c0298b3880b3115c0be4053885a002c33b8891009a09345148b1d00225082027c45900160f1c0298ae703462c0c0278b3b049220941968b45092e0ea458e4053910e2d34005805300b20b4c12f8b3a80b3014c005892711ce3b3c58e801d03c9014e30083c71606013c1018b3b104a04b40a8402180160084020c039169900860208ae700422c0c0058883009a4bdc9f78b4507ae092459d404180a6002c02a8b4d1106013417292fb262e2c0c4118b3700822cec086941304a1015601c800a80a7002c400880521762d32020c3c90c02002c01c92fb169a19c415c80411639013e581800b078e013c573860101ee080c9968b1d06ee208c1378150809f002c87e8b1d03f2221c1718b4d168a11740f24041a09a0e74015d3ef033500a65bf80c716a100965d98b1b01422d32008c011003f4c5c005401180f6002c2b28697003e009433c82e50246006c0159209171e2d640088187005100465d4801b03b62dfc09480411c3602b45b6850f1d362ed4008901c808306dc0ad85df0baa21e443e84f725b500ae00f8041087a013c08090b7069600aa027c041004a002c34b856500f6151447288e3114a25dc0278b5709da014c06b81b1042d014e34981e9025603547268538809f0104012800b0aca01ec027830d036208c2027c0c711c6249447288a50082058c005802505ca007c34b854501ca16c402987971046035c94881b10122221c5c4812903ce0912020c69300160094172801f0aca15142b98b53171a0154472402b81ae410c5a84027910e2f12012c02b003e002c34b85650a8a00943cb887f10f24a441fb8401086e010402780270ae62e3c472869300ab031c27688a50a75009e027800b0d2e00943cb8879252221fc1fb8565003e00ac20084370082009c8978545110e2ef458d90b711c2239446a88a506461744029809b01ae069c266816480a71a44363404f80161a5c012879710f24a4443f83f70aca007c0158401086e) (ReplayFast.packedGroup 6 0x5400d8b1f1602004c592843b001a036c0208e650c6d0036009813d0019004e09b80130055003e09b802b002a0062006c137002a00ac00c80d9026e01ec00a8ddf001a3e9400e8f3d0172179c8eb800f040a3ea200ec07b1bbe04dc0068fa5005614047d587d50fbe054c0c0401980620044009c02d1601003e6cc813700f60034250849f23ae3bac36c8eef008a080407b8eec8017039c0718872800701ec00a800f00160064097802107c6004c3aa820b25221f5c00180690eee034c07a801f26d60322009c0150032002c03d801d025e00841f18741001e082c034801f01b24a443eb80f507361c1c13b80cd0ef2006c1ce87030eee034c06b807d248a0104009802f00963f22017ce65052e04ac7a54021801e00843eb813b04164a44191807b1b1e00ba010c74100f61fb401d827b01020084076403b803e25148218ff2803b003c00e8019001600ec3bb877b0ec900ee105822125ba005406087a500d206240584019828202a40de8018805f1f440174019808e050405480d7003e03643a0800b041601f403d80150036006406d8323045a034c03b815b00c20edc01d80df010e029c3b48f950097221c0b9403b80f6039200cc015028202a406b801f0e8217b4005800f041601f403d803b011e3ac426d8019027603d408987d700c210dc74083b701e2031c00d80871c5a094a00cc00f0076023c26d820b00fa3ac474b80150036050405480d7003e002c411883507a20cc41b4842b010e00ac129804b003100ee0a080a9001e1c1c01d806b0f4e1cb409d403b841601a474b84db24e220d409d402f808e03ac3c94019972200ac0208259178a0bac589400b841601f4007810700aa05ac00b844b018a0c9c03d8015043e04bc023908527de456c00c80d724e204743e8839d0016491416b817704a5003e3a0800e804301ec097400f808e003c03d80ff004200ac0e5883f00f61fbc0158015003600ec0a080a901ae0c9c105807d003e00bc5928b910196012a017c021001e01ec07f87ef005600bc23b8015003600ec0a080a901ae17b418087e70f2e082c03e801f00ba2cb45ad809d06aa07f4132405d80da017409581fd087a337a02ecb01110e4f1459a400f807603fc03d87ef028202a406b8327041601f400f8015012201a407a800f1046006c015810f02ca025c02583cb1649012e2bb812b0d2224dc4be88e91d9e2e645a9805d171d00ee96e807b0fde0c8c110801f24ca01ec3f381410152007407f80210fde0c9c3d2820b00fa00549b08dfb137a006402380eb017e025408d843500d200ec02580a5005600bc0bc80fd02220f2c04241119e8613ec7a340a5814a00aa010c02101ff01ec3f78323018e011c05e40c987a20e4c0638434804301ec01080c781be0392010c08f008e0082047c20b018d008603d87ef02820c9c105807d002a008407a83d1073a4b7440e8031011d008619183b701520c9c1808020817f0054162402181ae082c03e8015058a0082058c7b92475008600d8031014e00840ce8520807708d401d8174814f2de45858b991722107c917409d976a082c03e4015846e005409c409b8056021604d8b3c802b02fc05980b1002a08dc027809c802b02cc05f813100e208dc0598015010a052484680a6810b02cc091821b028606b439684a107be048200ac0b302d2044401e85790b6a08dc05f801502b214dc6e44015816602fc09880b302d2044401e85790b6a021411b80bf267e128406480ff002a166409b839706b21f82047d2450056023c83784ff1eb5050603d821e827b05cc4438b24820302cc028815081c70fdc089406b80d6059202bc0570a8a03aa02bc02b00ae066c5de40cf88da09541d58e06819303240678ebd04123a8a067c1d5040a3a7a064cdaf1b5a08046d440838be6066c5e2407f816a0402007c485019100160418004801b0bf405f80cf00fe003c00684a125561b4424785a102ad033e067889c80671c7c3a48033027604f44e940139732004c5b3409d891e1244368809c812f0f2c5c84087812e038a041c71f0e4204ea039c0b30282087a038c0bf016605840398087010601c42494187a1b244f416c8fd6830702fc059816083033e947d382011f5101ce9c98087130601ca0bfc0d51039058605180ac80e702cc0cb80bf01660584043813100e5058604380b3017e15e40b081910a1105060a080a30ad905ee280802a82eb08d4000827882df00ac026854b171d05b6026888b02dd04160828cb082d71c0c48f41698af2058203ac5e9013101ce99f898300e9002e039800a82cf4bdc005401d803a002a0b2d1a90015050e0a1800a8033006400540438086002a091c123001501a6034800a82c342bc005415fa28a002a0aec1750015034e069800a80ff01fc00541578552002a0aac2bb0015054e0e4800a82a30634005414f82ba002a0a6c26900150516144800a82834544005413f8536002a09ec183001504ee94d800a82730c340054131a5e6002a097cf490015049e0d8800a823f099c005407d80fa002a08bc5ad0015044e107800a8213430c0054107a5f6002a081c17f00150406822800a81f7413400540f79b9e002a07ac377001503aea10800a81cb4b9c00540dba25e002a02dc05b0015035627c800a81a3474c00540c9a512002a063d28d00150316906800a817f1a5400540bb8c2a)))) (q (q (ReplayFast.packedGroup 5 0x47c02b84cb1c6d001e080820b040e001c43c800b22821bec01940078202039c0848d8f0fa2001c89f87f501f220d4397810101b2061c026889116a5001e0738721006a1ebc05040018042216c427885900820004003820702460404105929101ea20bc02d81ab0652489c87a90f900724a5400f811f21c643dc05e817b1edd001e0008007008e010422880f500422164022805b029a03540438329244e03ac82a84e100710006003804101ea0edc0008045003a48041c0400184164a4407a8829026a216c4278859076e0004080913f0e16018c3654007808203d4414845106e6008442d884f10b20edc0be8331000e058c080802d007601240a391b880930124146833d076e0f3449591df045a156c9828819013d0126194922721ea4c1487c403b88a205f40b6402d82ce001e0238021008211440be802d0662082c94880f51052216c4278843076e13441e5803b0092014c414882f009611440be8d6f1ace03bc63981c31a1e19c400383fd00a1014e41487ab026a09040378235011205d2028c03d0416110c72a835f11c215d446a9443033e03ca003c45102fa35bc414882f009631cc3388d670d221e5c07087ab0e921d446878d5f0466110c0038f89070e03c40ec8cdc80970cc40db842b022a1d8473a825703b2211c8d7403b805a2e6444181bb1ace03bc2bb86690d22172401d897518e625a42158ba101e2261a023c0410042267c023805909a20f2c026804991062e62023c99f0082011c1e483c715dd011e020802116ea22445b34045804213441e583c90596220c698404180420064049805507920e2c5ba888316ed008600a800d004100ee0458334803f1d2400f402f815604040069253010e03049b08df71ba900b6032810480131ec47b687cd0f7a3e1c0048f8a8043000c046401f8e0603e200ec3f907fe040a00cc05507c2007c00e8051016e006400a820b018a041c225941500a6500440e924507fa108c01080ab005a380409f89d30cb6492461b80cf01d20692016c7910eb6064a010c0af0146017c3c8875b2271007e16383e1057d007600e801901ae0f8400a80c5020e01540af9415280204fc3e8803d0146108c0219195003d0076a03801901ae00540af9415047600f4051881d248a1e440e7801c803f073c922801d8106450a00cc01500e600642658048803301c41f08183002a02cc00f8167003212640d685e9029605240d7809906ca007200fc04f016606b4033881d00e9007622391c304f100662b6810a802704640ae4011801a03aa007c56d001b01ec1cf801f001a004400780171649003e0088503001a01ec0938138801b004400781370056) (q (ReplayFast.packedGroup 4 0xc0cd40158416028c00a820b014602b494b81068027000c0098b0b0266081a009c02501ae009c5928b79088200740ad8aef025a07dc26088e3119e25dc4648cf90c0220940788b912042008c0099296804f000c10581b9003a00940518207044203040658d8f0e4e1f445c888350a3a00fc0b887fb042a142c03f808c804b009400180bb0041009600180d5040d007610580a3003900865c880cb040d005608c80ae80232cd40fb8afe801b000c0f2400781ce37da001c00300420054003888716f1001e1058003002a004400680af01be001a010c01100062e2400ad0430041000e1058011001a00541b9802727de0f6c1db80af029e193406f803d014605542ae801b248a0b5c7f6800303ee00a459a8bc516ee49f419680250dbd000e105802727de004400680af007a157400a864d01be0f6c0a7815505ae491480780a3000606a2013c02d0022005433f8021005a004400680d101ca037c10f837d0a420714094828b004d00b6006802101a22e440088b99002a2bbc07280df043e2c2c1be841f038e148200fc04f01ad007608080ac8017040406a4007814600165848037171100060108001000a0064049805507860f2400388831c8634a2003ce4316e9001600080910002082c010885b109e210c42c83b70202001c021913f000a) (ReplayFast.packedGroup 3 0x5c08380550032006c015804d18921a3c06b804f0bbe087c0078e4302fe055416b924520263fb40c28eff09ca215c00a40078006081c00680cb1722007c00680cb1722045c001800d01962e445c7801302de00ac0268b0b0016001c59e809b017a03542bf80b50042003c004400b801a2c2c0098b250046002c0184023800600340658b9124422d9c009802b009a15fc8db8b3d00b62de2010c02f01d5004e00181e50026410c10580130042114408f820b031d0086001801300461144010820b016a063a000c001050d008e083882f2086028c07281190939005600c82d70032491440e811d2029004e00a8012803b))) (q (ReplayFast.packedGroup 2 0x244b08977000a20c41ce838b01ae00040a280dc800b00244b0897712be245c003801700aa004c00c801b1c86002c0279245003a00145bb810d1635002e10580fb024a482c0098079044a041c41180550896006406b83e70d1e00f49db801d17890026001820b000e482c0098079044a030c07d81b90f2e) (q (ReplayFast.packedGroup 1 0xc003801700aa0064026924505ae207408e8fed1106004458d4005841600f40a2800f01c900061058007020e208c00b80550026006400d80fb024a) (ReplayFast.packedGroup 0 0x3000e013402a81d30002004c00380051c86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38834 : (runProg 6 (evenMask 217) (s38834,get4 s38834 0) p38834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h35 h60 h64 h72 h80 h84 h99 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2946,Z7230,(R u1 Z3 1)⟩,⟨Z787,(R (R Z4030 u8 8) u72 72),Z787,Z787⟩,⟨(R u93 Z1490 93),Z4959,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2252 60),(R Z6174 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u84 Z177 84),(R u127 (R Z3263 u125 125) 127),(R Z7477 u80 80),(R u84 Z177 84)⟩,⟨(R u93 Z1070 93),Z4451,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1737,(R Z5168 u103 103),Z1737,Z1737⟩,⟨(R u109 Z2363 109),Z6474,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z483,Z3505,Z7692,Z483⟩,⟨Z1201,(R (R Z4751 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1943,Z5522,Z1943,Z1943⟩,⟨(R u113 Z2552 113),Z6774,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z581,Z3733,Z581,Z581⟩,⟨Z1374,(R (R Z4842 u8 8) u72 72),Z1374,Z1374⟩,⟨(R Z2133 u97 97),Z5781,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2776,Z6989,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z2998 u124 124),(R Z7300 u80 80),(R (R u65 Z34 65) u97 97)⟩,⟨Z901,Z4107,Z901,Z901⟩,⟨(R u93 Z1527 93),Z5000,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2279,Z6246,Z2279,Z2279⟩⟩,⟨⟨Z267,Z3328,Z7509,Z267⟩,⟨Z1114,Z4535,Z1114,Z1114⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z5247,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨Z2435,Z6543,Z2435,Z2435⟩⟩,⟨⟨Z510,Z3572,Z7744,Z510⟩,⟨(R u84 Z1238 84),(R (R Z4771 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1968,(R Z5560 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2603 113),Z6832,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z607,Z3792,Z607,Z607⟩,⟨Z1401,(R (R Z4862 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2170,Z5974,Z2170,Z2170⟩,⟨(R Z2811 u63 63),(R Z7069 u80 80),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u60 Z3058 60) 64),(R Z7399 u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z967 84),Z4175,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1565 29),(R Z5032 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2307 45),(R Z6326 u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3385,Z7547,(R Z299 u72 72)⟩,⟨Z1145,(R Z4627 u103 103),Z1145,Z1145⟩,⟨(R u99 Z1845 99),Z5308,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6638,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z543,Z3620,Z7821,Z543⟩,⟨Z1310,(R (R Z4804 u8 8) u72 72),Z1310,Z1310⟩,⟨(R Z2002 u35 35),(R Z5655 u103 103),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u84 Z2673 84),Z6896,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z682,Z3861,Z682,Z682⟩,⟨(R u60 Z1420 60),(R (R Z4884 u8 8) u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R u64 Z2851 64),Z7107,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 (R u29 Z3115 29) 45),(R Z7442 u80 80),(R u65 Z117 65)⟩,⟨(R u84 Z1027 84),(R Z4338 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u64 Z1626 64),Z5111,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u45 Z2331 45),Z6394,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3462,Z7644,(R u1 Z408 1)⟩,⟨Z1178,Z4715,Z1178,Z1178⟩,⟨Z1861,Z5466,Z1861,Z1861⟩,⟨(R u113 Z2517 113),Z6725,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z564,Z3683,Z564,Z564⟩,⟨Z1348,(R (R Z4822 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2067,(R Z5730 u103 103),Z2067,Z2067⟩,⟨Z2755,Z6951,Z2755,Z2755⟩⟩,⟨⟨Z741,(R (R Z3990 u8 8) u72 72),Z741,Z741⟩,⟨(R u84 Z1456 84),Z4912,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u99 Z2229 99),(R Z6111 u80 80),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2879,Z7180,Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2965,Z7249,(R u1 Z12 1)⟩,⟨Z796,(R (R Z4042 u8 8) u72 72),Z796,Z796⟩,⟨(R u93 Z1496 93),Z4968,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2257,Z6190,Z2257,Z2257⟩⟩,⟨⟨(R Z189 u72 72),(R u64 Z3278 64),(R Z7486 u80 80),(R Z189 u72 72)⟩,⟨(R u93 Z1083 93),Z4471,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1753,Z5209,Z1753,Z1753⟩,⟨(R u45 Z2383 45),Z6494,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z496,Z3539,Z7712,Z496⟩,⟨Z1216,(R (R Z4756 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1951,Z5533,Z1951,Z1951⟩,⟨(R u113 Z2556 113),Z6794,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z585,Z3739,Z585,Z585⟩,⟨Z1383,(R (R Z4847 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2150,(R Z5824 u103 103),Z2150,Z2150⟩,⟨Z2780,Z7011,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3038 127),Z7314,(R u1 Z38 1)⟩,⟨(R Z907 u20 20),Z4138,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1531 93),Z5005,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2289 u124 124),Z6274,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R Z273 u8 8),Z3339,Z7516,(R Z273 u8 8)⟩,⟨Z1125,Z4547,Z1125,Z1125⟩,⟨Z1829,Z5259,Z1829,Z1829⟩,⟨(R u64 Z2452 64),Z6554,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z518,Z3579,Z7749,Z518⟩,⟨(R Z1251 u72 72),(R (R Z4775 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1972,Z5596,Z1972,Z1972⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6843,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3799,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1406,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1406,Z1406⟩,⟨Z2176,Z5990,Z2176,Z2176⟩,⟨(R u127 Z2822 127),(R Z7076 u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u60 Z3062 60),(R Z7411 u80 80),(R u65 Z70 65)⟩,⟨Z988,Z4215,Z988,Z988⟩,⟨(R u93 Z1582 93),Z5047,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2314 109),(R Z6338 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3427,Z7559,(R Z321 u8 8)⟩,⟨Z1149,Z4651,Z1149,Z1149⟩,⟨(R u99 Z1849 99),Z5424,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u49 Z2494 49),Z6658,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z547,Z3639,Z7834,Z547⟩,⟨Z1322,(R (R Z4808 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2032,Z5694,Z2032,Z2032⟩,⟨(R u113 Z2708 113),Z6914,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z695,Z3874,Z695,Z695⟩,⟨(R u60 Z1429 60),(R (R Z4890 u8 8) u72 72),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2212,Z6058,Z2212,Z2212⟩,⟨Z2856,Z7115,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3201,(R Z7451 u80 80),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z1031 84),Z4375,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5136,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2335 45),Z6422,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3467,Z7649,(R u65 Z441 65)⟩,⟨Z1186,(R (R Z4737 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1870,Z5479,Z1870,Z1870⟩,⟨(R u49 Z2523 49),Z6736,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z568,Z3708,Z568,Z568⟩,⟨Z1355,(R (R Z4828 u8 8) u72 72),Z1355,Z1355⟩,⟨(R Z2077 u103 103),Z5741,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2760,Z6966,Z2760,Z2760⟩⟩,⟨⟨Z747,(R (R Z3998 u8 8) u72 72),Z747,Z747⟩,⟨(R u29 Z1470 29),Z4925,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u99 Z2235 99),Z6126,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2889,(R Z7192 u80 80),Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2989,Z7270,(R u65 Z21 65)⟩,⟨(R Z803 u8 8),Z4067,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u29 Z1502 29),Z4980,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2262 60),Z6206,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u65 Z226 65),(R u64 (R u60 Z3282 60) 64),Z7495,(R u65 Z226 65)⟩,⟨Z1098,Z4491,Z1098,Z1098⟩,⟨(R Z1760 u97 97),Z5224,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u45 Z2395 45),Z6506,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z501,Z3547,Z7720,Z501⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R (R Z4760 u8 8) u72 72) u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1957,Z5540,Z1957,Z1957⟩,⟨(R u49 Z2576 49),Z6813,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z593,Z3759,Z593,Z593⟩,⟨Z1389,(R (R Z4852 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2157,Z5907,Z2157,Z2157⟩,⟨Z2784,Z7029,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3044 127),Z7335,(R u1 Z42 1)⟩,⟨(R u84 Z922 84),Z4151,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1535 93),Z5010,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2294 u124 124),(R Z6302 u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z291,Z3353,Z7525,Z291⟩,⟨Z1133,Z4583,Z1133,Z1133⟩,⟨Z1833,Z5266,Z1833,Z1833⟩,⟨Z2457,Z6602,Z2457,Z2457⟩⟩,⟨⟨Z531,Z3591,Z7797,Z531⟩,⟨(R u93 Z1281 93),(R (R Z4779 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z5606,Z1976,Z1976⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6860,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z618,Z3813,Z618,Z618⟩,⟨Z1410,(R (R Z4872 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2180,Z6010,Z2180,Z2180⟩,⟨Z2840,Z7083,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u60 Z3066 60),(R Z7424 u80 80),(R u1 Z89 1)⟩,⟨(R u84 Z1019 84),Z4231,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5063,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2319 109),Z6358,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z343,Z3439,Z7576,Z343⟩,⟨Z1156,Z4666,Z1156,Z1156⟩,⟨(R u99 Z1853 99),Z5438,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2506 113),Z6678,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z556,Z3656,Z7846,Z556⟩,⟨Z1330,(R (R Z4814 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2038,(R Z5717 u103 103),Z2038,Z2038⟩,⟨(R u113 Z2720 113),(R Z6936 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z718 u80 80),Z3879,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u84 Z1441 84),(R (R Z4899 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u99 Z2217 99),Z6078,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u64 Z2860 64),Z7134,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3207 u125 125) u128 128),(R Z7466 u80 80),Z141⟩,⟨(R u84 Z1035 84),Z4407,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5142,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2339 45),Z6438,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z459,Z3491,Z7664,Z459⟩,⟨Z1192,(R (R Z4741 u8 8) u72 72),Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z5510,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2528 49),Z6743,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z573,Z3715,Z573,Z573⟩,⟨Z1359,(R (R Z4832 u8 8) u72 72),Z1359,Z1359⟩,⟨(R (R Z2081 u72 72) u103 103),Z5754,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2768,Z6976,Z2768,Z2768⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4011 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1477 29),(R Z4929 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2244,Z6138,Z2244,Z2244⟩,⟨Z2893,Z7203,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2993 u124 124),Z7285,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4091 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),Z4991,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2272,Z6222,Z2272,Z2272⟩⟩,⟨⟨Z244,Z3318,Z7504,Z244⟩,⟨Z1108,(R Z4523 u103 103),Z1108,Z1108⟩,⟨(R u99 Z1799 99),Z5236,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u109 Z2412 109),Z6537,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z506,Z3566,Z7730,Z506⟩,⟨Z1231,(R (R Z4764 u8 8) u72 72),Z1231,Z1231⟩,⟨Z1963,Z5552,Z1963,Z1963⟩,⟨(R u49 Z2588 49),Z6824,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z600,Z3765,Z600,Z600⟩,⟨Z1394,(R (R Z4857 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2161,Z5958,Z2161,Z2161⟩,⟨Z2791,Z7061,Z2791,Z2791⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z3054 60),Z7374,(R u65 Z62 65)⟩,⟨Z936,Z4162,Z936,Z936⟩,⟨(R u29 Z1554 29),Z5017,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2302 45),(R Z6311 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3372,Z7542,(R Z295 u72 72)⟩,⟨Z1140,Z4599,Z1140,Z1140⟩,⟨Z1837,Z5283,Z1837,Z1837⟩,⟨(R Z2483 u80 80),Z6618,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z537,Z3596,Z7809,Z537⟩,⟨(R u93 Z1293 93),(R (R Z4800 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1998 u35 35),Z5618,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u84 Z2661 84),Z6875,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3823,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1414,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1414,Z1414⟩,⟨Z2185,Z6030,Z2185,Z2185⟩,⟨Z2846,Z7091,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 (R u60 Z3070 60) 64),(R Z7432 u80 80),(R u1 Z100 1)⟩,⟨(R u84 Z1023 84),Z4314,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1606,Z5093,Z1606,Z1606⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3455,Z7612,(R (R Z350 u72 72) u103 103)⟩,⟨Z1167,Z4694,Z1167,Z1167⟩,⟨Z1857,Z5445,Z1857,Z1857⟩,⟨(R u113 Z2511 113),Z6690,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z560,Z3675,Z560,Z560⟩,⟨Z1337,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1337,Z1337⟩,⟨Z2047,Z5723,Z2047,Z2047⟩,⟨Z2748,(R Z6942 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z722,(R (R Z3978 u8 8) u72 72),Z722,Z722⟩,⟨(R u84 Z1447 84),Z4908,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2222,Z6094,Z2222,Z2222⟩,⟨Z2872,Z7153,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7471 u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z1039 84),(R Z4439 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1723,Z5152,Z1723,Z1723⟩,⟨(R u109 Z2359 109),Z6454,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z472,Z3498,Z7670,Z472⟩,⟨Z1197,(R (R Z4745 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1931,Z5514,Z1931,Z1931⟩,⟨(R u49 Z2532 49),Z6756,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z577,Z3721,Z577,Z577⟩,⟨Z1366,(R (R Z4838 u8 8) u72 72),Z1366,Z1366⟩,⟨(R u109 Z2110 109),Z5772,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2772,Z6984,Z2772,Z2772⟩⟩,⟨⟨Z780,(R (R (R Z4018 u8 8) u72 72) u103 103),Z780,Z780⟩,⟨(R u93 Z1485 93),Z4953,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2248 60),Z6154,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u113 Z2928 113),Z7212,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z2958 60),Z7235,(R u1 Z4 1)⟩,⟨Z789,(R (R Z4031 u8 8) u72 72),Z789,Z789⟩,⟨(R u93 Z1491 93),Z4962,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2254 60),Z6178,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u84 Z181 84),(R u64 (R u60 Z3275 60) 64),(R Z7480 u80 80),(R u84 Z181 84)⟩,⟨(R u93 Z1076 93),Z4455,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1749,(R Z5170 u103 103),Z1749,Z1749⟩,⟨(R u109 Z2364 109),Z6478,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z486,Z3506,Z7705,Z486⟩,⟨Z1203,(R (R Z4753 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1945,Z5523,Z1945,Z1945⟩,⟨(R u113 Z2553 113),(R Z6782 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z582,Z3735,Z582,Z582⟩,⟨Z1377,(R (R Z4843 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2136,Z5784,Z2136,Z2136⟩,⟨Z2777,Z6994,Z2777,Z2777⟩⟩⟩,⟨⟨⟨Z35,Z2999,(R Z7305 u80 80),Z35⟩,⟨(R Z904 u20 20),Z4115,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1528 93),Z5002,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2281,Z6254,Z2281,Z2281⟩⟩,⟨⟨(R Z268 u8 8),Z3333,Z7510,(R Z268 u8 8)⟩,⟨Z1119,Z4538,Z1119,Z1119⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5249,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u64 Z2445 64),Z6546,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z511,Z3574,Z7745,Z511⟩,⟨(R u84 Z1240 84),(R (R Z4772 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1969,(R Z5562 u103 103),Z1969,Z1969⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6840,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z611,Z3793,Z611,Z611⟩,⟨Z1402,(R (R Z4863 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨(R Z2812 u63 63),(R Z7070 u80 80),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 (R u60 Z3059 60) 64),(R Z7403 u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z968 84),Z4183,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1567 29),Z5036,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2308 45),(R Z6330 u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z300,Z3410,Z7553,Z300⟩,⟨Z1146,(R Z4631 u103 103),Z1146,Z1146⟩,⟨(R u99 Z1846 99),Z5419,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u49 Z2490 49),Z6642,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z544,Z3632,Z7824,Z544⟩,⟨Z1316,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1316,Z1316⟩,⟨(R Z2003 u35 35),Z5658,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R Z2675 u124 124),Z6907,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z692,Z3866,Z692,Z692⟩,⟨(R u60 Z1423 60),(R (R Z4885 u8 8) u72 72),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2199,Z6050,Z2199,Z2199⟩,⟨Z2852,Z7108,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3158,(R Z7445 u80 80),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1028 84),(R Z4339 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1627,Z5113,Z1627,Z1627⟩,⟨(R u45 Z2332 45),Z6402,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z429,Z3463,Z7645,Z429⟩,⟨Z1180,(R (R Z4733 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1862,Z5469,Z1862,Z1862⟩,⟨(R u113 Z2519 113),Z6726,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z565,Z3684,Z565,Z565⟩,⟨Z1349,(R (R Z4824 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2068,Z5732,Z2068,Z2068⟩,⟨Z2756,Z6953,Z2756,Z2756⟩⟩,⟨⟨Z742,(R (R Z3991 u8 8) u72 72),Z742,Z742⟩,⟨(R Z1462 u124 124),Z4917,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2231,Z6114,Z2231,Z2231⟩,⟨Z2882,Z7183,Z2882,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2978,Z7254,(R u1 Z18 1)⟩,⟨(R Z798 u8 8),(R (R Z4043 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4972,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2258 60),Z6194,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z194,(R u64 Z3279 64),Z7489,Z194⟩,⟨Z1091,Z4474,Z1091,Z1091⟩,⟨Z1755,Z5211,Z1755,Z1755⟩,⟨(R u45 Z2384 45),Z6501,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z497,Z3540,Z7715,Z497⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4757 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1953,Z5535,Z1953,Z1953⟩,⟨(R u113 Z2557 113),Z6798,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z588,Z3741,Z588,Z588⟩,⟨Z1384,(R (R Z4849 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2151,(R Z5833 u103 103),Z2151,Z2151⟩,⟨Z2781,Z7012,Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3041,Z7320,(R u1 Z39 1)⟩,⟨Z908,Z4139,Z908,Z908⟩,⟨(R u93 Z1532 93),Z5006,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2290,Z6278,Z2290,Z2290⟩⟩,⟨⟨Z281,Z3341,Z7520,Z281⟩,⟨Z1127,(R Z4559 u103 103),Z1127,Z1127⟩,⟨Z1830,(R Z5260 u103 103),Z1830,Z1830⟩,⟨Z2453,Z6558,Z2453,Z2453⟩⟩,⟨⟨Z519,Z3582,Z7759,Z519⟩,⟨Z1254,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1254,Z1254⟩,⟨Z1973,Z5599,Z1973,Z1973⟩,⟨(R u113 Z2614 113),Z6856,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z615,Z3800,Z615,Z615⟩,⟨Z1407,(R (R Z4869 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2177,Z5998,Z2177,Z2177⟩,⟨(R u127 Z2828 127),(R Z7077 u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u60 Z3063 60) 64),(R Z7418 u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z1016 84),Z4219,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5052,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2315 109),(R Z6342 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z323 u8 8),Z3432,Z7568,(R Z323 u8 8)⟩,⟨Z1151,Z4654,Z1151,Z1151⟩,⟨(R u99 Z1850 99),Z5431,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u49 Z2495 49),Z6662,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z548,Z3641,Z7835,Z548⟩,⟨Z1323,(R (R Z4809 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2033,Z5708,Z2033,Z2033⟩,⟨(R u113 Z2713 113),Z6929,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z696,Z3875,Z696,Z696⟩,⟨(R u60 Z1432 60),(R (R Z4892 u8 8) u72 72),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2213 u35 35),Z6062,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u64 Z2857 64),Z7116,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3202,(R Z7461 u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z1032 84),Z4379,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5138,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2336 45),Z6426,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3471,Z7650,(R u65 Z446 65)⟩,⟨Z1187,(R (R Z4738 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1871,Z5490,Z1871,Z1871⟩,⟨(R u49 Z2524 49),Z6738,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z569,Z3710,Z569,Z569⟩,⟨Z1356,(R (R Z4829 u8 8) u72 72),Z1356,Z1356⟩,⟨(R (R Z2078 u72 72) u103 103),Z5743,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2762,Z6972,Z2762,Z2762⟩⟩,⟨⟨Z748,(R (R Z4003 u8 8) u72 72),Z748,Z748⟩,⟨(R u29 Z1472 29),Z4926,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2238,Z6127,Z2238,Z2238⟩,⟨(R Z2890 u128 128),(R Z7195 u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2990,Z7275,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4070,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),Z4981,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2264,Z6210,Z2264,Z2264⟩⟩,⟨⟨(R u65 Z227 65),(R u64 (R u60 Z3283 60) 64),Z7496,(R u65 Z227 65)⟩,⟨Z1101,Z4495,Z1101,Z1101⟩,⟨(R Z1761 u97 97),(R Z5227 u103 103),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u45 Z2397 45),Z6510,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z502,Z3550,Z7721,Z502⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4761 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z1960,Z5542,Z1960,Z1960⟩,⟨(R u49 Z2577 49),Z6819,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z594,Z3760,Z594,Z594⟩,⟨Z1390,(R (R Z4853 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2158,Z5931,Z2158,Z2158⟩,⟨Z2785,Z7050,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3045,Z7336,(R u1 Z43 1)⟩,⟨(R u84 Z923 84),Z4155,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1536 93),Z5012,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2297 45),(R Z6307 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z292,Z3355,Z7539,Z292⟩,⟨Z1134,(R Z4590 u103 103),Z1134,Z1134⟩,⟨Z1834,Z5273,Z1834,Z1834⟩,⟨Z2466,Z6606,Z2466,Z2466⟩⟩,⟨⟨Z533,Z3593,Z7798,Z533⟩,⟨(R u93 Z1286 93),(R (R Z4780 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1980,(R Z5609 u103 103),Z1980,Z1980⟩,⟨Z2628,Z6863,Z2628,Z2628⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3816,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,(R (R Z4874 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2182,Z6014,Z2182,Z2182⟩,⟨Z2841,Z7087,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u60 Z3067 60),(R Z7427 u80 80),(R u1 Z90 1)⟩,⟨(R u84 Z1020 84),Z4235,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1593 93),(R Z5065 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2321 109),Z6362,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3451,Z7589,(R Z347 u72 72)⟩,⟨Z1158,Z4667,Z1158,Z1158⟩,⟨(R u99 Z1854 99),Z5439,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2507 113),Z6681,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z557,Z3671,Z557,Z557⟩,⟨Z1333,(R (R Z4815 u8 8) u72 72),Z1333,Z1333⟩,⟨Z2041,Z5718,Z2041,Z2041⟩,⟨(R Z2731 u125 125),(R Z6938 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z719 u80 80),Z3881,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1442,Z4904,Z1442,Z1442⟩,⟨Z2218,Z6082,Z2218,Z2218⟩,⟨Z2867,Z7145,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z3208 u125 125) u128 128),(R Z7468 u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1036 84),Z4415,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5144,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2356 109),Z6442,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z460,Z3493,Z7665,Z460⟩,⟨Z1193,(R (R Z4742 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R Z1920 u97 97) u103 103),Z5511,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2529 49),Z6745,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z574,Z3716,Z574,Z574⟩,⟨Z1360,(R (R Z4833 u8 8) u72 72),Z1360,Z1360⟩,⟨(R Z2082 u72 72),Z5757,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2769,Z6978,Z2769,Z2769⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4013 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1479 29),Z4930,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2245 60),Z6142,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u49 Z2895 49),Z7207,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z2994 u124 124),(R Z7296 u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4094,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),(R Z4994 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2273,(R Z6235 u80 80),Z2273,Z2273⟩⟩,⟨⟨Z247,Z3319,Z7505,Z247⟩,⟨Z1109,Z4527,Z1109,Z1109⟩,⟨(R u99 Z1800 99),(R Z5239 u103 103),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6538,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z507,Z3568,Z7741,Z507⟩,⟨(R u84 Z1232 84),(R (R Z4766 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1965,Z5555,Z1965,Z1965⟩,⟨(R u49 Z2590 49),Z6825,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z601,Z3767,Z601,Z601⟩,⟨Z1395,(R (R Z4859 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2162,Z5962,Z2162,Z2162⟩,⟨Z2797,Z7063,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z3055 60),Z7378,(R u65 Z63 65)⟩,⟨(R Z957 u20 20),Z4163,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1555 29),Z5019,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2303 45),(R Z6318 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3373,Z7543,(R Z296 u72 72)⟩,⟨Z1142,Z4607,Z1142,Z1142⟩,⟨Z1838,(R Z5288 u103 103),Z1838,Z1838⟩,⟨(R (R Z2484 u80 80) u128 128),Z6622,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z539,Z3613,Z7810,Z539⟩,⟨Z1304,(R (R Z4801 u8 8) u72 72),Z1304,Z1304⟩,⟨(R Z1999 u35 35),(R Z5628 u103 103),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2666,Z6876,Z2666,Z2666⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3830,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1416,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1416,Z1416⟩,⟨Z2186,Z6034,Z2186,Z2186⟩,⟨Z2847,Z7095,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 (R u60 Z3071 60) 64),(R Z7434 u80 80),(R u1 Z102 1)⟩,⟨(R u84 Z1024 84),Z4319,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1623,Z5103,Z1623,Z1623⟩,⟨(R (R u109 Z2328 109) u125 125),Z6382,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3456,Z7613,(R (R Z351 u72 72) u103 103)⟩,⟨Z1169,Z4702,Z1169,Z1169⟩,⟨Z1858,Z5455,Z1858,Z1858⟩,⟨(R u113 Z2512 113),Z6694,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z561,Z3679,Z561,Z561⟩,⟨Z1343,(R (R Z4819 u8 8) u72 72),Z1343,Z1343⟩,⟨(R Z2053 u8 8),(R Z5725 u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2749,(R Z6943 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z724,(R (R Z3979 u8 8) u72 72),Z724,Z724⟩,⟨(R u84 Z1450 84),Z4909,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u99 Z2223 99),Z6102,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2873,Z7155,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7472 u80 80),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1040 84),Z4442,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1734,Z5155,Z1734,Z1734⟩,⟨(R u109 Z2360 109),Z6462,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z475,Z3500,Z7678,Z475⟩,⟨Z1198,(R (R Z4746 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1936,Z5517,Z1936,Z1936⟩,⟨(R u113 Z2549 113),Z6757,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z578,Z3722,Z578,Z578⟩,⟨Z1368,(R (R Z4839 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z5775,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2773,Z6985,Z2773,Z2773⟩⟩,⟨⟨Z781,(R (R (R Z4019 u8 8) u72 72) u103 103),Z781,Z781⟩,⟨(R u93 Z1486 93),Z4955,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2249,Z6158,Z2249,Z2249⟩,⟨(R u113 Z2933 113),Z7215,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z2959 60),Z7241,(R u1 Z5 1)⟩,⟨Z790,(R (R Z4034 u8 8) u72 72),Z790,Z790⟩,⟨(R u93 Z1493 93),Z4966,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2255,Z6182,Z2255,Z2255⟩⟩,⟨⟨(R u84 Z183 84),(R u64 (R u60 Z3276 60) 64),(R Z7481 u80 80),(R u84 Z183 84)⟩,⟨(R u93 Z1077 93),Z4462,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1750,Z5179,Z1750,Z1750⟩,⟨(R u109 Z2365 109),Z6482,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z489,Z3527,Z7706,Z489⟩,⟨Z1205,(R (R Z4754 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1946,(R Z5524 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2554 113),(R Z6786 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z583,Z3737,Z583,Z583⟩,⟨Z1380,(R (R Z4844 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2138,Z5807,Z2138,Z2138⟩,⟨Z2778,Z6995,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u60 Z3009 60),Z7308,(R u1 Z36 1)⟩,⟨(R Z905 u20 20),Z4123,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1529 93),Z5003,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2283,Z6262,Z2283,Z2283⟩⟩,⟨⟨(R Z269 u8 8),Z3335,Z7514,(R Z269 u8 8)⟩,⟨Z1120,Z4539,Z1120,Z1120⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z5254,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u64 Z2447 64),Z6547,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z512,Z3575,Z7746,Z512⟩,⟨Z1242,(R (R Z4773 u8 8) u72 72),Z1242,Z1242⟩,⟨Z1970,Z5568,Z1970,Z1970⟩,⟨(R u113 Z2605 113),Z6841,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z612 u80 80),Z3794,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1403,(R (R Z4864 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2173,Z5982,Z2173,Z2173⟩,⟨(R u127 Z2815 127),(R Z7072 u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u60 Z3060 60),(R Z7405 u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z970 84),Z4199,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1580 93),Z5040,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2312 45),(R Z6334 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z314,Z3417,Z7554,Z314⟩,⟨Z1147,(R Z4635 u103 103),Z1147,Z1147⟩,⟨(R u99 Z1847 99),Z5421,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2491 49),Z6647,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z545,Z3633,Z7825,Z545⟩,⟨Z1317,(R (R Z4806 u8 8) u72 72),Z1317,Z1317⟩,⟨Z2030,Z5659,Z2030,Z2030⟩,⟨(R u49 Z2682 49),Z6909,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z693,Z3868,Z693,Z693⟩,⟨Z1425,(R (R Z4887 u8 8) u72 72),Z1425,Z1425⟩,⟨(R Z2210 u35 35),Z6054,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2853,Z7110,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3169 64),(R Z7446 u80 80),(R u65 Z125 65)⟩,⟨(R u84 Z1029 84),Z4354,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1653 u80 80),Z5117,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2333 45),Z6410,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3464,Z7647,(R u65 Z434 65)⟩,⟨Z1181,(R (R Z4734 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1863,Z5474,Z1863,Z1863⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6734,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z566,Z3691,Z566,Z566⟩,⟨Z1353,(R (R Z4826 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2070,Z5734,Z2070,Z2070⟩,⟨Z2757,Z6956,Z2757,Z2757⟩⟩,⟨⟨Z745,(R (R Z3994 u8 8) u72 72),Z745,Z745⟩,⟨(R u29 Z1468 29),Z4919,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u99 Z2232 99),Z6118,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2885,Z7185,Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2979,Z7267,(R u65 Z19 65)⟩,⟨(R Z799 u8 8),Z4050,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1500,Z4975,Z1500,Z1500⟩,⟨(R u60 Z2259 60),Z6195,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u1 Z195 1),(R u64 Z3280 64),Z7493,(R u1 Z195 1)⟩,⟨Z1095,(R Z4483 u103 103),Z1095,Z1095⟩,⟨Z1756,Z5213,Z1756,Z1756⟩,⟨(R u45 Z2386 45),Z6502,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z498,Z3542,Z7716,Z498⟩,⟨(R Z1223 u20 20),(R (R Z4758 u8 8) u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1954,Z5536,Z1954,Z1954⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z590,Z3756,Z590,Z590⟩,⟨Z1385,(R (R Z4850 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2154,Z5858,Z2154,Z2154⟩,⟨Z2782,Z7016,Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3042 127),Z7324,(R u1 Z40 1)⟩,⟨(R u84 Z920 84),Z4147,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1533 93),Z5007,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2291 u124 124),(R Z6294 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z282,Z3351,Z7523,Z282⟩,⟨Z1128,Z4563,Z1128,Z1128⟩,⟨Z1831,Z5262,Z1831,Z1831⟩,⟨(R u64 Z2454 64),Z6562,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z522,Z3585,Z7760,Z522⟩,⟨(R u29 Z1255 29),(R (R Z4777 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,(R Z5600 u103 103),Z1974,Z1974⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6857,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3809,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1408,(R (R Z4870 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2178,Z6002,Z2178,Z2178⟩,⟨(R u127 Z2831 127),(R Z7080 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨Z87,(R u64 (R u60 Z3064 60) 64),(R Z7419 u80 80),Z87⟩,⟨(R u84 Z1017 84),(R Z4223 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1590 93),Z5059,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2317 109),Z6350,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z325 u8 8),Z3433,Z7570,(R Z325 u8 8)⟩,⟨Z1154,Z4655,Z1154,Z1154⟩,⟨(R u99 Z1851 99),Z5434,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u49 Z2497 49),Z6666,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z551,Z3652,Z7840,Z551⟩,⟨Z1327,(R (R Z4811 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2035,(R Z5709 u103 103),Z2035,Z2035⟩,⟨(R u113 Z2714 113),(R Z6932 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z714,Z3876,Z714,Z714⟩,⟨(R Z1434 u20 20),(R (R Z4894 u8 8) u72 72),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2214 u35 35),Z6070,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u64 Z2858 64),Z7129,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z3205 u125 125) u128 128),(R Z7463 u80 80),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u84 Z1033 84),Z4386,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5139,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2337 45),Z6430,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3488,Z7660,(R u65 Z447 65)⟩,⟨Z1190,(R (R Z4739 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u45 Z1873 45),Z5495,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2525 49),Z6741,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z570,Z3712,Z570,Z570⟩,⟨Z1357,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1357,Z1357⟩,⟨(R (R Z2079 u72 72) u103 103),Z5745,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2763,Z6974,Z2763,Z2763⟩⟩,⟨⟨Z750,(R (R Z4006 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1473 29),Z4927,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨(R Z2891 u128 128),(R Z7199 u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2991,Z7280,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4079,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),Z4984,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2269,Z6214,Z2269,Z2269⟩⟩,⟨⟨(R u65 Z232 65),(R u64 Z3284 64),Z7501,(R u65 Z232 65)⟩,⟨Z1106,Z4499,Z1106,Z1106⟩,⟨(R Z1762 u97 97),Z5231,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u109 Z2409 109),Z6514,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z504,Z3563,Z7724,Z504⟩,⟨(R u84 Z1228 84),(R (R Z4762 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1961,(R Z5543 u103 103),Z1961,Z1961⟩,⟨(R u49 Z2579 49),Z6821,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z595,Z3762,Z595,Z595⟩,⟨Z1391,(R (R Z4854 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2159,Z5935,Z2159,Z2159⟩,⟨Z2786,(R Z7053 u80 80),Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3049 u124 124),Z7354,(R u1 Z44 1)⟩,⟨(R u84 Z924 84),(R Z4158 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1552,Z5014,Z1552,Z1552⟩,⟨(R u45 Z2298 45),(R Z6309 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z293,Z3357,Z7540,Z293⟩,⟨Z1137,(R Z4591 u103 103),Z1137,Z1137⟩,⟨Z1835,Z5275,Z1835,Z1835⟩,⟨Z2472,Z6610,Z2472,Z2472⟩⟩,⟨⟨Z534,Z3594,Z7799,Z534⟩,⟨(R u93 Z1287 93),(R (R Z4782 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1985,Z5610,Z1985,Z1985⟩,⟨(R u60 Z2645 60),Z6864,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3818,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1412,Z1412⟩,⟨Z2183,Z6018,Z2183,Z2183⟩,⟨Z2844,Z7088,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u60 Z3068 60),(R Z7428 u80 80),(R u1 Z91 1)⟩,⟨(R u84 Z1021 84),Z4239,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5069,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2322 109),Z6370,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3452,Z7592,(R (R Z348 u72 72) u103 103)⟩,⟨Z1160,Z4679,Z1160,Z1160⟩,⟨Z1855,Z5441,Z1855,Z1855⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z558,Z3672,Z558,Z558⟩,⟨Z1335,(R (R Z4816 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2042,Z5719,Z2042,Z2042⟩,⟨Z2734,(R Z6940 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z3974 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u84 Z1444 84),Z4906,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2219,Z6086,Z2219,Z2219⟩,⟨Z2869,Z7147,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3209 u125 125),(R Z7469 u80 80),(R Z163 u8 8)⟩,⟨(R u84 Z1037 84),Z4427,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5148,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2357 109),Z6450,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z466,Z3495,Z7667,Z466⟩,⟨Z1195,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1195,Z1195⟩,⟨Z1924,Z5512,Z1924,Z1924⟩,⟨(R u49 Z2530 49),(R Z6749 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z575,Z3718,Z575,Z575⟩,⟨Z1362,(R (R Z4834 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2083,(R Z5766 u103 103),Z2083,Z2083⟩,⟨Z2770,Z6979,Z2770,Z2770⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4014 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1483 29),Z4931,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2246,Z6146,Z2246,Z2246⟩,⟨(R u113 Z2921 113),Z7209,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z2995 u124 124),(R Z7297 u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4095,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z4995,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2275,Z6238,Z2275,Z2275⟩⟩,⟨⟨Z256,Z3320,Z7506,Z256⟩,⟨Z1111,Z4531,Z1111,Z1111⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z5243,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u109 Z2421 109),Z6539,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z508,Z3569,Z7742,Z508⟩,⟨(R u84 Z1234 84),(R (R Z4769 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1966,Z5557,Z1966,Z1966⟩,⟨(R Z2600 u35 35),Z6826,(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨Z605,Z3773,Z605,Z605⟩,⟨Z1396,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1396,Z1396⟩,⟨Z2164,Z5966,Z2164,Z2164⟩,⟨(R Z2809 u63 63),Z7064,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z3056 60),Z7389,(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4167,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5021 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2304 45),(R Z6321 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3375,Z7544,(R Z297 u72 72)⟩,⟨Z1143,Z4615,Z1143,Z1143⟩,⟨(R Z1839 u35 35),Z5294,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6630,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z541,Z3614,Z7819,Z541⟩,⟨Z1307,(R (R Z4802 u8 8) u72 72),Z1307,Z1307⟩,⟨(R Z2000 u35 35),Z5648,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u84 Z2667 84),(R Z6886 u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3854,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1417 60),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2187,Z6038,Z2187,Z2187⟩,⟨(R u64 Z2849 64),Z7100,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u60 Z3072 60),(R Z7437 u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),Z4327,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u64 Z1624 64),Z5104,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2329,Z6386,Z2329,Z2329⟩⟩,⟨⟨(R Z352 u103 103),Z3458,Z7624,(R Z352 u103 103)⟩,⟨Z1172,Z4703,Z1172,Z1172⟩,⟨Z1859,Z5460,Z1859,Z1859⟩,⟨(R u113 Z2514 113),Z6719,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z562,Z3680,Z562,Z562⟩,⟨Z1345,(R (R Z4820 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2055 u8 8),(R Z5726 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2750,(R Z6944 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z729,(R (R Z3982 u8 8) u72 72),Z729,Z729⟩,⟨Z1451,Z4910,Z1451,Z1451⟩,⟨(R u99 Z2224 99),Z6106,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2876,Z7165,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7475 u80 80),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1041 84),Z4443,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1735,(R Z5157 u103 103),Z1735,Z1735⟩,⟨(R u109 Z2361 109),Z6466,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z478,Z3501,Z7680,Z478⟩,⟨Z1199,(R (R Z4747 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1937,Z5519,Z1937,Z1937⟩,⟨(R u113 Z2550 113),Z6759,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z579,Z3724,Z579,Z579⟩,⟨Z1369,(R (R Z4840 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z5777,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2774,Z6986,Z2774,Z2774⟩⟩,⟨⟨Z783,(R (R Z4023 u8 8) u72 72),Z783,Z783⟩,⟨(R u93 Z1487 93),Z4956,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2250 60),Z6162,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u113 Z2934 113),Z7219,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u60 Z2962 60),Z7245,(R u1 Z8 1)⟩,⟨Z793,(R (R Z4035 u8 8) u72 72),Z793,Z793⟩,⟨(R u93 Z1494 93),Z4967,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2256 60),Z6186,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u84 Z187 84),(R u64 (R u60 Z3277 60) 64),(R Z7484 u80 80),(R u84 Z187 84)⟩,⟨(R u93 Z1082 93),Z4463,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1751,Z5188,Z1751,Z1751⟩,⟨Z2382,Z6486,Z2382,Z2382⟩⟩,⟨⟨Z491,Z3531,Z7707,Z491⟩,⟨Z1210,(R (R Z4755 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1948,Z5525,Z1948,Z1948⟩,⟨(R u113 Z2555 113),(R Z6791 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z584,Z3738,Z584,Z584⟩,⟨Z1381,(R (R Z4845 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2145,Z5812,Z2145,Z2145⟩,⟨Z2779,Z7010,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3037 127),Z7312,(R u1 Z37 1)⟩,⟨(R Z906 u20 20),Z4134,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1530 93),(R Z5004 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2286,Z6270,Z2286,Z2286⟩⟩,⟨⟨(R Z270 u8 8),Z3337,Z7515,(R Z270 u8 8)⟩,⟨Z1122,Z4546,Z1122,Z1122⟩,⟨Z1818,Z5258,Z1818,Z1818⟩,⟨(R u64 Z2449 64),Z6550,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z513,Z3578,Z7748,Z513⟩,⟨(R u84 Z1245 84),(R (R Z4774 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1971,Z5587,Z1971,Z1971⟩,⟨(R u113 Z2612 113),Z6842,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3795,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1404,(R (R Z4866 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2175,Z5986,Z2175,Z2175⟩,⟨(R u127 Z2818 127),(R Z7075 u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u60 Z3061 60),(R Z7409 u80 80),(R u65 Z69 65)⟩,⟨Z979,Z4211,Z979,Z979⟩,⟨(R u93 Z1581 93),Z5043,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2313 109),(R Z6337 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z320,Z3422,Z7555,Z320⟩,⟨Z1148,(R Z4643 u103 103),Z1148,Z1148⟩,⟨(R u99 Z1848 99),Z5422,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2493 49),Z6654,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z546,Z3635,Z7830,Z546⟩,⟨Z1321,(R (R Z4807 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2031,(R Z5683 u103 103),Z2031,Z2031⟩,⟨Z2705,Z6912,Z2705,Z2705⟩⟩,⟨⟨Z694,Z3873,Z694,Z694⟩,⟨(R u60 Z1426 60),(R (R Z4889 u8 8) u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2211 u35 35),Z6055,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u64 Z2855 64),Z7111,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3183,(R Z7448 u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z1030 84),Z4355,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1654 u128 128),Z5127,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2334 45),Z6418,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3465,Z7648,(R u65 Z440 65)⟩,⟨Z1184,(R (R Z4736 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1864,Z5476,Z1864,Z1864⟩,⟨Z2522,Z6735,Z2522,Z2522⟩⟩,⟨⟨Z567,Z3707,Z567,Z567⟩,⟨Z1354,(R (R Z4827 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2073,Z5739,Z2073,Z2073⟩,⟨Z2758,Z6959,Z2758,Z2758⟩⟩,⟨⟨Z746,(R (R Z3995 u8 8) u72 72),Z746,Z746⟩,⟨(R u29 Z1469 29),Z4922,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u99 Z2233 99),Z6122,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z2887 u128 128),(R Z7191 u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2982,Z7269,(R u65 Z20 65)⟩,⟨(R Z802 u8 8),Z4055,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u29 Z1501 29),Z4979,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2261 60),Z6202,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u65 Z221 65),(R u64 (R u60 Z3281 60) 64),Z7494,(R u65 Z221 65)⟩,⟨Z1096,Z4487,Z1096,Z1096⟩,⟨(R Z1759 u97 97),Z5222,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u45 Z2393 45),Z6503,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z500,Z3545,Z7718,Z500⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4759 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1956,Z5538,Z1956,Z1956⟩,⟨Z2575,Z6806,Z2575,Z2575⟩⟩,⟨⟨Z591,Z3758,Z591,Z591⟩,⟨Z1386,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1386,Z1386⟩,⟨Z2156,Z5864,Z2156,Z2156⟩,⟨Z2783,Z7022,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3043 127),Z7327,(R u1 Z41 1)⟩,⟨(R u84 Z921 84),Z4150,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1534 93),Z5008,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2292 u124 124),(R Z6298 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z290,Z3352,Z7524,Z290⟩,⟨Z1131,Z4567,Z1131,Z1131⟩,⟨Z1832,Z5264,Z1832,Z1832⟩,⟨(R u64 Z2455 64),Z6563,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z524,Z3589,Z7761,Z524⟩,⟨(R u29 Z1260 29),(R (R Z4778 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1975,Z5604,Z1975,Z1975⟩,⟨(R u113 Z2616 113),Z6858,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3811,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1409,(R (R Z4871 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2179,Z6006,Z2179,Z2179⟩,⟨(R Z2836 u103 103),Z7082,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u60 Z3065 60) 64),(R Z7421 u80 80),Z88⟩,⟨(R u84 Z1018 84),Z4227,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1591 93),Z5062,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2318 109),Z6354,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z340,Z3434,Z7575,Z340⟩,⟨Z1155,Z4659,Z1155,Z1155⟩,⟨(R u99 Z1852 99),Z5436,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u49 Z2505 49),Z6674,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z554,Z3654,Z7844,Z554⟩,⟨Z1328,(R (R Z4813 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2036,Z5713,Z2036,Z2036⟩,⟨(R u113 Z2719 113),(R Z6934 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z715,Z3878,Z715,Z715⟩,⟨Z1440,(R (R Z4896 u8 8) u72 72),Z1440,Z1440⟩,⟨(R Z2215 u35 35),Z6074,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2859,Z7130,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z3206 u125 125) u128 128),(R Z7465 u80 80),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1034 84),Z4395,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5140 u103 103),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2338 45),Z6434,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z455,Z3489,Z7662,Z455⟩,⟨Z1191,(R (R Z4740 u8 8) u72 72),Z1191,Z1191⟩,⟨(R u109 Z1905 109),Z5504,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2526 49),Z6742,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z572,Z3713,Z572,Z572⟩,⟨Z1358,(R (R Z4831 u8 8) u72 72),Z1358,Z1358⟩,⟨(R (R Z2080 u72 72) u103 103),Z5748,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2764,Z6975,Z2764,Z2764⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4007 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1476 29),Z4928,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2243,Z6131,Z2243,Z2243⟩,⟨(R Z2892 u128 128),(R Z7200 u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2992,Z7284,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4082,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z4989,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2270,Z6218,Z2270,Z2270⟩⟩,⟨⟨(R u65 Z233 65),Z3317,Z7502,(R u65 Z233 65)⟩,⟨Z1107,Z4519,Z1107,Z1107⟩,⟨(R Z1763 u97 97),Z5233,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6518,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z505,Z3564,Z7725,Z505⟩,⟨Z1229,(R (R Z4763 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1962,Z5549,Z1962,Z1962⟩,⟨(R u49 Z2586 49),Z6822,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,⟨Z1393,(R (R Z4855 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2160,Z5954,Z2160,Z2160⟩,⟨Z2787,Z7055,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u60 Z3053 60) 64),Z7372,(R u1 Z45 1)⟩,⟨Z934,(R Z4159 u103 103),Z934,Z934⟩,⟨Z1553,Z5016,Z1553,Z1553⟩,⟨(R u45 Z2300 45),(R Z6310 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3359,Z7541,(R Z294 u72 72)⟩,⟨Z1139,Z4595,Z1139,Z1139⟩,⟨Z1836,Z5281,Z1836,Z1836⟩,⟨(R Z2482 u128 128),Z6614,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z536,Z3595,Z7800,Z536⟩,⟨(R u93 Z1292 93),(R (R Z4799 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,Z5615,Z1987,Z1987⟩,⟨(R Z2651 u20 20),Z6874,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3821,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1413,Z1413⟩,⟨Z2184,Z6022,Z2184,Z2184⟩,⟨(R u64 Z2845 64),Z7089,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 (R u60 Z3069 60) 64),(R Z7430 u80 80),(R u1 Z99 1)⟩,⟨(R u84 Z1022 84),Z4247,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5071,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2324 109),Z6374,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3454,Z7605,(R (R Z349 u72 72) u103 103)⟩,⟨Z1165,Z4687,Z1165,Z1165⟩,⟨Z1856,Z5443,Z1856,Z1856⟩,⟨(R u113 Z2510 113),Z6683,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z559,Z3674,Z559,Z559⟩,⟨Z1336,(R (R Z4817 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2044,Z5721,Z2044,Z2044⟩,⟨Z2738,(R Z6941 u80 80),Z2738,Z2738⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z3975 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1445,Z4907,Z1445,Z1445⟩,⟨(R u99 Z2220 99),Z6090,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2870,Z7152,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R u127 Z3254 127),(R Z7470 u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1038 84),Z4435,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1712,Z5150,Z1712,Z1712⟩,⟨(R u109 Z2358 109),Z6451,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z471,Z3496,Z7668,Z471⟩,⟨Z1196,(R (R Z4744 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1925,(R Z5513 u103 103),Z1925,Z1925⟩,⟨(R u49 Z2531 49),Z6753,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z576,Z3719,Z576,Z576⟩,⟨Z1363,(R (R Z4836 u8 8) u72 72),Z1363,Z1363⟩,⟨(R u45 Z2084 45),Z5770,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2771,Z6982,Z2771,Z2771⟩⟩,⟨⟨Z778,(R (R Z4015 u8 8) u72 72),Z778,Z778⟩,⟨(R u93 Z1484 93),Z4933,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2247,Z6150,Z2247,Z2247⟩,⟨(R u113 Z2927 113),Z7210,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2996 u124 124),(R Z7299 u80 80),(R u65 Z31 65)⟩,⟨Z883,Z4099,Z883,Z883⟩,⟨(R u29 Z1510 29),Z4997,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2277,Z6242,Z2277,Z2277⟩⟩,⟨⟨Z257,Z3321,Z7508,Z257⟩,⟨Z1112,Z4534,Z1112,Z1112⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z5245,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6542,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z509,Z3570,Z7743,Z509⟩,⟨Z1236,(R (R Z4770 u8 8) u72 72),Z1236,Z1236⟩,⟨Z1967,(R Z5559 u103 103),Z1967,Z1967⟩,⟨(R u113 Z2602 113),Z6827,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z606,Z3774,Z606,Z606⟩,⟨Z1400,(R (R Z4861 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2166,(R Z5970 u80 80),Z2166,Z2166⟩,⟨Z2810,(R Z7068 u80 80),Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u60 Z3057 60) 64),Z7390,(R u65 Z65 65)⟩,⟨(R Z960 u20 20),Z4171,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1564 29),Z5025,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2306 45),(R Z6322 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z298,Z3382,Z7546,Z298⟩,⟨Z1144,(R Z4623 u103 103),Z1144,Z1144⟩,⟨(R Z1840 u35 35),Z5299,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6634,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z542,Z3615,Z7820,Z542⟩,⟨Z1309,(R (R Z4803 u8 8) u72 72),Z1309,Z1309⟩,⟨Z2001,Z5654,Z2001,Z2001⟩,⟨(R u84 Z2670 84),Z6889,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z671,Z3860,Z671,Z671⟩,⟨Z1419,(R (R Z4883 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2188,(R Z6042 u80 80),Z2188,Z2188⟩,⟨Z2850,Z7102,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u60 Z3076 60),(R Z7441 u80 80),(R u65 Z116 65)⟩,⟨(R u84 Z1026 84),Z4334,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u64 Z1625 64),Z5106,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u45 Z2330 45),Z6390,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z406,Z3460,Z7625,Z406⟩,⟨Z1177,Z4714,Z1177,Z1177⟩,⟨Z1860,Z5464,Z1860,Z1860⟩,⟨(R u113 Z2515 113),Z6724,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z563,Z3682,Z563,Z563⟩,⟨Z1347,(R (R Z4821 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2056 u8 8),(R Z5728 u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2754,Z6947,Z2754,Z2754⟩⟩,⟨⟨Z733,(R (R Z3983 u8 8) u72 72),Z733,Z733⟩,⟨(R u84 Z1453 84),Z4911,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2225,(R Z6110 u80 80),Z2225,Z2225⟩,⟨Z2878,Z7168,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7476 u80 80),(R u84 Z175 84)⟩,⟨(R u29 Z1044 29),Z4447,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,Z5158,Z1736,Z1736⟩,⟨(R u109 Z2362 109),Z6470,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z481,Z3503,Z7689,Z481⟩,⟨Z1200,(R (R Z4749 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1940,Z5521,Z1940,Z1940⟩,⟨(R u113 Z2551 113),Z6761,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z580,Z3729,Z580,Z580⟩,⟨Z1370,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z5779,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2775,Z6987,Z2775,Z2775⟩⟩,⟨⟨Z784,(R (R Z4027 u8 8) u72 72),Z784,Z784⟩,⟨(R u93 Z1489 93),Z4957,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2251,Z6170,Z2251,Z2251⟩,⟨(R Z2942 u125 125),Z7222,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38834 ok38834)
