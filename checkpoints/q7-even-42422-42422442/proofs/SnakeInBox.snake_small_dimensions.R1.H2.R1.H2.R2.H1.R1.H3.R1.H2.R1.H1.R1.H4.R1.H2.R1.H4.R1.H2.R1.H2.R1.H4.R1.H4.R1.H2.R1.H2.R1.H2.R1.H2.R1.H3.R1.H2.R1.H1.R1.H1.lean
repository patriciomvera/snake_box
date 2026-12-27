import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s33457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 8707754992490189996044) (lf 57349)) (node (lf 7895918115861830975622) (lf 12885450816) (lf 1108016366055440492) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 12080021544) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622493385) (lf 134150821675028) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 13356032135) (lf 3440987) (lf 882786896194338836) (lf 13356032135)) (node (lf 18144022470681) (lf 819734300642836496) (lf 18144022470681) (lf 18144022470681)) (node (lf 12685058205) (lf 112161863598126) (lf 12685058205) (lf 12685058205)) (node (lf 53332689952801) (lf 138005085208614) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046286980775231620) (lf 734173610880778264) (lf 1062946276330831904) (lf 7527046286980775231620)) (node (lf 3154485291) (lf 100065759117336) (lf 3154485291) (lf 3154485291)) (node (lf 15503777927) (lf 918844283468480584) (lf 15503777927) (lf 15503777927)) (node (lf 9224444023324234301610) (lf 16510050384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 10603749406) (lf 134151425097764) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 123155772080156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395921) (lf 135250333204488) (lf 53331750395921) (lf 53331750395921)) (node (lf 1024097) (lf 1098975075228844040) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1204363) (lf 3359031) (lf 6493992582353198022670) (lf 1204363)) (node (lf 101715094462613) (lf 13690830915) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 112158508154920) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 138000520839200) (lf 1827037) (lf 1827037))) (node (node (lf 110510650499207) (lf 3309933) (lf 135249996808214) (lf 110510650499207)) (node (lf 35736342700049) (lf 9371756716550672252944) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819292319) (lf 109963242962996) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 138005085290544) (lf 1876131) (lf 1876131))) (node (node (lf 96217938927759) (lf 918817891968114712) (lf 108857020432416) (lf 96217938927759)) (node (lf 90673421238059478307651620) (lf 711654505716105244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 963882478765523020) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718443) (lf 135255903395950) (lf 17114718443) (lf 17114718443))) (node (node (lf 83417800140907063963435012) (lf 117658683621416) (lf 1108015261846175782) (lf 83417800140907063963435012)) (node (lf 11215908654132681310224) (lf 7527046288075924013086) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544200348022960848916) (lf 891797947766325260) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3383707) (lf 134149546049544) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 6051207677487115059220) (lf 4630814725)) (node (lf 1286299) (lf 123156242071648) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 98967589650476) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 16846340128) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624270987) (lf 3506557) (lf 1107982275423109142) (lf 13624270987)) (node (lf 88255274414891845003001860) (lf 1008885489690476560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115490054320) (lf 7822284278442500816950) (lf 106115490054320) (lf 106115490054320)) (node (lf 7315693605) (lf 1130512371275055172) (lf 7315693605) (lf 7315693605))) (node (node (lf 18143082831881) (lf 783715955829489692) (lf 972868789983297572) (lf 18143082831881)) (node (lf 8707709976289488486564) (lf 1008892084880736284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551710789) (lf 139653010145376) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204310421719) (lf 666607513789169672) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7822230220957885309074) (lf 11543273516) (lf 891820490707484740) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 105563719991326) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 85221680873486) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3457297) (lf 1107967981100646412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3178833) (lf 828752501322055700) (lf 4764803079)) (node (lf 990895282651873420) (lf 5829873768000938803216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056347) (lf 123156845821996) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 792724804284579878) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093899) (lf 878297594512916496) (lf 882795691481792544) (lf 112710479093899)) (node (lf 819750800901554310) (lf 783709901133512728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840344261) (lf 109964048269376) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 118760544624710) (lf 16577847527) (lf 16577847527))) (node (node (lf 82208726765350394861289480) (lf 1144000075715338268) (lf 118759605174308) (lf 82208726765350394861289480)) (node (lf 91277957943850287122137102) (lf 8264961085922410414108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062962225558880396) (lf 101165472743432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056435) (lf 74772159660040) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301523) (lf 12080930868) (lf 1062957271447371844) (lf 87421443301523)) (node (lf 134702591025301) (lf 139648580960286) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 1130534357884059662) (lf 119311441649815) (lf 119311441649815)) (node (lf 3359007) (lf 738667310071709708) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548871) (lf 3359023) (lf 1062968268711362572) (lf 548871)) (node (lf 7896026205551422750854) (lf 1144019866924638272) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505339063) (lf 12214255656) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008925627905638600) (lf 747682760361295894) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 22541129293829) (lf 3408225) (lf 1062930883168305172) (lf 22541129293829)) (node (lf 18144022437905) (lf 963849490866176016) (lf 18144022437905) (lf 18144022437905)) (node (lf 4362592303) (lf 123156980039726) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 138001058758704) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 25839664226311) (lf 83567380332568) (lf 107764488110112) (lf 25839664226311)) (node (lf 11745452171) (lf 7896107267041817853976) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 9371900862525073948744) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429720636300764741676) (lf 138004682965102) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161191059) (lf 94568939094056) (lf 1108015261711958052) (lf 14161191059)) (node (lf 26941189365801) (lf 139648446742556) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513254010118275088) (lf 698140415009931276) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3162371) (lf 118759604944904) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3506487) (lf 738668409583337486) (lf 1597587)) (node (lf 119309428007063) (lf 963886874261880899) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532897460) (lf 14362001448) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 138001863180320) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370117) (lf 3285391) (lf 7231862349700968775702) (lf 110511187370117)) (node (lf 87046200935750735069642768) (lf 105562780467216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 17114325151) (lf 112162266251316) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 138001864130628) (lf 1892515) (lf 1892515))) (node (node (lf 10671480971) (lf 1008895936929988632) (lf 16509435936) (lf 10671480971)) (node (lf 130304007577771) (lf 7526983236581629083676) (lf 130304007577771) (lf 130304007577771)) (node (lf 972888033719779464) (lf 13691224140) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1144045712696983726) (lf 6124949611188743929864) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108257235091) (lf 10939760680) (lf 7305793455477668479024) (lf 117108257235091)) (node (lf 106114751783057) (lf 95668115193886) (lf 106114751783057) (lf 106114751783057)) (node (lf 1531274456545656852) (lf 118757658820620) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3260681) (lf 1099008060578168840) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 1107967981637517332) (lf 13221568645)) (node (lf 1286173) (lf 17046986878) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 8265006130714777223212) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 1130500274499485732) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143932939) (lf 3408255) (lf 7305793441184017317910) (lf 42333143932939)) (node (lf 1026919682631049378) (lf 5829873772398985314328) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 109963377180726) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 138003206406212) (lf 15906676901) (lf 15906676901))) (node (node (lf 44532435656719) (lf 878307490923020316) (lf 828759099465662500) (lf 44532435656719)) (node (lf 8707709976289488437388) (lf 7084324429206577840156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 129752774959212) (lf 59928820162629) (lf 59928820162629)) (node (lf 140204310192311) (lf 8707529810309797806088) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 1144008874291871788) (lf 108863999836230) (lf 1237015)) (node (lf 29140480991253) (lf 900806795214782494) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834291348) (lf 1130494775464869902) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162391) (lf 101164465258508) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3375445) (lf 972867689397911572) (lf 2617434119)) (node (lf 34636831121423) (lf 7084252365015470014480) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362575917) (lf 139649520484396) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 882796796832153638) (lf 8523603999) (lf 8523603999))) (node (node (lf 112709673787525) (lf 918813493921603600) (lf 1062939679260966944) (lf 112709673787525)) (node (lf 8486322024707295297670) (lf 918817891967893528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 112163071557696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 1071965573368102982) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849055752) (lf 783715955963707422) (lf 7305793448880598712356) (lf 82209907429036952849055752)) (node (lf 131403519221931) (lf 105563585773596) (lf 131403519221931) (lf 131403519221931)) (node (lf 13624729743) (lf 891797947497889800) (lf 13624729743) (lf 13624729743)) (node (lf 14093884496544365527102) (lf 135249057284104) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100615985504407) (lf 1144013272338382900) (lf 1108015263859441732) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 900814488306286632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 738675560972320788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490079) (lf 828759097855049740) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1107967981234864142) (lf 1138821)) (node (lf 18143619768329) (lf 954873077803057219) (lf 18143619768329) (lf 18143619768329)) (node (lf 135801968418967) (lf 12885426216) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008925627771322520) (lf 85222218137622) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 40134926082057) (lf 3309923) (lf 1108015260638216212) (lf 40134926082057)) (node (lf 53328528793617) (lf 7084324422609508073488) (lf 53328528793617) (lf 53328528793617)) (node (lf 4228243487) (lf 139649654702126) (lf 4228243487) (lf 4228243487)) (node (lf 15101296856) (lf 1130512369932877872) (lf 15101296856) (lf 15101296856))) (node (node (lf 9961376916589078724614) (lf 783709902542848024) (lf 129754720993312) (lf 9961376916589078724614)) (node (lf 59926403964965) (lf 112160387203096) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453641) (lf 1008916276016054344) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307833233580) (lf 1130534364192292972) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1220629) (lf 100066497314856) (lf 1098975077242109990) (lf 1220629)) (node (lf 35737416622097) (lf 864777994169024542) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430150867) (lf 747682759690207244) (lf 14430150867) (lf 14430150867)) (node (lf 3227907) (lf 8707745983091911983112) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 6494001589552452780046) (lf 1409359877)) (node (lf 119309428007049) (lf 1144030862041055299) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532881048) (lf 1144037459110920232) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826971) (lf 14496784416) (lf 1826971) (lf 1826971))) (node (node (lf 900799099506311300) (lf 3449251) (lf 8707601875600417259542) (lf 900799099506311300)) (node (lf 1368227) (lf 109960827043856) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779502624) (lf 9371900851529957670964) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1990851) (lf 16845832272) (lf 1990851) (lf 1990851))) (node (node (lf 11745222791) (lf 83571205759000) (lf 135255768793120) (lf 11745222791)) (node (lf 97318390243469) (lf 711654511353249820) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1008922873085821012) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 630578719991365640) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339658901) (lf 819749701120606252) (lf 891809488611885104) (lf 99516339658901)) (node (lf 97318457409680) (lf 810734802667208734) (lf 97318457409680) (lf 97318457409680)) (node (lf 134704470319253) (lf 1071941932861472780) (lf 134704470319253) (lf 134704470319253)) (node (lf 3195149) (lf 6051171644292049518604) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 882786895388737556) (lf 11074183301)) (node (lf 85837127663781805736280084) (lf 5756068777307456864272) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564843) (lf 109962706092076) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217805837) (lf 878287698908119056) (lf 1107994370051194902) (lf 42334217805837)) (node (lf 1368103) (lf 7895909108658213191704) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 8265096208204882935862) (lf 1728707) (lf 1728707)) (node (lf 1099008066820014244) (lf 1130534361507938372) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 44531361882121) (lf 954852741669879836) (lf 972874287541518372) (lf 44531361882121)) (node (lf 61026184060943) (lf 8264925057125391384604) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 698140414741495816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1112522164304265398) (lf 1098960781577469960) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836387863) (lf 963865988708352046) (lf 134156257788012) (lf 47830836387863)) (node (lf 1387141674136010772) (lf 8265096195010743402526) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1540282755446358038) (lf 1130511268139532302) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3424537) (lf 1062926485121400844) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3539285) (lf 7231916391796985692180) (lf 10134560903)) (node (lf 86441664369572614550798350) (lf 6346391609265000529936) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107765) (lf 7084369475098456277038) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 91269867634726) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049477) (lf 10939924496) (lf 792724797103849504) (lf 95118293049477)) (node (lf 26940786663433) (lf 7379472332187444281368) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 117660629778496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843817) (lf 135253219041350) (lf 843817) (lf 843817))) (node (node (lf 97316510998665) (lf 864777994370547742) (lf 891802891542118436) (lf 97316510998665)) (node (lf 131403519221903) (lf 7822338307344378200092) (lf 131403519221903) (lf 131403519221903)) (node (lf 130856783528134) (lf 118757658787848) (lf 130856783528134) (lf 130856783528134)) (node (lf 1148555359906676926) (lf 1098968478158979080) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 118209782161559) (lf 12215148598) (lf 135253218426950) (lf 118209782161559)) (node (lf 1499191) (lf 864786790262095912) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 882790749048438804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195173) (lf 1098975075497279500) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 78070694543374) (lf 1138823)) (node (lf 1261021641035644936) (lf 109959484866627) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 954873077803057192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 90170355646496) (lf 778315) (lf 778315))) (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 101165136347158) (lf 79791760605869319544422404)) (node (lf 53328528777241) (lf 95667175669776) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 9371765743541136310324) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1062946279485440048) (lf 1892581) (lf 1892581))) (node (node (lf 9731956875) (lf 864780748853870616) (lf 107757508788256) (lf 9731956875)) (node (lf 33538124849165) (lf 1008889887736987672) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899512329) (lf 1144024264971616328) (lf 4899512329) (lf 4899512329)) (node (lf 130307430383788) (lf 135255769178220) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 29139004497941) (lf 109955995164712) (lf 1062950678270148646) (lf 29139004497941)) (node (lf 35737416572945) (lf 1008893184392364062) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929188018558074372242) (lf 101165472776204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3449251) (lf 8707754990291166740488) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 7305793436785970806798) (lf 2483134469)) (node (lf 1269787) (lf 1144031961552699459) (lf 1269787) (lf 1269787)) (node (lf 1007677) (lf 7084333445201925619756) (lf 1007677) (lf 1007677)) (node (lf 2056395) (lf 138004682096672) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3391869) (lf 7305658333195195957270) (lf 1006739467)) (node (lf 29140078370853) (lf 8265096187314162008080) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194305118384) (lf 9371954894725486215220) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 893029) (lf 130854233006190) (lf 893029) (lf 893029))) (node (node (lf 9346855575561) (lf 89620666974236) (lf 828753601907441700) (lf 9346855575561)) (node (lf 103915460010125) (lf 864776894657396764) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 123159664394326) (lf 1663115) (lf 1663115)) (node (lf 134706416615604) (lf 639585916024897544) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516339626117) (lf 954857684640227372) (lf 1099008063262523440) (lf 99516339626117)) (node (lf 3691421747) (lf 100066161770526) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 135250333237260) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244303) (lf 6051198665889813790732) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3375437) (lf 134150350962708) (lf 1105927)) (node (lf 121506572181645) (lf 7084234350616960499728) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466523) (lf 116559775957036) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 1062939682415673380) (lf 14832803997) (lf 14832803997))) (node (node (lf 86321394720907) (lf 107212047712272) (lf 135256306008086) (lf 86321394720907)) (node (lf 88859811084653856798556166) (lf 7084261376612771282968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843815) (lf 135253084823620) (lf 843815) (lf 843815))) (node (node (lf 26940249612297) (lf 10940022812) (lf 1107982276362633252) (lf 26940249612297)) (node (lf 91276186993368266130636814) (lf 98966515908636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 747682759421771784) (lf 121509793800333) (lf 121509793800333)) (node (lf 1040507) (lf 792708304429383688) (lf 1040507) (lf 1040507))) (node (node (lf 84022336846697872777953286) (lf 819754099167117364) (lf 8707755023276515573828) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 123155906297886) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415315) (lf 118757658837006) (lf 135804250415315) (lf 135804250415315)) (node (lf 3440925) (lf 6493992581253686394892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 101165002522644) (lf 11208351879)) (node (lf 999886538786652302) (lf 8264852992934283558928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559221) (lf 105564793733166) (lf 12953559221) (lf 12953559221)) (node (lf 2089183) (lf 1130533259983028262) (lf 2089183) (lf 2089183))) (node (node (lf 6346382602072256233604) (lf 1143993478645571600) (lf 135251070599200) (lf 6346382602072256233604)) (node (lf 3288670245) (lf 95667712540696) (lf 3288670245) (lf 3288670245)) (node (lf 14430052551) (lf 139650862661696) (lf 14430052551) (lf 14430052551)) (node (lf 7449976939) (lf 138004547862608) (lf 7449976939) (lf 7449976939))) (node (node (lf 96766755192972) (lf 918821190502998046) (lf 1107994370990719012) (lf 96766755192972)) (node (lf 131404458746023) (lf 116558702215196) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783495310) (lf 1071941932593037320) (lf 130856783495310) (lf 130856783495310)) (node (lf 8523849793) (lf 1098969577670623240) (lf 8523849793) (lf 8523849793))) (node (node (lf 100615985488007) (lf 954868679756505152) (lf 129756868477008) (lf 100615985488007)) (node (lf 1396149973036711958) (lf 11677319208) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 119311441764505) (lf 118757658886164) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162407) (lf 7305793435686459179020) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3375405) (lf 1062926485121794060) (lf 90117)) (node (lf 7896026205551489900690) (lf 13087801408) (lf 135256306712684) (lf 7896026205551489900690)) (node (lf 135802102669491) (lf 900819985864507432) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622493337) (lf 138005085061140) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7305658333200028598407) (lf 3539291) (lf 1098986071150592020) (lf 7305658333200028598407)) (node (lf 18144022470673) (lf 864770297587630096) (lf 18144022470673) (lf 18144022470673)) (node (lf 12684992669) (lf 8265096203806836424750) (lf 12684992669) (lf 12684992669)) (node (lf 6510321745) (lf 135251071557670) (lf 6510321745) (lf 6510321745))) (node (node (lf 7527046286980976582788) (lf 711652308504789016) (lf 1071953475719790624) (lf 7527046286980976582788)) (node (lf 11745468587) (lf 8265006119719660945432) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044231) (lf 9371864833728054919240) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 16846340176) (lf 1941613) (lf 1941613))) (node (node (lf 82814444134824463330082835) (lf 13087522846) (lf 135250936725540) (lf 82814444134824463330082835)) (node (lf 8781505959783715651726) (lf 1008892086760243228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750363153) (lf 138005219180552) (lf 53331750363153) (lf 53331750363153)) (node (lf 1024065) (lf 882806691161735176) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1335435) (lf 3408183) (lf 828752500919402510) (lf 1335435)) (node (lf 119307280507029) (lf 13691805772) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974297) (lf 1144026463994478632) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 12349300768) (lf 1810643) (lf 1810643))) (node (node (lf 110511187370119) (lf 3162479) (lf 6125057705276382412822) (lf 110511187370119)) (node (lf 53328528744465) (lf 8264961079325340647440) (lf 53328528744465) (lf 53328528744465)) (node (lf 17114325175) (lf 900818889842688052) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 135251742646320) (lf 1925351) (lf 1925351))) (node (node (lf 10671497359) (lf 918841536568459288) (lf 135253218344992) (lf 10671497359)) (node (lf 90673421238059478307651596) (lf 6346391615862070296604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125705) (lf 123158993305676) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718439) (lf 138005220016238) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840614172431630340) (lf 123156241842216) (lf 882806693846089776) (lf 83418980840614172431630340)) (node (lf 11215908654132547092496) (lf 94568603549726) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1531274456545771540) (lf 1130512367516958732) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3178761) (lf 135249057677320) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 828744804740546580) (lf 9463472261)) (node (lf 1302683) (lf 1335420) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 100067101294636) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 747687708499165220) (lf 6510321693) (lf 6510321693))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 101165136740374) (lf 7453250302387237781643)) (node (lf 99517413499013) (lf 9371954874934276915216) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 7896071254737473241142) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 107762542051396) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854089) (lf 810737553593761820) (lf 8707610890496253411364) (lf 26939175854089)) (node (lf 8707655931444491223180) (lf 10469310492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1144037459111149664) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204310421687) (lf 828743704423596040) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7822230218758660702340) (lf 13087637548) (lf 107764488208452) (lf 7822230218758660702340)) (node (lf 16308953267) (lf 7822320294045380313118) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 137998239006734) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3358995) (lf 738667307118886924) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1543626759) (lf 3211601) (lf 7231862348601457147924) (lf 1543626759)) (node (lf 8117414155484147122316) (lf 702640709391581200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 1008900882853265452) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 1130500274633703462) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552835723) (lf 810737552788455440) (lf 891802890870751264) (lf 112711552835723)) (node (lf 1035927981531652258) (lf 810731499300388888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 900825486912454720) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 138003206422598) (lf 16040911047) (lf 16040911047))) (node (node (lf 82209907356971112272592904) (lf 89620801191966) (lf 1062950678135930916) (lf 82209907356971112272592904)) (node (lf 91277957943849737030778894) (lf 100066027552796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062970472097464460) (lf 138001058430984) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056427) (lf 118756382867464) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 13087703092) (lf 134153572581444) (lf 100615582834835)) (node (lf 134702322458773) (lf 1144001175227432990) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 135250333253646) (lf 135804250415255) (lf 135804250415255)) (node (lf 3408159) (lf 972867688861040652) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155659) (lf 3440943) (lf 1099008060846604300) (lf 155659)) (node (lf 1253401) (lf 918844286085726280) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 100063880069160) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905638552) (lf 792718756635082774) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 22541666230281) (lf 3440993) (lf 134150351355924) (lf 22541666230281)) (node (lf 35736342749209) (lf 1008885487810969616) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 1008901982364893230) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095064) (lf 882802294390292528) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 25840603766799) (lf 107212584583192) (lf 108863999754272) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 109961363914776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899528773) (lf 117661166649416) (lf 4899528773) (lf 4899528773)) (node (lf 130307900154029) (lf 16846323928) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 107213926793256) (lf 135256306122788) (lf 12013723795)) (node (lf 35737416622125) (lf 783713199668396062) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513262256791027728) (lf 85221546655756) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 3187075) (lf 1062950676256882696) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 972867688995258382) (lf 7158066364012550996100)) (node (lf 101715094446217) (lf 14227767363) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 117656066375720) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 108862053597216) (lf 1827027) (lf 1827027))) (node (node (lf 110511187435657) (lf 3309935) (lf 7305649325995941199894) (lf 110511187435657)) (node (lf 303139) (lf 864770301614358544) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 8265096207105371308084) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 108864000450630) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 10939990040) (lf 129756868476960) (lf 11745222795)) (node (lf 95119232770189) (lf 7895918118056491204636) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514207752328) (lf 139651667968076) (lf 110514207752328) (lf 110514207752328)) (node (lf 1990771) (lf 6493884492663606050824) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626131) (lf 139648916504616) (lf 882802289357127728) (lf 99516339626131)) (node (lf 106114751766673) (lf 783713204902936606) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530437) (lf 138003205947404) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 1108015259832909832) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 738671705165398036) (lf 10000375941)) (node (lf 18143888187405) (lf 17047249022) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548443) (lf 105564659515436) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 101166076878884) (lf 8389369933) (lf 8389369933))) (node (node (lf 24740957921293) (lf 3506559) (lf 882787995705966614) (lf 24740957921293)) (node (lf 1026915284114751620) (lf 702645107438092312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 8265060179407863906358) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398543) (lf 900805692213452828) (lf 7231916400593078714404) (lf 44533509398543)) (node (lf 1433647) (lf 7527046286976412385308) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 698134917183275016) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144050111280365782) (lf 1098959682065825800) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 17044108140563) (lf 810743601377476654) (lf 134153707651142) (lf 17044108140563)) (node (lf 11363464594523139899412) (lf 9371846796239801221150) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1761367) (lf 792718756098211854) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 882782497342226444) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764917767) (lf 3391829) (lf 8707601874500905631764) (lf 4764917767)) (node (lf 86440483642843358226989070) (lf 8264843985735028801552) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362575901) (lf 98967723868206) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 1130511269750145062) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293082253) (lf 918841536031588368) (lf 1071946878649925664) (lf 95118293082253)) (node (lf 26940786663461) (lf 963853888912687128) (lf 26940786663461) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 8265096213702441074752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 1130534361642156102) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 810737553727979550) (lf 882795692287361060) (lf 79724190736521)) (node (lf 105015240155303) (lf 9371810766343270563868) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040681615) (lf 1130512367248523272) (lf 16040681615) (lf 16040681615)) (node (lf 1148555360443678942) (lf 6493992579054663139336) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 118208171548823) (lf 1144013269854871604) (lf 118760544010310) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 918828887084204072) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 747682760227078164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522847) (lf 7231916387398939181068) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 738668406630514702) (lf 1204357)) (node (lf 18143619751945) (lf 963880277192015939) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968320663) (lf 105561438289960) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 1062934734277804054) (lf 778333) (lf 778333))) (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 135256305991700) (lf 79790579942186610048679940)) (node (lf 53330676293663) (lf 7527046280379342618640) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341871) (lf 8264961099116549947444) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 96767425773616) (lf 843877) (lf 843877))) (node (node (lf 9961448974183116652550) (lf 810737553325326360) (lf 16376070176) (lf 9961448974183116652550)) (node (lf 26941055082509) (lf 116558433779736) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528713) (lf 9371954905720602493000) (lf 4899528713) (lf 4899528713)) (node (lf 1067481769849749676) (lf 134156257550444) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496403) (lf 105564055535656) (lf 1107982276496850982) (lf 15944596496403)) (node (lf 35737416605737) (lf 900806791724859422) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 1130494775330652172) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 1098986070345285640) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 792711605111881742) (lf 2483101701)) (node (lf 828746454143238280) (lf 14362001475) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 1015848) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 129752774836256) (lf 1728715) (lf 1728715))) (node (node (lf 900803497552822404) (lf 3187075) (lf 1098968479098503190) (lf 900803497552822404)) (node (lf 1400995) (lf 900799098633388048) (lf 1400995) (lf 1400995)) (node (lf 106115691389105) (lf 117659824472116) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990819) (lf 16846094520) (lf 1990819) (lf 1990819))) (node (node (lf 11745353871) (lf 1143997876692082712) (lf 135255903027232) (lf 11745353871)) (node (lf 130304007577765) (lf 774704900767809564) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679563) (lf 9371954912317672259668) (lf 1679563) (lf 1679563)) (node (lf 16309182643) (lf 8707493781512778776584) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525703317) (lf 900814494413422636) (lf 1098987172541284400) (lf 117108525703317)) (node (lf 864788446912544912) (lf 9371756724247253647390) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237829) (lf 1130534357749841932) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 6493893502061884063756) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 891794094777696276) (lf 13221666949)) (node (lf 85837127663781805736280076) (lf 5829855753602429288464) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564827) (lf 900814491796176940) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 90170356006948) (lf 15101305037) (lf 15101305037))) (node (node (lf 80999653353768227677749252) (lf 711647910458277904) (lf 135249997201430) (lf 80999653353768227677749252)) (node (lf 30239724216359) (lf 8264843990133075312664) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 134153573195844) (lf 1892455) (lf 1892455))) (node (node (lf 26940249612301) (lf 954848888547205148) (lf 8707655926492527198244) (lf 26940249612301)) (node (lf 25841409253391) (lf 95667980976156) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 85221278220296) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144050110474928310) (lf 1107967980832210952) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 47832447000599) (lf 1008901984982138926) (lf 135255769415788) (lf 47832447000599)) (node (lf 101716973740197) (lf 116558836432926) (lf 101716973740197) (lf 101716973740197)) (node (lf 1540278906820018198) (lf 891797947900542990) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3490073) (lf 134149814091788) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 7305703368091958116372) (lf 11208302727)) (node (lf 86441664369572064459407374) (lf 6420178585559972954128) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094009373) (lf 8264961095818015064110) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 137999850012710) (lf 1827031) (lf 1827031))) (node (node (lf 112710479093893) (lf 9664225296) (lf 101166210138144) (lf 112710479093893)) (node (lf 3288670247) (lf 7527046284777389129752) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 123158187999296) (lf 1630279) (lf 1630279)) (node (lf 827465) (lf 14496784464) (lf 827465) (lf 827465))) (node (node (lf 792713258540826760) (lf 878307491057238046) (lf 972886382169604132) (lf 792713258540826760)) (node (lf 131403384971431) (lf 7896125283639350624284) (lf 131403384971431) (lf 131403384971431)) (node (lf 122059348295822) (lf 138003205914632) (lf 122059348295822) (lf 122059348295822)) (node (lf 9408965512754617893054) (lf 6494001586253917896712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100615985488019) (lf 100066497888310) (lf 134154915725382) (lf 100615985488019)) (node (lf 30239992635415) (lf 900815587817930792) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1130511268542185492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227941) (lf 882806691430170636) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 134149948309518) (lf 1204359)) (node (lf 1261025489527685128) (lf 954875276826345539) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076626847213796245654) (lf 963880277192015912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007711) (lf 91269867290656) (lf 1007711) (lf 1007711))) (node (node (lf 79791760605869320014209030) (lf 3342697) (lf 891795194289324054) (lf 79791760605869320014209030)) (node (lf 35736342732817) (lf 8264952072126085890064) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953575583) (lf 8265006135112823734324) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1130533260654116912) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365063) (lf 864774695835664408) (lf 118760409694240) (lf 87420906365063)) (node (lf 59927477723173) (lf 9371954879332323426328) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416009) (lf 116561923440716) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 135255768916076) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 112161125400616) (lf 135252279607334) (lf 46731190542357)) (node (lf 91880723694654925561987088) (lf 10603528222) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 138001058463756) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 1098987169856929800) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 1099008060980822030) (lf 4630618117)) (node (lf 237595) (lf 15033720928) (lf 237595) (lf 237595)) (node (lf 516147) (lf 8264925065921484406828) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 16509042715) (lf 1663131) (lf 1663131))) (node (node (lf 2885804043) (lf 3416479) (lf 8707610882799672016918) (lf 2885804043)) (node (lf 29140078338053) (lf 116557896908816) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115624304824) (lf 12080611380) (lf 106115624304824) (lf 106115624304824)) (node (lf 827461) (lf 138004682702958) (lf 827461) (lf 827461))) (node (node (lf 18143082831885) (lf 107212853018652) (lf 7231871364596804927524) (lf 18143082831885)) (node (lf 130304812884133) (lf 900805692213231644) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 14362312790) (lf 1679437) (lf 1679437)) (node (lf 134706416484532) (lf 6124958618387998687240) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 117110136348821) (lf 963864889196724268) (lf 1108015262517264432) (lf 117110136348821)) (node (lf 12282405043) (lf 819742001921966110) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771093) (lf 138005219213324) (lf 134704738771093) (lf 134704738771093)) (node (lf 3293455) (lf 1098959682334261260) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 135249862590484) (lf 1006706695)) (node (lf 846763051944411276) (lf 7379382255796850196496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056371) (lf 954857687324721196) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 1071946881670430756) (lf 14832738461) (lf 14832738461))) (node (node (lf 95117487743115) (lf 774708755769425936) (lf 747687700647411744) (lf 95117487743115)) (node (lf 88859811120682653817520134) (lf 7379409281792660979736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 12214829110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 138005219672132) (lf 7449927751) (lf 7449927751))) (node (node (lf 44532435656713) (lf 10469531676) (lf 882806693040783396) (lf 44532435656713)) (node (lf 91277957943850287122169894) (lf 810733703155580956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 1130494775062216712) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007731) (lf 101164196823048) (lf 1007731) (lf 1007731))) (node (node (lf 84023517438318590189256710) (lf 954862082686738484) (lf 1098987173883461700) (lf 84023517438318590189256710)) (node (lf 134702859493557) (lf 1008893186271871006) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 1062934733740933134) (lf 119311441748119) (lf 119311441748119)) (node (lf 3473693) (lf 828752500785184780) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 1062950677062189076) (lf 13355835527)) (node (lf 999903581552459926) (lf 86871082516496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559213) (lf 109962840309806) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 1071947981182058534) (lf 1826975) (lf 1826975))) (node (node (lf 7526974222789667537028) (lf 734172511369134104) (lf 101166881308704) (lf 7526974222789667537028)) (node (lf 2751766537) (lf 7379508360984463310872) (lf 2751766537) (lf 2751766537)) (node (lf 15503794375) (lf 1144019866925105216) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 130852286480464) (lf 16040960235) (lf 16040960235))) (node (node (lf 96766755192968) (lf 918841536971112478) (lf 118758262308900) (lf 96766755192968)) (node (lf 131403384938639) (lf 954848891231698972) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 1130534357481406472) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1040481) (lf 828759097586614280) (lf 1040481) (lf 1040481))) (node (node (lf 118208171532423) (lf 963875879145463872) (lf 134156257165392) (lf 118208171532423)) (node (lf 1396146124410372118) (lf 864790088797028392) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 123709622509769) (lf 1062934734143586324) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211559) (lf 8707745985290935238668) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 134149814485004) (lf 155653)) (node (lf 7896026202252887867526) (lf 105564056027200) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 963870381587218472) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307448473) (lf 85222217744406) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1122313) (lf 3318163) (lf 891794095449096212) (lf 1122313)) (node (lf 35736342749213) (lf 900799095143464976) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 116559910174766) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 138005219426342) (lf 6510223393) (lf 6510223393))) (node (node (lf 1171471) (lf 878288798956634136) (lf 134152230141984) (lf 1171471)) (node (lf 11611234443) (lf 105563317338136) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 116561655005256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792233005) (lf 129756868862060) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 86869740642334) (lf 134154915446820) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 9371954881531346681884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513262256791060552) (lf 698136016963354636) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8389402689) (lf 891813890416492552) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1597579) (lf 3424567) (lf 7231862345302922264590) (lf 1597579)) (node (lf 101715094462601) (lf 112158508154947) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 14227767336) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 16845832224) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432581) (lf 3211631) (lf 6493992586751244533782) (lf 84122371432581)) (node (lf 53330676293657) (lf 100065222246416) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 9371846808334429126708) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 138005219508272) (lf 1990887) (lf 1990887))) (node (node (lf 11745239183) (lf 954846689523949592) (lf 129749620490272) (lf 11745239183)) (node (lf 97318390292645) (lf 6641539521041959993372) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 1008918475039309900) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 16846340340) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657363) (lf 1335336) (lf 101166881570864) (lf 86321931657363)) (node (lf 106114751783085) (lf 9371720695450234617886) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531270608053633044) (lf 85221547048972) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 1062968268442927112) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 8707538824106122330132) (lf 10000343173)) (node (lf 1269907) (lf 1015875) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 819749698503360556) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1130494776941264932) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3359103) (lf 1062950677196406806) (lf 1155085)) (node (lf 125906229502117) (lf 9664692240) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 8265006136212335362102) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 138001863278660) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898505) (lf 864780749122306076) (lf 1098969579549671460) (lf 44531361898505)) (node (lf 8707709976289488486540) (lf 85770228793372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710733) (lf 17046683772) (lf 59928551710733) (lf 59928551710733)) (node (lf 140204310323415) (lf 7231790284410349322248) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7822230220957683957892) (lf 94568939749420) (lf 1062957276547874884) (lf 7822230220957683957892)) (node (lf 8929043885775664726162) (lf 7896107270340352737310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 738675560569667598) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195157) (lf 747674506507845644) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 7305649324896429572116) (lf 2617368583)) (node (lf 1302559) (lf 6346382602065745772560) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 9371954890327439704108) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 101166211096614) (lf 8523604055) (lf 8523604055))) (node (node (lf 86321394720901) (lf 864770297789153296) (lf 90165322481696) (lf 86321394720901)) (node (lf 1035923583015338118) (lf 864774695634141208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111478853765) (lf 7822338327135587500096) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1062958374113345606) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907429036952849072140) (lf 107212987236382) (lf 134152767963172) (lf 82209907429036952849072140)) (node (lf 97318524510375) (lf 7527136358968959959068) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 882790748243132424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 14020088513050138345532) (lf 1062924286098145288) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118207768879251) (lf 98966986260532) (lf 135253084209220) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 783720896249823272) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 698140415546802196) (lf 135804116164807) (lf 135804116164807)) (node (lf 3440927) (lf 8707601870102859120652) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 1108015260101345292) (lf 77978150488493595035746308)) (node (lf 18143619768341) (lf 918844280247222339) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669479) (lf 954868679756480552) (lf 135802102669479) (lf 135802102669479)) (node (lf 977398781112287384) (lf 882790749182656534) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 40133852274697) (lf 3514795) (lf 134154915315732) (lf 40133852274697)) (node (lf 53328528793625) (lf 9664004112) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228309039) (lf 9371954891426951331886) (lf 4228309039) (lf 4228309039)) (node (lf 15101313244) (lf 1130511270421233712) (lf 15101313244) (lf 15101313244))) (node (node (lf 25840603750411) (lf 774708756306296856) (lf 12348686368) (lf 25840603750411)) (node (lf 1417261) (lf 900803496679899160) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 963880279742267464) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497500845) (lf 16846340312) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 95668450738216) (lf 828759099599880230) (lf 14161207443)) (node (lf 26941189365777) (lf 810734797835272222) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396644407632368042000) (lf 76974068596748) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3195139) (lf 7305793433487435923464) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3391803) (lf 8707601871202370748430) (lf 1089541)) (node (lf 119307280490633) (lf 14228676692) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717040857240) (lf 15033172008) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827019) (lf 138001997414432) (lf 1827019) (lf 1827019))) (node (node (lf 684626317392527492) (lf 3482023) (lf 738672807629848598) (lf 684626317392527492)) (node (lf 319523) (lf 9371810759746200797200) (lf 319523) (lf 319523)) (node (lf 4362575921) (lf 116560312827956) (lf 4362575921) (lf 4362575921)) (node (lf 1925315) (lf 138001998348358) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 10201096216) (lf 16510550048) (lf 96217938911367)) (node (lf 130303739125925) (lf 8264852999531353325596) (lf 130303739125925) (lf 130303739125925)) (node (lf 118760746303624) (lf 117661971955796) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577896691) (lf 828739306377019400) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283283) (lf 783720904101576748) (lf 8707746005082144538672) (lf 117110136283283)) (node (lf 864788446912544912) (lf 8264952079822667284510) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134704738771155) (lf 1062934733606715404) (lf 134704738771155) (lf 134704738771155)) (node (lf 3326217) (lf 135256305893384) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 747678904554356756) (lf 11074117765)) (node (lf 85835946946058649289785356) (lf 139648916504700) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2056381) (lf 864785694777147436) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 882795697320525860) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143965709) (lf 684626312694005776) (lf 1107993270539550742) (lf 42333143965709)) (node (lf 1026919682161262724) (lf 7084252369413516525592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 112162400469046) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813))) (node (node (lf 18143082815497) (lf 918820090991370268) (lf 7305703376888051138596) (lf 18143082815497)) (node (lf 26941189316623) (lf 7895981168451274506268) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 698136016694919176) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144050111280365750) (lf 828744803935240200) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 47830433718291) (lf 819750800632234030) (lf 129754720993360) (lf 47830433718291)) (node (lf 1387141674136125476) (lf 112160789856286) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1540282755446358086) (lf 1130500273023090702) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3375385) (lf 76971182915596) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 1098968478964285460) (lf 4765048839)) (node (lf 86441664234464075638292494) (lf 85771570872336) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4094074925) (lf 810743598760230958) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 891803996086911014) (lf 1843423) (lf 1843423))) (node (node (lf 112710479126669) (lf 954842291477438480) (lf 134151424737312) (lf 112710479126669)) (node (lf 22542605918217) (lf 1008889885857480728) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 116561118134336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 134153707413574) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 97316511015053) (lf 819744752982736926) (lf 972885282657959972) (lf 97316511015053)) (node (lf 97318524477583) (lf 7822320292945868685340) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966907023) (lf 85221278613512) (lf 14966907023) (lf 14966907023)) (node (lf 1148555360443678910) (lf 828752500516749320) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 100615582834823) (lf 954863182198366262) (lf 1062958370958999622) (lf 100615582834823)) (node (lf 9002857884217955877012) (lf 1008900880973791272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 792718756500865044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244321) (lf 792710505600253964) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 747675606019473422) (lf 1335429)) (node (lf 10330320810210796666888) (lf 13422362691) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7010591510958326464662) (lf 1144019866924613672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 1071941933532561430) (lf 761939) (lf 761939))) (node (node (lf 79791760533807327459983364) (lf 3211625) (lf 738672804677025814) (lf 79791760533807327459983364)) (node (lf 18143888220177) (lf 94567664025616) (lf 18143888220177) (lf 18143888220177)) (node (lf 8523341855) (lf 100067638165556) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 138000521101360) (lf 876645) (lf 876645))) (node (node (lf 9961448981879765196806) (lf 810731500307120152) (lf 16510287904) (lf 9961448981879765196806)) (node (lf 59926672416805) (lf 117657945423896) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416069) (lf 13422788680) (lf 5436416069) (lf 5436416069)) (node (lf 130307833036972) (lf 138005085782124) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 29139004465171) (lf 107215269134376) (lf 882806693175001126) (lf 29139004465171)) (node (lf 26941055115281) (lf 918821190502776862) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134419) (lf 792718755963994124) (lf 14430134419) (lf 14430134419)) (node (lf 3326211) (lf 1107993269600026632) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8707655914397899292686) (lf 4630585349)) (node (lf 972878684850667668) (lf 14362894422) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499763) (lf 17046683688) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 138004547862560) (lf 2056403) (lf 2056403))) (node (node (lf 900803498022609030) (lf 3219847) (lf 1107975678353244182) (lf 900803498022609030)) (node (lf 1466531) (lf 9371846788543219826704) (lf 1466531) (lf 1466531)) (node (lf 106115557171377) (lf 123157382692916) (lf 106115557171377) (lf 106115557171377)) (node (lf 8929278100447367282850) (lf 129754721378412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6420178585566483398790) (lf 711654507528044572) (lf 16510779424) (lf 6420178585566483398790)) (node (lf 103915728511117) (lf 783712100156768284) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 14228095060) (lf 13758980235) (lf 13758980235)) (node (lf 9224480056519836713138) (lf 1098955284019249160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190661) (lf 918828892922937388) (lf 1062946276331094064) (lf 99516071190661)) (node (lf 105564995960976) (lf 7084369466302363254814) (lf 105564995960976) (lf 105564995960976)) (node (lf 134705007239381) (lf 134150821609484) (lf 134705007239381) (lf 134705007239381)) (node (lf 3162383) (lf 639588118269378572) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3408201) (lf 118757188173844) (lf 13221798021)) (node (lf 85837127663780156267462668) (lf 684626310882066448) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 7896125292435443646508) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 137999715794980) (lf 15101304989) (lf 15101304989))) (node (node (lf 81000833945388945089052676) (lf 878288798419763216) (lf 1108015260772433942) (lf 81000833945388945089052676)) (node (lf 56628540203047) (lf 85772107743256) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 123157516910646) (lf 46734412161093) (lf 46734412161093)) (node (lf 909415) (lf 134153572933700) (lf 909415) (lf 909415))) (node (node (lf 44532435656717) (lf 963856087936163868) (lf 8781442902787499622436) (lf 44532435656717)) (node (lf 34637770711055) (lf 7379508363183486566428) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 137997836353544) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372058511608756486326) (lf 738665108095631368) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832446984211) (lf 11678277678) (lf 891820483728162884) (lf 47832446984211)) (node (lf 101716973740181) (lf 117658348077086) (lf 101716973740181) (lf 101716973740181)) (node (lf 1540282755446259734) (lf 1130512367651176462) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 3375389) (lf 135249325719564) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 792714903646765076) (lf 13355786375)) (node (lf 105014031999119) (lf 7084261372214724771856) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107757) (lf 100067235512366) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 118758397141030) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552835717) (lf 13087408144) (lf 891803990382395424) (lf 112711552835717)) (node (lf 2751782921) (lf 94568200896536) (lf 2751782921) (lf 2751782921)) (node (lf 12027736542807803314182) (lf 1008911877969543232) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 598057) (lf 16846094416) (lf 598057) (lf 598057))) (node (node (lf 79724123619464) (lf 900806791724818462) (lf 8707755005684329529380) (lf 79724123619464)) (node (lf 131403384971407) (lf 112160655638556) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855441318030) (lf 1062934733338279944) (lf 130855441318030) (lf 130855441318030)) (node (lf 1040509) (lf 828753600028393480) (lf 1040509) (lf 1040509))) (node (node (lf 118208171532435) (lf 1144014371850010678) (lf 1099008064738918470) (lf 118208171532435)) (node (lf 11437260579116744491030) (lf 918829986595848232) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709622509781) (lf 891797948303196180) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309861) (lf 101164465651724) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 135249459937294) (lf 1335431)) (node (lf 1261025489527668744) (lf 963882476215304259) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653869361651826838) (lf 13422362664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007699) (lf 137999849668640) (lf 1007699) (lf 1007699))) (node (node (lf 79791760605869320014209028) (lf 3195245) (lf 82468741054486) (lf 79791760605869320014209028)) (node (lf 53328528777233) (lf 98965710602256) (lf 53328528777233) (lf 53328528777233)) (node (lf 17114341567) (lf 105565196386356) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 1071953478740197424) (lf 1990885) (lf 1990885))) (node (node (lf 96216999387271) (lf 878307490654584856) (lf 1062957271447273504) (lf 96216999387271)) (node (lf 59926403915789) (lf 10201563160) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101424440460528091144) (lf 954875279510765644) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1648386740300103782) (lf 138005219999852) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 46732801155093) (lf 112163272884264) (lf 891803991053746214) (lf 46732801155093)) (node (lf 11215908654132681343016) (lf 86869740421150) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 46734814781461) (lf 882790748511567884) (lf 46734814781461) (lf 46734814781461)) (node (lf 3514795) (lf 1107994369111670792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 1108015260235563022) (lf 2483200005)) (node (lf 253979) (lf 15033172035) (lf 253979) (lf 253979)) (node (lf 516139) (lf 95669054717996) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 16510050336) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9597722763) (lf 3441021) (lf 1098969578610147350) (lf 9597722763)) (node (lf 55528894341157) (lf 117657408552976) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624304816) (lf 139650057355316) (lf 106115624304816) (lf 106115624304816)) (node (lf 827429) (lf 16846340280) (lf 827429) (lf 827429))) (node (node (lf 26939175854093) (lf 774708756574732316) (lf 7305658340891777351716) (lf 26939175854093)) (node (lf 130303739076749) (lf 918820090991149084) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 139652339056726) (lf 44535388921925) (lf 44535388921925)) (node (lf 1103514964915290292) (lf 6493893499862860808200) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6641530511650192507012) (lf 1008900885470511148) (lf 1108016362028908592) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 7896071241543333707806) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 698139315632504846) (lf 134705007206597) (lf 134705007206597)) (node (lf 3375377) (lf 6051207673089068548108) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3440973) (lf 6125057704176870785044) (lf 1543577607)) (node (lf 990878240020267148) (lf 8264825971336519286800) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1400987) (lf 117659287601196) (lf 1400987) (lf 1400987)) (node (lf 1008927826794610844) (lf 134151425712164) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112709673787531) (lf 774698305241579536) (lf 792723697592205344) (lf 112709673787531)) (node (lf 88859811120685952352403462) (lf 8264852997332330070040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 139650191573046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 108862053679174) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398537) (lf 13087506460) (lf 891813892295540772) (lf 44533509398537)) (node (lf 91277957880799342247591950) (lf 7084369465202851627036) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970472097464516) (lf 792718755695558664) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1007723) (lf 882780298318970888) (lf 1007723) (lf 1007723))) (node (node (lf 84023517546404981246148614) (lf 963869287243235380) (lf 1107994373138202692) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 9371954882630858309662) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 1130533258372415502) (lf 122610110881991) (lf 122610110881991)) (node (lf 3490077) (lf 7231862344203410636812) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 134152767832084) (lf 11208417415)) (node (lf 999903581552459918) (lf 774698303698042896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559197) (lf 900815591307804718) (lf 12953559197) (lf 12953559197)) (node (lf 17114587295) (lf 1130534359494672422) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046280383705464964) (lf 702645109250031640) (lf 891809487940616224) (lf 7527046280383705464964)) (node (lf 3288670217) (lf 98966247473176) (lf 3288670217) (lf 3288670217)) (node (lf 15503909063) (lf 7822338331533634011208) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 138004682096720) (lf 15906726059) (lf 15906726059))) (node (node (lf 96766755176584) (lf 954849988058832926) (lf 1062939679261327396) (lf 96766755176584)) (node (lf 7010555477762724118670) (lf 117658213859356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 134150821576712) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040449) (lf 792708306576998408) (lf 1040449) (lf 1040449))) (node (node (lf 118209782210711) (lf 1008911880586788928) (lf 135255768793168) (lf 118209782210711)) (node (lf 1396149973036613654) (lf 954862082686615592) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 123709622509721) (lf 1130533258775068692) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227943) (lf 1098986070613721100) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 135249326112780) (lf 90119)) (node (lf 7896026205551489900678) (lf 105561438314560) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091735) (lf 1008906378532012072) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622395033) (lf 738675561106538518) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 40133852209159) (lf 3375457) (lf 1107994369916977172) (lf 40133852209159)) (node (lf 53328528793629) (lf 918813493921382416) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592311) (lf 117659421818926) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600452128) (lf 101166882185264) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 25839664226315) (lf 89620398538776) (lf 135251741769760) (lf 25839664226315)) (node (lf 15772000427) (lf 7822320290746845429784) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 954873080487510088) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845590604) (lf 130856380489838) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12013707411) (lf 1144001175226966046) (lf 135254427074596) (lf 12013707411)) (node (lf 1450033) (lf 10469998620) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 698139315498287116) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 794689) (lf 101164197216264) (lf 794689) (lf 794689)))) (node (node (node (lf 1335443) (lf 3473719) (lf 7305649321597894688782) (lf 1335443)) (node (lf 119307280507017) (lf 1144026463994478659) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703129) (lf 116556554731560) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 107762541953056) (lf 2056413) (lf 2056413))) (node (node (lf 110510650499205) (lf 3244399) (lf 828752501456273430) (lf 110510650499205)) (node (lf 53330676293649) (lf 8265006115321614434320) (lf 53330676293649) (lf 53330676293649)) (node (lf 17114325167) (lf 7822338320538517733428) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 107764488822852) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 963853888912908312) (lf 130849266335776) (lf 96217938911371)) (node (lf 97318390292621) (lf 7084261378811794538524) (lf 97318390292621) (lf 97318390292621)) (node (lf 118760746303684) (lf 9371954907919625748556) (lf 118760746303684) (lf 118760746303684)) (node (lf 17114718383) (lf 630578716770140168) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516071190675) (lf 1597480) (lf 118759605272624) (lf 99516071190675)) (node (lf 97318524526737) (lf 8264925058224903012382) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544200348022960848916) (lf 137998105182220) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3227913) (lf 134154915217416) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 1098960782382776340) (lf 11074084997)) (node (lf 1269899) (lf 1597564) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 7527136367765052981292) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 792723704772952100) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740957888523) (lf 3383707) (lf 135252279476246) (lf 24740957888523)) (node (lf 810742502000967812) (lf 139647641436176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 105565330604086) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 118760410406980) (lf 15906676933) (lf 15906676933))) (node (node (lf 26940249612303) (lf 864776894858919964) (lf 1107976778804412452) (lf 26940249612303)) (node (lf 8707709974640019669132) (lf 1144000075715117084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140421) (lf 96767426125872) (lf 51132727140421) (lf 51132727140421)) (node (lf 140204310323383) (lf 666607517010395144) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7822230220957885309060) (lf 94566322036780) (lf 134153573433412) (lf 7822230220957885309060)) (node (lf 1482805) (lf 109961766567966) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 747682759824424974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277077) (lf 792710503452639244) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3342673) (lf 738671708118220820) (lf 4764852231)) (node (lf 18144022421519) (lf 6420169578360718196752) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362575925) (lf 11543740460) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 138001058676774) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743109) (lf 878307490117713936) (lf 118758261948448) (lf 95117487743109)) (node (lf 1035927981061849222) (lf 900803493189976088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 8265060184905422045248) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 1130533262130511942) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907429036952849072136) (lf 774708756708950046) (lf 135252279590948) (lf 82209907429036952849072136)) (node (lf 97318524510351) (lf 8265006121918684200988) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062970472097415308) (lf 1130511267736879112) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2089087) (lf 134149545656328) (lf 2089087) (lf 2089087))) (node (node (lf 87421443301511) (lf 98964368547892) (lf 1099008064604700740) (lf 87421443301511)) (node (lf 9002857885867424759972) (lf 864785690750451752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 137998641659924) (lf 135804116066455) (lf 135804116066455)) (node (lf 3473695) (lf 1098968478427414540) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 675618011578810382) (lf 1106053)) (node (lf 13745439023113) (lf 918844288233209928) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 1008911876090232872) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905540248) (lf 891797948437413910) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 40134926016521) (lf 3195235) (lf 1099008061383475220) (lf 40134926016521)) (node (lf 35736342749201) (lf 6420241635954756255760) (lf 35736342749201) (lf 35736342749201)) (node (lf 4228309023) (lf 11677958190) (lf 4228309023) (lf 4228309023)) (node (lf 15101313240) (lf 891809493645049904) (lf 15101313240) (lf 15101313240))) (node (node (lf 81604190059559036492267526) (lf 783715955561054232) (lf 14497021984) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 9371846792941266337816) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416071) (lf 123158724870216) (lf 5436416071) (lf 5436416071)) (node (lf 130307833233612) (lf 1071986464089030764) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7748434236364146507923) (lf 98966985670696) (lf 792724799251415078) (lf 7748434236364146507923)) (node (lf 26941189333009) (lf 819741997224230942) (lf 26941189333009) (lf 26941189333009)) (node (lf 5839167571) (lf 738675560435449868) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 882780299124572168) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3440955) (lf 1107975677816373262) (lf 872488965)) (node (lf 119309428007061) (lf 116556554731587) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532897432) (lf 123153624596520) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056415) (lf 10402529312) (lf 2056415) (lf 2056415))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 972867689532129302) (lf 7379382255801213173892)) (node (lf 1351843) (lf 7822320286348798918672) (lf 1351843) (lf 1351843)) (node (lf 4362477601) (lf 954862085371232308) (lf 4362477601) (lf 4362477601)) (node (lf 1925283) (lf 12349300816) (lf 1925283) (lf 1925283))) (node (node (lf 10671480967) (lf 13087473688) (lf 134156257165344) (lf 10671480967)) (node (lf 103915728511141) (lf 86871887822876) (lf 103915728511141) (lf 103915728511141)) (node (lf 118760746287240) (lf 123159530176596) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577880275) (lf 7231754255613330292744) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657349) (lf 810742501865848876) (lf 1098986073029640240) (lf 86321931657349)) (node (lf 105564995961004) (lf 98966650126366) (lf 105564995961004) (lf 105564995961004)) (node (lf 134704470319301) (lf 1130533258238197772) (lf 134704470319301) (lf 134704470319301)) (node (lf 3178765) (lf 639588115048153100) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 101165002129428) (lf 13221601413)) (node (lf 85837127537679366701088780) (lf 139646433460291) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564851) (lf 7527172396562072010796) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 891802896575283236) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217707533) (lf 702640711203520528) (lf 891795194960723990) (lf 42334217707533)) (node (lf 8412526040113556504708) (lf 7379400274593406222360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 918834387863830582) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1071964473856475204) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175837705) (lf 918841536836894748) (lf 792723699739787300) (lf 26939175837705)) (node (lf 61026184060967) (lf 94568469331996) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 698139315229851656) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144050111280234678) (lf 8707538817509052563464) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 30238650343447) (lf 900815593925050414) (lf 16376070224) (lf 30238650343447)) (node (lf 1387141674136125460) (lf 918821193724297246) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 12617996332616565440534) (lf 882790748645785614) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3408153) (lf 118756651302924) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 1098969578475929620) (lf 9597689991)) (node (lf 86441664369572614550798358) (lf 711647908646338576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094074909) (lf 9371756733043346669614) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 1130512369261789222) (lf 17114603743) (lf 17114603743))) (node (node (lf 112711552868493) (lf 963849490866397200) (lf 135250936365088) (lf 112711552868493)) (node (lf 2751782949) (lf 10200875032) (lf 2751782949) (lf 2751782949)) (node (lf 8412670170696942895236) (lf 9371900858127027437632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843849) (lf 138005085470790) (lf 843849) (lf 843849))) (node (node (lf 97316511015049) (lf 864780749256523806) (lf 8707745998485074772004) (lf 97316511015049)) (node (lf 131403519221927) (lf 109961632350236) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040648847) (lf 137997836746760) (lf 16040648847) (lf 16040648847)) (node (lf 1148555360443547838) (lf 738665111048454152) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 118207768879239) (lf 1008906383028650038) (lf 134153706799174) (lf 118207768879239)) (node (lf 9002857885867424645268) (lf 11543085096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 138001058529300) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178789) (lf 8707655913298387664908) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 792711602964267022) (lf 1597573)) (node (lf 1261025489527685140) (lf 13423370312) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361651925158) (lf 918844280247222312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 135250333319190) (lf 1007709) (lf 1007709))) (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 747680004065984534) (lf 79791760605864921497911300)) (node (lf 35736342732825) (lf 7084333429808762830864) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575607) (lf 819754096549871668) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 118759068229680) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365067) (lf 819738699561877528) (lf 891820483057057824) (lf 87420906365067)) (node (lf 59926672416781) (lf 123155503644696) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 139651399532616) (lf 44535120437257) (lf 44535120437257)) (node (lf 1067481769849749676) (lf 135255768793115) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801122323) (lf 109962102112296) (lf 101166210482214) (lf 46732801122323)) (node (lf 35737416605713) (lf 963857187447570462) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309182611) (lf 1130500272888872972) (lf 16309182611) (lf 16309182611)) (node (lf 3350935) (lf 891787498379329544) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1098975075631497230) (lf 1409392645)) (node (lf 972878684850651272) (lf 117656066375747) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499755) (lf 139646433460264) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 130852286480416) (lf 1728667) (lf 1728667))) (node (node (lf 900803498022609028) (lf 3375485) (lf 828753600967917590) (lf 900803498022609028)) (node (lf 1351717) (lf 112159850332176) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 1008905280899776564) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 138004548485228) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 878288799225069596) (lf 6494001601647080685604) (lf 1187857)) (node (lf 130304007577741) (lf 810733698323644444) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925323) (lf 139652204838996) (lf 1925323) (lf 1925323)) (node (lf 134706416615636) (lf 1107962483273990152) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 117108257235077) (lf 918841537910636588) (lf 134152230404144) (lf 117108257235077)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 138005084995596) (lf 134704738771141) (lf 134704738771141)) (node (lf 3211535) (lf 666609712812425228) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 1062930883167911956) (lf 7231862348606289805445)) (node (lf 103914386137229) (lf 6420151563962208682000) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466539) (lf 112161729380396) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 118758262923300) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017446539126980612) (lf 89619861667856) (lf 1108016360284078102) (lf 81000834017446539126980612)) (node (lf 88859811120685952419553314) (lf 711652306692849688) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943860034904130) (lf 1008906380411404342) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843847) (lf 138005085454404) (lf 843847) (lf 843847))) (node (node (lf 44533509398541) (lf 1008895937198424092) (lf 1098975077107892260) (lf 44533509398541)) (node (lf 61026049777679) (lf 7527082315773431414812) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 738675560167014408) (lf 130306960629957) (lf 130306960629957)) (node (lf 1024123) (lf 747672307484590088) (lf 1024123) (lf 1024123))) (node (node (lf 47832447049751) (lf 1144009973803499566) (lf 972886384317087812) (lf 47832447049751)) (node (lf 134702591025331) (lf 963857189998084126) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748167) (lf 85221681266702) (lf 119311441748167) (lf 119311441748167)) (node (lf 3391773) (lf 6125057699778824273932) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 1098975076034150420) (lf 10134610055)) (node (lf 855771350710796430) (lf 7526983229984559317008) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107741) (lf 8265006131814288850990) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 1062940781927301158) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552966797) (lf 79173159247888) (lf 91264834125856) (lf 112711552966797)) (node (lf 26940786647049) (lf 8264925054926368129048) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821732469624815622) (lf 12885917760) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621351947657871400) (lf 129752774836304) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 792713258540826760) (lf 900806791725080606) (lf 1098987171735978020) (lf 792713258540826760)) (node (lf 105015105872015) (lf 918820094212669468) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783528078) (lf 1130533257969762312) (lf 130856783528078) (lf 130856783528078)) (node (lf 8523849825) (lf 747672310303211528) (lf 8523849825) (lf 8523849825))) (node (node (lf 118209782145171) (lf 918841539252813888) (lf 1108015263993659462) (lf 118209782145171)) (node (lf 1396149973036711974) (lf 1008901980485435432) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 119311441764553) (lf 85222083919892) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326245) (lf 1062950676525318156) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 6125057700878335901710) (lf 1597575)) (node (lf 84122774184073) (lf 13691543628) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 13690830888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 96767425511456) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 84122371432583) (lf 3244397) (lf 1062931982679539734) (lf 84122371432583)) (node (lf 53330676293661) (lf 810727106085814288) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292335) (lf 7822320306140008218676) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 134152231018544) (lf 1876163) (lf 1876163))) (node (node (lf 9731956871) (lf 900803493190197272) (lf 135253084110880) (lf 9731956871)) (node (lf 90671650296583557193433100) (lf 139648178307096) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125765) (lf 117661435084876) (lf 119310502125765) (lf 119310502125765)) (node (lf 1648378493627318318) (lf 134156391768174) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 46732801187861) (lf 116559171977256) (lf 134154915463206) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 1144001175226744862) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531274456545771588) (lf 1130511268005314572) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3547567) (lf 1062924286098538504) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 675621310113693716) (lf 4630683653)) (node (lf 221203) (lf 15033983072) (lf 221203) (lf 221203)) (node (lf 1007679) (lf 7822230229749414133804) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 16509788192) (lf 1810525) (lf 1810525))) (node (node (lf 11476787339) (lf 3473789) (lf 1107976777864888342) (lf 11476787339)) (node (lf 88255274378863047984037892) (lf 123154966773776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624272048) (lf 7527136373262611120182) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693637) (lf 891820488761327684) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898509) (lf 774704902311346204) (lf 747687703466000420) (lf 44531361898509)) (node (lf 6936768500368374268044) (lf 954848888546983964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162635) (lf 15033401440) (lf 59928820162635) (lf 59928820162635)) (node (lf 134705476960436) (lf 1098956383530893320) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7822122132367603810436) (lf 11544059948) (lf 135256306221104) (lf 7822122132367603810436)) (node (lf 16308936883) (lf 8265006123018195828766) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 698140415144149006) (lf 134704470204565) (lf 134704470204565)) (node (lf 3408145) (lf 8707538819708075819020) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 6493992585651732906004) (lf 2617319431)) (node (lf 990895282651873428) (lf 83572547584016) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056363) (lf 963864886579478572) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 135250937339940) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049483) (lf 783715955024183312) (lf 101166075904032) (lf 95118293049483)) (node (lf 100617059360903) (lf 86871619387416) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 7896107289032050409536) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 138001997496390) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509529617) (lf 85770229014556) (lf 101166076264484) (lf 44533509529617)) (node (lf 91277957943850287122169870) (lf 7896026204447548293148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990904631520952460) (lf 1130500272620437512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2089211) (lf 891787497707929608) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546408279848181766) (lf 1008905283517022260) (lf 118760409792580) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 10604216350) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1071941932995690510) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522845) (lf 7305649320498383061004) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 7305793440084505690132) (lf 13355901063)) (node (lf 8191210140077751713934) (lf 783705503087001616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 8265060175009817395246) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 134151559929894) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980976582794) (lf 878287699444989976) (lf 96762392346656) (lf 7527046286980976582794)) (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 112163608428616) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 16846323792) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 10940039198) (lf 1071946878650286116) (lf 1204243)) (node (lf 8781505959783715651750) (lf 963856090486456348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 138005084962824) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523620417) (lf 972874285662470152) (lf 8523620417) (lf 8523620417))) (node (node (lf 6715326495144419672198) (lf 12886237248) (lf 135255769677932) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 1008905279020367912) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441666201) (lf 1071941933398343700) (lf 119311441666201) (lf 119311441666201)) (node (lf 3309863) (lf 891789697402585100) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p33457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c1f7884ea6b3226404c9357910a1eaa9aac22726a701c4059441d8dce01d4282441b8836113c20e5351808605ac98f534f80c6099c0ed5343855a4d0a9a6c7fd269722bc3dc53498bc214129a3c013001e07fa9a2c00f04014d0e36c806905b50fbe45487ca87d70fbc22383eaa68319443358688a4af020492b533f8cda1a32930c4a724c1081e02180ad003203f2101c2070036080a99ec2af009a0b1a99dc5330ae54ce632886010d111cfe39f869d0e751c6601080e124411c5638c869b0e294cde45f8807915a201a060c5790ae2030409a5335912622cc4249300a6670c041af53318d9e0b3a997c0bd01f14cb6094802a85d3128425282e8a657127c20a5329830a0802993c6990d361ca2992c62f0ae54c4641a889aa33b126c25d50338f16224a7dac6d70db2467215fc2ab00720c7415f4fb39f664c447da815320654c8e05e8134a64319cc31e531f817a03f23a9c72d0e791d3e3a786a50ea54c7624d84bca467090c919863ca6374c6c58b829115bd4c6e14482a317b14c6637482e8a52f4a5c14a8ad505062b7a98bc6210c4a15c2949c4cb0ca2194c278427b8cf609ea348d293262d1a3e34886210d1d20964588824a62f4c5c569828315b94c5e144829516594c5632c920484fb129413e4261848209820e3c1c7054e0a8c14e8acca6274c4c150828f05362b22989d313159a0a0c56c531385120a545935311828e04ec7f6530f817a03ea986c247048203ea7d9c14902aa057c7d9530b85660c14015530994a629441438a5ca5bf018496f5307893212da3c5c78b260b212497f5303803a1ad2980c6df25ff131427a500782b6401a97ec6310ae54bee262806d09ed4be61dd8462a5ef0fb42185291844e4a4297ac053037d4bce15886e50d694bc690b87a28bb706342ed8598a5df19b42b952ed8dca01cc17252eb816602d40378178a5d301bc95447f1812e1fc4973c8b50f4920564578814a5cb1bdc16c92e3a42e224a408c8b310214b869628860a5bf131427a809725bb212445987a2a5b701bc2b952d98b3e4b5e45e886d916221b296ac727026a15ca969c4cb0a4a4b4602484eea59f1ad43b0872f0c794b365c08abf05062f62965c6f518214b2626184d8a58f1fbc962c8b310914b0e96182f905e6436a961d0dd05de43c2960c6290c76157a95fc2ab057d4af614d829516094aee0a6815b02b23fb2821c2130422410a95cc06f00ea15ca95bc26714dd4ad603c92b3810215ca958c4c30d76145426c52af8f661fca956c32908c54aae3368688a5530c0c05f81349f5f3ebc0ab813d20313ebe7d7814b1f994a9e0c281be820719f4254877081ff03fc008810282cb1604148816483d312840f452a58cae137c2af52a38ebe19d43a4876ea54308f424781cf04dd4a7e121827aa53b19bc94dc75f253312743b845d18ba21e663cc87e4a52f2b541448b2ea52b1dd46a0529385460a741488ac8898333cc6a087791a7d071e0e38ad305362c0a0e3c29505422d9a0e0c1c10026071a25fc2af008e1b341ef82cc816f130422284be816b02dc00780b4a52301c405a528d80a613aa3c7c00d0f1e1e32920c3a524811f4645887d0a1eb017402f806100b20534946909b21ea4a443749122a5234a2c885528f8d7a0afa946c14d02a2017484e814d02a2017c02c90f70dd64434945c2b108160b9a944c5bb0c154a1e396840f0ea14a161e18462a507195c2b152818776105a93fc18504091dce3af8772a4fb132c1578055005549ee2c8863c9bc3195c31e48a39166228a6efcde11bbe18f293cc6cf00aa13b2422c885108949de45a87f08fef1cb43a847978f2e1fda061c247018549d61b5836508c5068e0d184daa37b1b548de52738dc61bac1bf52718ca61f86299855e836f06dc3f0526f8ebe0ba437286e90ee549b637482e6a4d70ac41745269830a07fa3eec6550fb9499e241825e836f231c44341a9835206dc01552658d561ce212fc65904bd498e2b7912084fb19ec121813304f949461209250a4c31d7c33c87270ee1497e15886eb05d1497623e84bca4b7194c2af524f90821ece45787b29087090492741a38346210c3e3c8a90f8d227e457889e903f19545bb479f8f3e207a92cc8b5107d495e37582e68013002400086bf0e12136444f88af108121ce4638872a4ab1f5c44448059176201243cc88d10f11e663cc8876a4a721e44468828a4a3196c927c47d04c1493642288850fe9492e23d9238a417196c905476d8ebe1db2924c83f116a2252923c6990e9923063ce88c0a48b1b843a6524381163d62920c47b096d48fe213920ca47b03cc130523b85660ad4231523986060d1291bc7f9116620f23cdc79b0f82059291ac8390faf22ec3eb5233831a09ea918c4cf09a218f2917c72d0e7548b62c785a2a457163c2e8522987760c0c23f8462a44f08ec3278250a44b12040d89204a4472ac41478bc68f431e8443985d0a443098412e84810385487e1af844107f148761dc83f883d3090c0f4827aa4371b2c27752198fde485e45987f8901b22b44064809918e202290ac1850055484e121827c917322ec45c5211906e483e46387e09197232c3f4c88d0fd1231646388c4a41b11e425b520b848203dc3eec48304c11e763ce87dca41308ec0658253240f05943dfc7d711761efa12fc2410366097a902c24104bd) (ReplayFast.packedGroup 6 0x4f04207874f0cfa12a472a8770a73349fc9cc540ba2e242b47b7935d2816457c7b78061013200d4018916b20ce4e6c8c054138dc24ffaa08c2b1081a1ba417382e300f20dbc2ba540f8272025a98cc07d0562104c98c53a786de4e9a9b5c13704ea453c7b7801926d24dac07e540b9ede0184a03c7ad106a214c9fec6d725fd4d8e158940689eb0ab49b1427584ea45ec9fd915f1ede13d428c916b0a0e45ec9fe9067272e3dbc8bd84f50a0e14648b5915f27fa419c01882752812439426682fd02b2024c3d588850ffe502ca06c5050dce460aa05c08100f644fc9be9028a7fb16e4117860c89eb09d48bd93fb1ede4ff4833915f00624e5c27a540980be5024158913e89eb09d48bd8f6f05fa502c483940923060bf427a8098a81709d48bd8f6f05fa08a487290ad02b2017404d918309eb1b9c27a913f0562103492b54038b9a21de30f8877116222029fec27522f64fec8bd915f045e09d47b7940326ba42b403f8185040a226e207918289eb1b6417e87ad0f5620d4442889b0ffe4ff427a5403a2f6457c11782751ede0bf448394032813017c02e913f215a501e2059256a8073dbc13a917b22be08bc17e8ae70a3e45ac1c3940323061b9c9fe9029028605ec52a537d8db24df29fec07b099a141428f856f22d645fc9efc6bb27471b5437b427584ea45ea27ad37d205109d67b7917100c2144c36b84c504ea172c27b93fd26ba42b41d0c5e3230509d68af83a1227e45c427a8f6f274642b49ef9399274642b48af83a1227e45c427a8f6f030a09d429585b900a6070c1f0918084eb018428982fd0c1a16e413a90e522d6056401a8096a7bf144c17e93df04eb018436b82fd070e1eac44287ff27064df48c183f120524f04216842f04ea501623c84bca74745c47b7935d28094e6e39686cb27350e868b884f51ede018428986d7098a0bf4158915f280e172c27b8851110a205ca0490ad00fa102c21782e109560d2c9d183a0a81345c436b84c51ede144c03094070b9613dc9ae93fca7231ba49c85407a2be460c374840d27fd13d67b780610a261b5c262820b09e9501603085130dae131427ad3fd09e9500e01a82fd113222143d593a3012d4c463d693110ded500698887aca7ff1fdc8c053fd8a260bf442488b30f464f7a9fdc5df23054fbe11593ee8adb15b431e45e7899a01fc2f38504a7f3195c2e1489d916a22722bcc5330c7915d62ba862d0af14fde13282008f6b22cc3da48a7915e229a9fac3170d7e153c9dd53f390220e7a9e0c22927814fc611693ef808a02ca9f6c67301814fae337868ca7d3002c0ec53e7824a02d2415c8c71056110a9f2c49d09794f8e23f83eca7c34eb404a537d855a0bc49be53dfa746026a9eec4c509ee213c45487cb109622d43e2818103b6077414183f103420f1c21653dba7924e92349c69325fd4f661589256a7af087c05945c9808a02b22e2c5c50c4617229eac47b067d4f4e338868ca7a3419c10690e4a79f132c27753cd80da05c40b78fe1205202e41ab93cba5fe4f26089934b10994f1e32c825ca78b115c1be5395907e22d40369394a7874c8c814481190221fe23e4c8b30f914eae265804f27554f062f1840f04053ed67da8098a77f14cc2bb53bda05204e47f053bb8df21c229dcc40308120cd29dbc13707694ed63988462a767172c3a7427b84f64c8a9d8c6a70d5200aa9d7d029275b050487253ab8ab613b29d4c5590aaa18f29acd35910914e9e8bf93a58db64bfa9d1c15921c94e861b38329017e0c2a9cfc22108594e76316868c911f22d44478696a73716fc1f0873ca733419c9cbc21321c94e564259300a7270084080409d8df61c4a04dc09b000202729c8c40d05cd4e3e261803509b549fe110927ea7031cb49c0538d8dbe4b7a9c5d2d10e1d4e26092817aa70f1f5c3f152e7a5ce20fa9c2c25703894e0639e859b0b6e4e029c1c2ad0dbe0b6a9c0c4db22d54dfe15882e6a6fb0d3416c4fb58f5a20d4429930081fb03f48728fb526fa0504289902900f645c27dac0fd1f6a4df67b7917b26f74d7c8c05379846202d27dad0e500b20504814807900f644fc7da917105ea4c1698288b326ef224c37b536f895219f494f535991661e8c04c40fd80b245ac07e8f6f006a14648728141205201e403d8077227e3ed48b890ad05ea4dbc1089358866b0cd41938462a6eb496442540fda2d604dc03a80fd007e419c8af822b016a149c9b9d181266b003c00d873b8b760f840e140fda2d601d48b8850b00e644fc7da917d026e016499a82f322be453c9b98fe126ea02d42939183026e01d48b880731f6a01c4285806f21ca4dd405a913f1caa394c07e84b5096609dc8c0873b0bf64c6a39dc73b0c161a442da85bb24091cee3968601246e108439d52378e9e1d44370929c81fb0ab4261813700b2003c00c8431085e0fc41dd840904ee4c4c2408463064e03f41d6853b0696136491b82dca6eb08c48bd53738986153c26c93718f1620f299ac50b266a4dbe28586f6a6db1aac394536b866e03f429d855b22d600d426c5369801e006435c9368a6cf0cdc9b35369a2fa1aec19b916b26cf156c07e5365a58a224a9b1c34f05b14b4635587368be3133429092d08bdf17bc31585f0a6c31cb436586b4a6bf1b2c2db92d2a437132c90d535d842243929adc033005e3f820edc4c509ee)) (q (ReplayFast.packedGroup 6 0xabc16442cb855e0b2a170c2b105c113ae26584ea89e3132c27847018ec61c02282c4cd0a090f1615a83c48b3313442cc42c7855e0b1a13cc24304f109fe121827e84ef090c13b44ed899613b2274c4cb09d1077603e81dc8bcf1b9c2f346fd85661bf27b7c4a32545040e3af81029cab020492f44ef899649e20d1c42d08f210ba002c00522e2068c03684ef227d394e2c885e895d7078401548a98f6a20f23fcc1710159001600287f922f516f608b802a869301cc158836d05c90d0e1a18449069116be31285768af3012426686cb0be213b42de85af0af1226e0b780ac909305bc09a483f82de4de2400c147256d1fe61ed91828f970bcc3e543db8a4613342ef841c834745ec8af83db0346082c8c18e550bc6103c9e0874f085e19f4a0992988f8b1bec38743db834642b49e883db22f51ee631086250ae50de636393aa86e7127c91442e780e60ac497686e506e60de417341a3834645ea3c6c07305b5068e0d183dba2be460c1ed918089b3099c56b4409906a20021edc5bb07c248ba1ebc0b902210b9e17383a187fe118a1b4c84d115e1ee408841df849603520d1d171000a45ec0d1850b26f645aa0edc5330ac5068e8af917b09de44fc8339171034642b48c08181000a08c436b8e551ca64d7c8b5803f07420bcc8a781df07e20b4c216842f23060f6c1eb84b308c643941b4917f0812076c9ee8267279a40a41b38a5688130fc42e581d70e9e040c56f436986d22be20efc0050462460c580840308120ab4002935f22d6460c01f86bb04621b5c26281df25fe212c45a883f09b24e043fc86c522f9077e0c0803f0d761b5c26280051caa394c1e392ff109622d441f878d0f8a136400681a10a7603240ef47f9800a3954729853b0a9e077e0ef8fe0874300149af83a122d51f2e15687ca87431aec36b930483474604833800522f61bbc8b5803f0d7608c436b84c51caa394c0d184f7109622d441f84d90a761fe41f8842d085e11e41eb83a105e6453c25990e503be3f8412d91830496178c56843a187422baa3fcc89b000a08c458041a3800a45ec377916b007e1aec0388231098a172c3fc83f1085a10bc1029183078e05fc39692370c16166c0d147f9800a45ec118889b16011f2e1a792e48de74b8c37b46ef809214949aa44efa2be001403984ee84eb1b5c81941df82e20cd410341dd8562104c93640fd85620ba413b40898c6617ca002cf6f22be0014030940922e1001607e8f6f22be0bd489f925722f61fe483391710dae13147b785130dde172c27b884d115e1ee407e82f5227e0ac48af8275229e08bc00290ad081601f493482e104ca0d2c1b69029022a022c04486f2800b3dbc9ae91710dae13147b785130dde172c27b884f11521f2c42488b30f46212c45a883f01fa0bd489f81dd00f24dac8148095000a4d3a0eed1710dae13147b785130dde172c27b884f11521f2c42688af0f7203f417a913f056209d48a781df0006001404481dd07e20b841a5836d022640a20efcf6f01fa45c436b84c50a261bbc2e584f7109e22a43e5884911661e8c17a913f04ea453c04a8137275e172c158836d05ca0b8437283f103be09949f6536b9ede03f417a936b227d1fe67b7803101fa0bd489f82b122be09d48a787f9215a102c03e82e106da40a49cb86f3a2e21b5c2628f6f0a261bbc2e586f309ed4dae007807926d64ef29a7d34f21c91bbe7b791710a2603f417a913f0562457c13a914f0dde102c03e927f05c2419c1b693a7006240a4424884d116622bc3d187b926e6082c9f0537384ea453c7b780fd05ea44fc03e82b122be102c170836d20520d2c1018265275a0452377d17b215a1fe4833915f0dde08bc9b953698562103437482e2a6930ac417382e507fe49d238cc65b0e311fe67b7917101fa0bd489f8031041e1bbc03c902923063dbc28980fd05ea44fc158915f04ea453c20686e905c64e9c379c84911661e8c9f046ef9ede03f417a913f22be13be8c182db85624e4207ecf6f0f56141c28c851322d645c48bd84cb01fa016402f805d227e42b4375934881fb3dbc3d5851922d6132c8bd850701fa16e402984ef0d96460207ecf6f0f5614648b584cb22f6144c8b8850701fa178403f940c81fb3dbc83380310f5645ec2899171215a083c9fd8f6f0f5614648b5851322e2141c37986ef2306132c373850500f60204814913f05b61fe445987a3012603f409c86c727563f8216dc2ad05b60b641f88357282645fa435c8bb10d548d691a84b08f571eac8bd53438dd210343fb47ab8f564fec9d047aba7423dbc8af940923061eac9d09343215a01fc8af8f6f0dce103c9cc93688f574e843d5940b110a44fc3ff82ad0db24ffc16d44db8986136a9a1d1831ede4d0c9d086e726ba4da29a1d3a10f5622143ff940b227e4d0c9ffd18307e21b9c9ff540ba2be4e8492bc2b124ae10348c15369a742133413a914f1ede026c04c8137006a00c49ad916b20ce147c2dc928d0a0a156c9b480fca7870ab416d53a1a8160e848c190ad1ede45c4030915f0dae1314a0585cb09ee214444287ff282244fc15682d926ba4f0a37ec6fd27414f0e1a586d7098a3dbc03084f7109222cc3d1884b116a20fc04d8099026e00b4002935b03b64dac132810b2785504613a9411229d502e8c1915f2816103ca099414a82f0dbc98c5415a2be) (ReplayFast.packedGroup 6 0x4d3c5374fe78cda4ce27edc52522d1306e36c915122da2f1697192a296074e543074add91262b4e9629066942719f490947b78ffe485c428889320ce4a648b4436b8ca615720e6c1cd00e60dac05a80b300861eda456cfdb26e2456a3dbc89126d506b60d6818e8c1f00ec92f436980ce48a48a441cd839a407c8c0836b000a0da481380b5026e419c426886515a640aa20ec5b9279d0da620e902e839b00144569181039a0da49e6806306d602d409b81790f6e010c8ba92c3274202cc5098267041a183c58191408c1f018c833884d269604541a6905f22a2453c8ab436986d602d40b88137039a46044568005178a018c3078add269a3f5c36b80b906d12b7600288ad06d646040e680b5026e2f140b8860f1426018c833884d26962b7460d811101723f0c7f1820d1f724fbc8a78fe6983746040e88d0a95bb018c9a0811101723f6a509ca1304ce4d348738add20cd300e33f858a8c1f018c8718fdf04ce02e45098111041a1ed4832917310c20114920860f0b0d2f161b580b502e204dc0e69181115a001485590a3212a3ef40339067017221349a5886502222c2c146858a94274d3c56d41cda3020dac456800500ea4a3c05a80b3026e00b40248043008a07323dbcc03278e2e4a0e6d34f26f6018c3db8a13178a25dc0e6897501723f0c1068fb89427018c133934d039607447e190e1055a284c05c93308f6f018c48f8adb04ce4d347e190eb26e602e41ab87b702252e4e5738c1b03a22e4a9bdd0a91f7a4dec05c854b2701300e5738c1b03a6300a9ffc34d05b100360068112a3030dac45d9180a7f705240a590dca7c34d3c529526d8296099c936537d87760f9a946c073016546061b5800523024df4024807501650dae946823120464a341b588ad04624d049f053ed84ee128425282e0a7c34d3c5e353dd88fa48129e8c49b04ed461e8b0878d230d4f369e690a2a2eb49bc8ba53cd80ca42ac85282f324514f1e2508276a77b0ef40c7528d915a0dac815934f215e4a345e353af80e602c29d6caa503ae2af29d5c3c1031d4e9e3428a78a74b052486f53a1a2720bcc8a45381a702497a998d33124bd0da61b492fe92eb04444ba800da69600329ccc03b0dae497c9ba84f68c5b18b434453718076497c36b9370a72f3ef485590a90dae019c01d937124bd4e461b785daa70721944205381a49e03529bec51522d94dee7de9095049641029b9c065055a412c7e19095030200dc05c878ea6d745f40bc53618d8e076a9aec5bf24354a3613390e6a2cf19f413f4e518462408a1b5c00522ce4a321b2c2b10092132c96984eb0d320b949bf836b06ca10641e0802b0a6b14d40614e4f9c9e394431e528da30208c49465167883a459c1189186a69f19ec13c534da146099c86d5341a14e099c86f53358a964b22349c69325914cc63c4883c915322a4088526fa27a0bcc8a65183a306404c09f8fc2915b49bc0098071115a4c06112822722c14bb69249298a5c74b8c94c52e5a5321aec01f889524b2136a8bad027227a453436c92a3242e224c37b92990d7245a41bc9174a4df4d5493752b7a4f2419a951c065069a1b6416c52998d761bda947c6e30a094a36287915ca5171b5c97f9279a5c2162a937c07122c20894059526d80ca0d3416c934d0229497e2a592b0a4af019c914517fa2fe419a920c53b0a9615348b491750d8e13b2581c6d7160548f631586330ae548be06c802aa453419c36f834d22fd48863389212a413195412e5183829205547d851818a1e45ca8bfc85308120b628bec57522f70dbc8b8c6e505c92c0e97f8add909a2194569c58b0c1f19fc30748c78d0a130245dc60d0c1e22d6328933e916719b499d48b18cf612a490948af96062b741428ad2915b080410284a1113719ec90948918dd614122bcc5210af122361209220910b11cc90447cb8db21f2a07ec24301f9220e158926e8ff3010c3fc488180de226a39dc22f0e7521fe02d937c90fb132c9b0483b85564a3a128c23b04a109ae11e826a84e308f413848358cb648f23b2c7570ec90b0615582c084a708ec129425584760952126c23b0499093e11d824e89af130c26b44dd89861372139c23d04e509be11e826e84db08f413642dd855a0b7227bc4c509ed0b6615682d885af0ab416b47698eb21da23f5c83b0fd51f7e41d87de8fa722343e94795906a1e523d6c8350f591e4e442879290a3221442847bb910a1eea42fc8ad10bd215e45688568f8322b43e0481b9162206a417c8bb105d1e4645d879090b722ec42d4831918e20c20c1c8c703052086463882090cb22bc43247ed915e1fb23d8c8b50f611e2645987888d2f224434b461f9106187a419c8810c3d20c643e861e905f21fc30f44439066110a416c82f08851f0e41884428f2320b422141838f86060a006c79100191e263c4800c8f271e4c00647958f2a00328b5c241278d457e03393a4a29f08bc99a513f8bea4d02872c06d27051076266841c85d30ac417450ad855e4cc22edc2b125d90afe36082be89a313442ed506780da4c02819c4cb251940a624c92409fc301f494547dd84821f7240fc653103d063e122818e8e6b1d8439a430b85660c2a3b5c75f0ed51dbe3af876e8ee31d7c3b842e585620b92171c2b105c5096e120825a84bb090412e42638482098a167c2af059d0b3615782cc8593))) (q (q (ReplayFast.packedGroup 6 0x17849a790d500c60604133897712e9409681291fea0c70cc4165502b80e208940565025a0c61724848902b0a4a148c8f491f723fa00fc833884b24b249dc958860f0a7640340b8906b204a081a84ac2c1231141ae186833123120bbc41d502ba0c61724848902b02e247f4898900d23a608c4835820d21aa4d54377804723d215848c4854b05de305a835d091226240341258ae7159e0bbc12d918909061204834c047058d418e83191fca0cb01240585063a3fe1454830d1e926be480a2e4c04523fe08b42e491f700ea410629180b28b9347fc7eb903d00ce172409b817123fa44c4806850f20c246849c8904122be4802830d1ff0b9247f42878fd7207a05c48069131026e019c83390418172212c42692592696044413390d50dde183c8f4502f80e602b22e4d1ff0b92474c8a792028b9347fc11685c8a04f49dc1604fd782de01bc8e98fd7204e02b27ebd02f23423f5c02382ef231140be8e9816f00de0db4170840b080a409c0568011026a40b633d929ea04f08c48ff4fd782de01bc8ff8fd723d2012429280b09faf47fc0b790272056141c29191f723fa1b5c7eb502ba6f2474a813c88123fe409611891d2a04701bc056501f8362120432d92049fbf010435e86f7112a496493b92c9257e14ec18693509fb7148c8ff4fd7808605248064fbd8a0e147c94c91e88acf1b6417a82d88ac3158431285669f731b7c036834f22fd3ec61bd86e524d516f60c285bd265139461bd917082934bb4307400b80160524811878d205d306e1738574978b109425b4b038a761c3a430c03b0a961a4e2c4886310c249649628692915b019c8af835127910b761dd83e4839b1ba41724149801607343c6814921dd073686f8149839a0b7400285070292019c342928a915318c431d857291374dd48af484f86a21c7a3dbc07322f91e562df84f08e771a8c38742dd80160b748ae878d22f10b7600581cd0a46461a086c60f0a960f5a005c00b203e0734086902b05ba409c28390210a4a409436f82f315ba4a6216ec5232055002e16e8005001604340e693fb0e76019c28386d725fe212c4269259269621942c5867f2282149489d86bb0c16166c26d8003007e044482e826522b64d3239dc1cd0a0e0b7439d82f324ad1cee0e6850705ba001408693fb21ba419c42681d990ca076226bc6bf017200ec18b80d7249e4b221f7c34d0296019405c854b02261ed4430858885bb0734858810d039a141c7ed84d305ba49bc8a683698db22f1216ec5070a4645441798c1a822b126c44d400b800a073408a93010015045608a90b10399045608a822504620434002915121ce42bc36c82f324d9045608681cd0a0e4e841b493a100ca141c7ed916109a6148c8a686d90f6e4ffa086c10d203e073428380052056148c2929027204a394458182dd0d76045483342dd82e214ec2a48207066e40b208ac84d10ca212c92c84d70b0a166c33f860a821b07342838005021a3f7c033800b022a450486d934d0dae14940a492ff2276212c42688a924b24d2c7eb811102e2000c958853b0a92081c19b9142822b07342839067109a21941f781cd0a4a141c00290671096131408a81370292460c8708fb100861fe400d90df0e7643b208ac1cd0a4a141c0029067109a21949a5884b24b2019c42786bb0c1e04540b88fbd0f2a3f0a08ac1cd0a0e0014833884b24b213cc033884d26962194292884f0d76131445682dd022a0114056914f21da1e561338794822b4964002860f1f62099c08a811127c20d2c001820d25623ee4831854920d53ec692c9373209600fc958853b0a923ec216ed39700861fe400d82dd007e410439d90b285bb0b747f1c549256122b6833884d2696212c92c8067115a4d0408a81110696000c95890630a92458a427c1d921c10fbe283800521ce05240ecc6850b15002e0059141046244e2005c0ab0416019c2839067109a213c9a583ef001608b411893a5214e4d04830811503020762005c20b21ce42bc0a482670222045400581d983b20b4c84a4fdf821a07340028fdb216201948348fe30a4642ac8718267000a05244548fdf008605c43fc93e10036457410690650e7645da7f1d0e722e642bc0a4826700ea1fe44548fe2a0d30734834852304624572834c1cd0156043400290e7215e0524133934f0d1e4e9a601d2b107af4e0c2c4410d839a141c002807126021fe48c1906900ce0f5c08693711fad04360e684f309a6149c0338005098a01c43fc91830a0e1b7c833884b109a214c92c934b10ca102408686bb0f2b044400184db0b36300c30543d787ae4504292913a87af019c26280710ff2141c15686df20ce212c4268853269610243ca85251fba04341eb47958f2a4582834d069216344f42919140a0d33f6c9808071055a0194858852320d142c603282ad21d63f8a7edd0b10a463f6a858d1730a4245b22c3d06725c2161a7d8d0e9066e081a0efc03f029202e42a581de96072c0c7d850a98946118a831c33707610b760b890a921624ac419b853b040d043692c8065055a09941008203265205fc1f882dd021a1e3c8318fdd007e3ee2831c60f006e418a454c0b91152183a834d0eb1fbd1e5603882250ff23f8c05c811104ca0804994817f20d200dc3ca515b80e24ca2200c401040943ae26180b90c1e00ec41e87b50f1204440bf93f6a12b) (ReplayFast.packedGroup 6 0x1a548fe47a99fb6026234ac02f0daa05442eed311012d16fe1b281d91f5509662ee85d70c7905fe1b28fab02fe076628d91fc82ff05fc8c486bd24021b5406982592622076212cd24f23ee0d947d5805d00be43543e491a083b349b406983651f5645c404b417fa4da034c1b28fab02fe40f402d926f02fe40f490086d501a61e8c9ab926b114622648dd86f70d2a213a0d0c36522ba3eaa0bfc1d9009a493c8fb84cd055e01ec05e802b02fe0964848926d01a60d947d58f1d1e3215a42df91bb06624c7c99782490cb615742b690ad031a0f1c86a805d041e02640d087c70f5116fe8fe80d306ca3eac0ae8a8c83b3096409b91fd01a60d947d590912262084c04d81d90f4d096602682af24da493c8fb84cd24021b5406983651f564b7481e80bd00f600ac0c290d500ba45c404b93571132096494c85bf23d109661b28fab009a493c8fb84cd055e4b7481e807b017a00ac0c290d500ba49b40699171012e1e9c4328189249e47dc78e8f190ada47f412c85890a764c3a8b8d17123f94b76026926d25c64b748dd52e386ca3eac02d92010daa034c1a88143012e1e9c9ab881511320e7c94c830d23d242b41f19202a5bb0d947d5805b24da034c935926f8282025a935c3651f56016c02692010f46485c93591a106ae159a936d1fd24da45c40698a8ca2e30d948b88faaa4db00b41b28fab0066462401a91e9006242442dfd2030d9e16fc1f184f101de0b3a927c3651f56018490086d501a6493c02791e90d764c12935cf1d1e320ce619c91d2a49f493c898525f8b7240ca927d1fd06ca3eac03092010daa034c920924f02b64bfc35b86bb006221348f49203212221942df85890a7613c2927c3651f56018490086d501a6490496f86b70d7a05748c490632375490636a9304a453014c9ae518786260e7a2b6c5690ad913d636e84f4a30721943d3518187ba0b328bec6c3259145e63619334a2ef1b6c8bac02f02a24b7a8b9c3bb083145c60ad9130a2db02049a4515f8dba017c0a28357012e306e97882d881a7480460d80d2a2bb084c8985041829a44c260dc00f06ca3eac17a82fd05f646848e991bb23120154028804d23d242448068519183647dc030904121aa102c170834b06da40f405c813927b541061b28fab041e0fbc8fe4c1b86ca3eac17d918905fa46ec8e982f523423c7478c86eb26920cbc1ec82c90d9a480a069d20106ca3eac78e8f1918364034069904123120bd417e85132342474c8dd915d23ed41061b282fb1f55034e1b28fab2082022c105802f1e3a3c6417a82fd05f646848e991bb2312458400d808100fa01e48fb90d5207a083c05c915f2122212c1ee87b1058e06f4186824901a545868a793490d320b3416583d3064a49d4231840505c141061b28fab1e3a3c6482091f705ea0bf417d91a123a646ec8c4915d81021bac9a4914f865e0f6416350eb8dd60b92820c3651f563c7478c9041207a0bd417e82fb2342474c8dd918900f20db417082e507fe101434c90e3859a0b2c1ec9061864a118a820c02f02721eba1f7c6db00c200bc0a883ef25fd306e1b28fab18360bec8c44141828244c23d7c05b0f5d3f6e108913098370d947d591d318360bd48d04c1b86ca3eac78e8f1906720bf48dd433986720cc4165933d0d321a6c1e9934924ea0064171830b080a118a3d7d15f07df4b7404a43659e3a3c641b291bb23fe474c11883ef00861ebc7ed852305f20bcc8c491a100e602b40b58c1b06730f6419c4fdb8f5e0fbc02191ff23a608c41b291bb016601cc17991a08f5f47fc1f787af23ee01d402191d3046241023d7c6d706ca46ec83087af00e601bc8d0903d2546485c449869323f91ebe1f7804323fe474c11880b320c247fc283852523fa47a434990e321d6224a349c50f0ded0fbe8fe836523fe474c11883ef0092149497543ef86ca46ec8068157229e43548f484c30076152c3498fdb207a02e403187af00ea01cc8fb91a10a120fba3d7d14f21aa40348ff91d304620d948dd93ef01664244023818123120aac18987890f5e035a7edd1ff23a608c48a790d506ca01bc9f780b322624244023820d1fb64622349d1ff0a0e148c8fb806b0d25453e80691ff06ca46ec37791e9229e141c8fe915b82ae04328a7d00d23fe1bbc8f4836523764d54023918906860be418991fd0a9615845f551438a96305a8a0c53b25fe4dd4964513ba592492437b50eb95a64682871c51502924034021929911264b148ff807325fe01ac03390d5207a089c0b580aca1c300e418992bea0c347fc35d9060a167168c4368832a1631b3416650af8082409c44a50ab8776127c20c50a781de1582835d277112a1bda3e4d36323a51ed62c89320821f018c3da87c927d2043a812c62b0d113f6e8f482b7237640341a185610626152c5794fd795ba1bda19cc339058d25de9bf82e5059a0dcc16545c98d9e0b320e5c1cb0f110d962e48507204a46840398fd7207a47f48ff8365016202d40248043044e47a42b0900d226243549f6854b027e099c53b43658b9205c41b2851523d10d968ff85c90a0e40948d080731fae012437780b30462143c1b291f70bf222424bac6cf059517262e48fd7204a1edc8d045c9a04a468403985c9201a010c0b88fdb016117267eb903d23fa04fc81291a10b92424401b80b900e644c48ff85231122)) (q (ReplayFast.packedGroup 6 0x4f6e337868a8fbb1f74902804b01be069401553cd904a1f929e4c2e31caa1c8c2ba53b98dca0b8a906c66f2419488e0eb819f208d061e0c38ce12446061c67082851a222dbc9bdc48326f534461498d10a74f21c43cf83d0a74b1f7c438537b8caa47da688c7831a21061e23d818707564f946894ab5875602da0c3d34d156a11ec68993e5030e2dbc141937a830f11ec9f2824121c219540c392049a274d3468b4ab5956a127423d84bd1a1e0a449bd4ab59a260a4455a53a383620fa29cbc47b074a4c029cac5910bd54e1616983f6a70303ac12d537b87562ac29b9c77515654dc633585fd0d154dae32886032555462634e9188a6bb08bc955534d8eea34520c3c47b0ebe127433783350ede12ec398818707aa4ee41e2534b901a209a9a0c49709794cd633881e8a4df12949375331833209420ddc1bb24094cbe3828b86a64321b42cf530587524c0624c84bc8b5b16b431e52ed8caa4f72975c3b910554b8e236864501a24b760cf8254a4df048491052159a36180c906c6510d1508568f48214a407217c3ed51ff8d9a0b228fecb4315de0a045cd51f781d609828f4c7d70f9d474e19f83070e1d4686362873923131aac3875131892e108490650f580a20b1a870c655108542e616482c70d32425600782e4a1230a045b7503d8caa0982806c497084a12ea0b2c0cf02160e3413881651f6b1f043f34fb180ba017c03090b89f571b0c8704f1b808e0b2a78bc05b0286024a728c07724291f0e0c383c48d6f0b3c07b81c08b7f01e47d845878d7a00cc3d287a324ee485c41d82c10ace11b418080fc89b300cc0a787f122e10d9633b929e8283026487a809a81fb1b6402f856706ca4f0a069c0fd01a615bc0a04365877212341aac35f101a1f0a0ecc6d903431af437b4141a3ee47f40d0918901a603f408891a10dbe16fc1b28fab00660504898815b25bd068607e80d306ca3eac0d0856f0a2647da0d0c0d301fa06842b791f6834306841aa90908343068406980fd022246841b28fab00be05040ec41a186aa0684848435587c6480a0ecc0311f69050607e80d324de044603c8e5081fb4b740a091d301fa08bc8ff40fda3a607641b28fab207a016c08891e9006a1adc04b87a3242e03f48d0835527860fc435d842d23a607641b28fab207a016c08891e9006a1adc04b87a524ee05041e383dd21290d5607e86d9234107661b28fab022247a428b91fc822303f48d083651f5640f402d8f171e36403496e8111231200cc1a984d903b2025a1a9c6bd00661b6402d87a50f4649dc90b883b058221fc2b393c3077211b41a98355083b20ac4018322822303f48d0814100a64b748ff86d90b720d947d5903d00b61b3c871841d279e14ec8fb850723fa419c0a2884d10a64b7c2c3934b0f5a000c088809b051a44c296ec0fd24df46841b282f51f5540360a08053201a4d7490151bb878e08bc0e0500d81fa46841b28fab05ea40f428390410f464b148ff851f201905060a091d2a1ab1b3c02a82ca9fb7013416541418282424235bc4d9207905061b28fab207a050407e91a10db20d947d582f5006240f402d85bf012e4d5c44c929923d21bdc35b86bd23123f6c90147c98d9e1f22806d06723ed13661b281411f5505fe33b9212821f05ec07f40fd86ca3eac81e817f2376050c06986e505fa16fc07e820b01361e8c898900d05ca4dfc1a583f1021e136486a526d80964e12087c267021d49ae367805512ed40362df83651f5605fc8dd82fd207a050c07e820b01361e8c962805b01024ff48fb437385ca0dcc9bf40fd81a61b9426c83651f5605fc8dd82fd01fa424486a820f15dd03f606986e501fa136603e937f0816474a07ed20301fa0f848e940fda07a05fc8dd83e32312136407e81c30b7647fa26cc3651f560bf40258053201a47a48b885190fea4d5c82040fd803643541b28fab02fe46ec17e80d30dca40f489880fd04221362927c8750b99480602784ea883b147c20e51718d7a4382871c6cf00aa13c27dec58f0c3d3c7640a839e8dff1b5c289803306731af42ee417f867205fa1ffc6ff06150ce6069836f0dca0b8c19c80d306de1b94172800f05c60d947d58f1d1e320bec8e99189080a0ffc87143398d361ca433c87a882ff40f41b28fab02fe07641b28fab00b641048068339231200cc93743399e3a3c6402683388f8f00d404c417f86ca3eac81e805b02fd1ea6251876e82ff0d947d587a3258a034c1b786e505ca02048fb851327f9034e7de87a921aa16fc0bf900d24021b5406983651f5622649ab9041207a01dc8b883651f56034c0bf900d0b7e22649ab87c6a0d71af436a906b21c13ef690080d30b7e3ef48c491758d7a4e8a3e3c02f0f8d4106017805b281d3ef68ff904126ae22642df817f201a480436a80d306ca3eac94c86f723d21adc8fe8055240645d42db91f71f7a4f3a820c7a921aa16fc0bf900d24021b5406983651f56410402c917180be01848d091f723fa05248f491ff22bb178428f8890a08316fc1b28fab02fe403401780d30f8f410404b47a98b7e0d947d5817f201a00bc069805d0f52474c3e391890f4a49640bf900d23fa183c8f4805506ca3eac90080d30b7e017434a92030d6e213a7edc055109d0f8e02883e32161213e1ef82cc8f9301549e747c786ca3eac02e85bf02fe403490080d30d7a) (q (ReplayFast.packedGroup 6 0x134c37c947a902f00b440b889d1a9601240238d9d28c6363c35f839f257e204e93b8812913b0c5c1cf8813113a49dc9fa82bf1b13362402a80491aad36266b280471c99205e31d86291b6235e418b804928e9002622e8453010e0dfc1a589b5005a0024a318e370d824afc3f988150f620e7a004c45d08a6021c1bf89b508960d1431d82450c52091c93e856500121ec60ae814f1b4900260288247048a49f41a5802d048600243d88d8928da0c5c1cf8813102e22749ab93f5012637c4105820f1c1a3a9c70ac40b268d362604b87a7102a0e7c18b94608f6336c4767831728e50026123824524fa1ec4004809b0f4a1e9c92c8815073e0c5c6ce86bf28d24b22004c05d00c2091c122927d0486082c70a800903fe3624a3bc40b1d55362602e800926c651da004c6f91b12002470654778df236647538009862e153c0044e1580ba01847748e1526c63ae23d8c0070f6251b66ce85171b491ec618b839f10261ec4a3480d69c6f00b4a318d8f1cb6053c1cf8813102e22743d8935727ea39340298de91382024c00380d70a9a00124e0c2450486082c1078e4b1c0e102c0ff4087a8da38dc04389c1089611741a2946317dd37fea00809693830bf46ab408785f251dc71b844b08ba0d144da946d1bfe518c12082bf0fe6227c9fa80871aca014c6a7947d1aa5021ea3b844b08ba0d144da946d1bfe1be4a3186c1057e1fcc44f87090a9a20549fa87f5029e0e7c1a7947f28d2053c1559463136a00b4225845d068a18ec120863100a637dc2b88e55169e0324043850720d5021e4e08241169e4d5c628889129022bd40c980870f25520610581f101260174708547f848239a40298deb1c3651f61258b4ea8ef38dca3694631b1e352c17b844b08ba0d145f74e37889611741a289b528da37fca318e371b1e0be436080490df200b4a3e92be9c6f18a431d89b500921594225845d068a51b46ff86f928c638dca3b86c1057e51f63f9889f28f751a4384547986a204f41cf5477809251cc7264e3780920be4a388e4c9bff518c31d86291b62396c6ff8d7900921594767854f05f22faa6ffcdb10c76090431482f7166638dc6ff805328eb159476794738a9e2faa71bcdb1049638daa36c6290c76091c122927d0aca26d4023844b08ba0d14a30831728da51c62a78c56a8db0c5c6b282fd17dd26d6225845d068a26dc225845d068a26d4a318245048e51b2a31d47128c636b2a38c313062e39626efcddf06a20d3473d4ddf8c7618c431486371b8e0d3c6ef49b5889611741a2863b0c523a646ca85631c8e0c744da854d1d2551be734834d1b9d51b64e1946c936f091412389b68f17141c3c5546d937e00aaa35d2f1012d26de16582af0d3e00aa4dac245048e26d44db802aa8d351a42a685491b3951a66d2854f1d85519e17c82f31c85519636b92dea8c70c546c754619b6a1b34a2f8d9884db0744136526b8dd60204935545f87be0b22a2ec0d104a5516e15982b106f951663219330a8af0a7c1528a5083f707d40fd802aa8a716442fb85c0a8a3132c267855ca88b0e54045816883fb128433b81fd253d50ae35286990e79488e321829d14e945ae33b81eb04f1344633b81eb253d022633980890af529d623980cb04a524a64948a69050e29d2494c29d05222c9a480c901052624a20c3c187178e488c6888ce0870b19e43b74381870a11441c041b3836645aaa0ec4812855488e0c38bc724460a14670535d8caa1a32911d42116dd466e32a9224a1eb1e0c68a509181da09720c3cbc7030e42448cd847908fa513c6288c1d16de328415c92230d1e180c682873f033e459487a907ca44711e4650847d16de1094664868f0c0617f411782291a0a1cfc9118d0aa3372f1c8489445084e4d741418c1d2336514405b519b869642445e3944f288a515421394530bfa403466482d30e9e342c0eb90c7283a466aa2ac49d2879514e347944ea6bb4d745b75445a6ba061c5e39091288a513c6288c1d16de328423982b9201a4c143478cc918f6180c2fe848f05a60ee46828d0b033e075c1e583f510422062a22d35d178e51145b7535d830e4244a278655240a4d7432a9205036206bc163825f18a2307465082b90e7e4592a28cab1075231eaa27cd0f289b1e0468a544b884a02daa24c6e905c5511e3bd8d16a88b0a0c55854438b2a063aa20c4ff267550fe23e900ca87b11e421384baa87701e417054398bce224420b520d8c064832a1bc81b079950d624e84baa86719d494d543188da0ae41e8542f8a72030aa16c499075212daa15c1b104b550a636482caa5c711cc97187df1186504a9b6c6a526d9509e16f842ca84b1cbc2cc54238caa4faa934c40b00fa49a2848cbc72846424458548cb8ed2232c1395423978e508c32a934d27d6345aa11cd0f051a2c2a3f4c7e906bd508632a933ea83f19e494d50c5a18a4664a0ec07d05c1203e36482c88fd31fa440748c1a826230412a531588fa4c52a0dc4410799506623e84baa82b03b492854138e0a192c3b254118a661572a07c1910b415036335868ca7ef14e49fb4bc5892e2f12a05c12506f950261d584bc830f061c5e353ff884e02da9fdc6530d111c9e07393fa894f0c0c1d381250e4e129c1c153fb81b600aa9fbc11901854fbe36393cea7db1e7c43853e98caa4aaa3eec6550fb94f8633381d72455) (ReplayFast.packedGroup 6 0x16c70881cb1e2d3c1e4da8245048e3c1c93e915ba2b6146428d8ec2a2b735b428a8d649e0f26d4187824704863c1c6a58d791aae35b418982f922e2055c3f9881528f20e7c6a6834b02fa04d2783c245048e0bf428c851b0a261ec47618ef31b4a4d6c77d80051dba132c18991710fe61fd440a9357073e0d3c73882b122ba00ac7088053113a37da751cf0727be3b1a4dac30f136a1ec417e817d151938de2fc85049bff0dec7214d899bfe4a6237fc0610dfd351e0c38d52989f18ec3188570915b02e409e88ac9697019c9e549b59a9626d46b2830f22b635b2579c6c90e1d2ba617c9170936b352c187800708ba0914225824724fa0cfc6ab831305f241ac6bc86fb13692a4e2ef9342936b1b1c2658245048e1c4c62889bf09c600aa3c6c6fb25e5135e1778e46861f0c3c26b89b51aba011c72382ef1d0e39843c68ea2936b0bd47438e6105b63a8a26bc30f09ae26d46ae851b1d2526d60248e8b0a2a3a4a3a9c2450486178410044d7861e29940168e971b2a18ec120862909ae012402380451d16391c6f68e930abe183c2a588470f2e0b04743823115d2066459e44d7861e29944da802d1d2e36546ae8a9309ae1d4c74344d789ae025a532c6bb0d7a3a2c02a8e468ea71e9493b8ea314ca1d4c5798e9f0e5a0f7c39e4af3805a0904723805723760b023a9c02d00aa391c16083c70ea63a7a532d259005a166c26d8a651d152a4e122824300c2017c02e8e8f1cc2382c2f0820908263a8a4dac0070d8a3a7a26ec06100be01747478e6126c6382a187c30f1d2d0c6617d8e872302391a187cd471b2a001c22e82450472112c1238e9309ba00ac15782b10d421abc19f8e471cc200e435e86d905de26d454986f7112a224c44c9277242e4d5c95f82c106320c3c53293ef25a6147c6ae8e8f22ee410407e4a938d42141c9e78a658b6e3a7a4dac63b0c52035226ece931b2a18ec12086290486132c745855f0a96253c4bd860f108221942a585151c3e055415fc2870b1903562af87128013091412393b0800f26d400480d51d1601540248e471aba0bec4da80091d32365406a8e8b00aa391c18e80491aba00b415f87f30fea1ecc9ab8e930a9a054428d80d7000e025a06ac0091b2a3a644da86bf0a9e137418e8e47008e357428c80511bda011c6ae802d2592210442387b30f5a299406a84d7829a387a06ac095000e135c06a4a6580a237b40238d5d0426387a26ec009089611741a284dd1d0e3a7c40bc6cd28bd1376314863b09a615940048d951d32153c4da802d089611741a28e47102e357402b8e8709ba0f8474f44dd89ba08bc74b44dd8a9e090c5d086bf04822bcc0e0859b09ba211c3cb82bf01220bb46278e6124d2382c0e88c550bee3a5a40bc241169601146f684d78496387a049c1570a962a4a004c009089611741a289b501263b2c40b8d75008e518c314863b0aca36b45328ef70a96135a532c009136a205c6ba80471cb2024c7658dad1e1e0be483585151ded205e00489b501263b2c6d6802d029e0bf428c881714ca3b942b78f0f0daa052477b4a658a320bf4a324817801226d40498ecb1b5a146417e8ddb20821e9492c860f1ded024e6d6802d00aa012402994631cb235d46fd82f7029e205c782889d1c2620ec3f7921714ca0504049851300be3b948ae8e7694cb0914121820b268e080475a83f10bc2102c77290e51ced227602e820f0125205e6d682f70f4a49dc8b84193817204f406b4009889611741a289b50012064c18b863b0c52205c2b18d6d0a9a055c3c4481783260c5c1208049008a205c6c48df11c4e092c17c8b32902f18a431d80490aca0c5ca3844d7808e2fac26b80a71526519c09e81570222375a26bcc4f0dea2faa0c9c02d1a9601240238d9d28c6363c17c883b0fea21147f18da48013064c4da802d048a091c6d2815d001249f46ce94690d7e145c1ebc3d7259100260c98da502ba135c6d08085001226d4016844b08ba0d1412094631b1e1b0417b889d0fe61fd440a9357074615bc6c281771e2e299414b8d8a89af064c00489b5005a205c6c2814309ad205e01688171b4a1444a3082f11c6d518696f86df1c6f04446c8489da8c64afc6c7481782ba369226bc0610d720bf428986d70bb9064e0a78317010a00244da802d089611741a2863b0c52158c26b88170a9a51a476e805505fa001415591710fde1fd49ab856f02ee375c02d81931e2d205e31d86290ac6053c18b8085089611741a2878889af18ec3148563029e0c5c04289b5089611741a284d70f1305f454944d780c2053c2a6946900aa0bf437f8004832700b41208a9314ca23742a694690192014c3c481931bed021e2a784d68013002417e80868e13228442292c8810f00244da808709a6205a043c7091a960c5c225845d068a114c04383830c7618a42b28d650a9e0494a308a928e1311742298087070604944da80090e12205e17c8d888e1311744da804728c618a431d80490aca0024225834505f2363c2a78a9302ae0012004c45d010e0d2c4da802d08960d140048817113a362418a86c1257e1fcc44f87091af2012476747099b121b0418a86f90e1251840249468913b112c22e83450696205c31d862909a6159444e8e3728c3352c0ab8d6c9c6f011c6c781531c31227635f802d062a4afc3f9889f113a51cc6d8489d8d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec120824302e6354c133880114c20be41258d571a9e3c1c6b048eb861a23aa494c1051151242e082813b048605cc6a9826714e5020e6b884f3020a3574049845d08a635641be8083069a352c09d8241048605cc6a98a6714e6092c1408d4f0446295a475c3132852355a09dc8eb0126242c6ca814d027635740378dca921705640a981471a9601bc6c248eb8126387c6c5813d029e37040378d5291cf090412188d111aa0a14473419380821b0c0c98faa8f6724a455344099d8e142c770430f8d3e1a8401541df869a2632063c7531cad024e06380931d5e0b6c7804193a49a4b22049c193018e0ac44b281df0126035628785151d7d024e0ef80c701261b94172834b061e10240ab871b03260ac44b282d101aa3afc8dd86d700ce1fba06ac247048a031c15880d500560c3c04981110812055c31d8629032625942af854b02f223aa06ac30f018e18ec3148193056225942af840902ae11742258047067e043406a41df861e031c31d862903260ac44b2855f01260444204815708ba09142258247099a00ac0238045067e242c06a860f1082211c3d9879715d237146f481df1c310356023824101aa253c4bd8be89217145406a894f17dd102620480c68f7700ac26685728813366416d8db8812718ec3148193018e0ac44b2855f061e1174122844b0482091c20480931b4a313c26690eb00560d2c023833f000a0be45748b3317d61fcc0668f1c8127064c06382b10c76091431882470126011c4854093861e064c06384090c7618a415889650abe11742258453067e24ec0168045189e43ac1a583830f76055c4c581250125262e726894f22e2204c57447bb9b3a14543dd494f85f2393249dc63b048a18c4123890b805613342b84409861a248c48584089247011c4db490b8562259406a85150562259406a8245048e499449d84cd005600b402287bb02ae152c60147bb8482363c6d88d870d860be436a92e527be22546d492770a460b040cf8b3a88133694189800481ab242c6ce40c783260c3c22e844b08a6091c1218409067e031c49180d506fe313c09a84cd28ce09141238be50f76263401547bb8c7609043148243009202942af8b8b166a2fd457080d10502362a06ac0c701aa112c22e8409067e265418787bb1bee368449d815715291eee063830f08120354a3387ba92830904121894e927718ec31886290c6e36841898e4e9247031c06a844b08ba102419f899503260c3c1a594671246250449d8e43069e396a49dc3131276262c7348e7b0a2a41aa4c5c34f1d9e145436c8148928336441a78db0927701244c549238486091c09a87bb826e18ec31886290c6e15bc6d08e4f1c560c4c57487f3102a12bc1d140c788961174204833f132a064c1878923018e044c1898ae90fea21143dd860f28dd1eee4df89648227390c1a68dc4818f2654187892302ae114c22e837d0896102419f8241127626b44a08313018e390c6e2806502261eec3ff8e4328ce4a8a49dc995061e248c229845d06fa112c204833f0326259449d946717ca0c4c28a8e4c92cb091412384cb009200aa49dc995061e248c0ab845308ba0df406a844b08120cfc0c9863b048a090431482470abe27dc015946712f62fca491c0d5081226540c9830f048a091c6d08d911b0a363c26682eb127600ac0248d9d12460da249dc99508a611741be830f1b2236140a5834d02f2237a491c5151b39035606a844b08ba102419f899503260c3c31d8629124625942af850f28ce055c1208243127625ec0c391431c4d25ee0538a63150e034453e493ba8ce0914123893b00552596a338245048e0124015850f127724ec4b2831313152596a33815711e2090412180ab1c32253e48389390502258a49dc243030e26cc1898e18924736446c782eb0a1e2b740ec40d588961174204833f000e18ec31484cb0d3e1ab406a490b86263932204c1930c7609143188247055e011c01584cd0ae62654123824524fa18ec314855f055e064c023802b13ee0c3c1208243124636746c885090812362c0c380ab05e624ec4b282811215102636f806d048e090c09a834b25fe214c20482f305b1248e1238245055e011c015927d12463a9c25f8ed29247055c12082430a961424475894f12f6283c0558923133a0a046fac2f31c3527de26681930896090422982431b423afc2a5894f12f638ac1258281050a37d449189f7045612da934c2af008e00aa6fbc45d08a6091c12181350ade0dfa4cace71061e0bcc0c98007048a09042298247048638bc6fb82af0d92011c01582cd127625941408285121648fc4ca4df79b4a064c187845d08960cfc00283131bee262e12282471312262c0154df7848201146fb824b166549962798c4ea4330bc49c651bb9d9e373c0888e68a30f061c7135171a30e3932783c245048201441ee822f03793bce01780351b390e2e1c58a949c23499438849b58db64b7a06bd2af01ad237690c82d88fdf02e49e547b18486351a0e5cd690a1635920c9c0071e0e1bec4da830f08ba0914225824722b61b1c93e833f0396352c6ab8d6d062600e417c91710a1e1fcc6b487b30ade35340c9853b0e2d072e225845d048e09144da915b24fa0cfc7838507061e090c17e851b0a261ec47798da526b6001476e82ab062645c42b7928f0fde1fd40bb8dd70bc24d5c46e8a710172) (ReplayFast.packedGroup 6 0x496493b87ed020245f426d82c10096151c29e846d1bf616741e4819d033e065c3c780bb02f638cc1c3841d064609a440182a90d0220c2505c45d08960904123804302e20d04080497583aa032472c863b0c620bdc1768e991cee02043f848dd8c5218ec2ae8ecb03aa376c0648e59000e36b422e844b0c6224a4986830d0682003c0218d75028a145c02d833905da39dc3f8d17b0aed0ce636180410fe24afa0eac0c91cb2001c6d6863b0c52091c12181d51d3205b4494830d12ea01ec19c81351d9615741a5837106da0104361930d1e1e39dc02186dd1aea0bb402f88dd257d25d60038dad03aa3a640b680c91cb21a540378d7500f239dc1768ee503aa3a640038dad02da1a540378d750a22032472c80330dbe4b7c0ad8e328d2b18ec3188247048604d41b885708673001c6d6804f0996075474c816d019239641228247048601ec09a802b06da39dc17789a483ab03240038dad08ba09142258247070e0d040ea892902d635d434a807b12ea00ac1588e770a36017c0648e5905ee00cc0038dad08ba112c1c38341125204dc19c49758d2a032472c80071b5a11742258387068224a40b58d7505ee38cc09b804f00963b2c6fd85170426026c9ab88990ade4f7c78746958192001c6d6845d08960e1c1a0892902d635d471981d5048a091c1218ee50a22061c34a8e77056201e4015804f0a551a560038dad08ba0324225838706821a54494c63b048218a412380ff01f2013c2ae4695819239640038dad026e05ac6ba80330a2248620eac2410c52091c00b9451020103260038dad0c7609141208629048e0abc02680c91cee1a540ea927d00563b2c2ae84cd261a0404772813706623a64494816b1aea00d490c4929800e36b4123804d0c7609140ea82af005613de26692fc83ab001c6d6804d12521b3c0ea8e1312ea418c74c41d583aa18ec3188573000e36b40268241048e13dc74c816d066203e227bc06f1aea032473b869502ba0bc478c84f70136084471944f7819239dc0ea8ee50d2a01bc6ba82f11f723c3c37086df00b21e8c90b92c5278613dc1f885cb0fee3c4a4bac1d51dca1a540648e7700ee01c46ed8d7505e2495a494c0071b5a0134314863b0aba4c340ea8695048624a46ed816b1c6614ac0c341d58d2a032473b80071b5a013431d82410c52091c03a807b1aea376c0ea8ecb0aba04041988e9905e20da20eac07b1bb601d46ba8695019239dc0038dad08ba114c0ea83311d320df41a682f117e6147c782469597161a5403a850f1dc91a560038dad009a0abc122824724fa00ac2668ecb0a123b92064c63b0c624ad406441d5809a18ec1208629048e04044ba855c8193001c6d6804d055e18ec1228631048e00ac2668573000e36b4123804d0c760914157802b099a18c40888570800f03145058ddb17d203240038e7681932cd46ba82d114fa1a541578b351aea05445058ddb0c7618a40628563048a090412380c924fa3b2c2a5899d167a00ac0288ae11c650326017805f012e1e8c96292170f4a0ab431d8629018a158c120824300f601dc7728e13098a1b7c87284f703ae07545ca8b2101921e3a34acb351aea00bc0a88a0b1a9208e472c851b05f61af45f58e7700be1a5404b84d90b0d2fae5058ddb018a001e03c8007141f0db403c917b141d2fa659a8b8b8a3635d259dc2ed012d2cd65058ddb0c7618a406285630c6201bc424800706e20db47878e770ae2133459d8ecb15ba396436e851505de052256ec245048e49a2505ca0b0c762b746ba8631020a15cc2918f04941718ec31480c50ac62b746ba8631020a15cc59d8ecb0a9601d42668b351cee09141238a0b0056011c72c854b05de145460b4a0b8a2a282a59dc0750092259429086a109d92cd656e8d75020a18ec062863100e6001c9c8857695c3092c6fd4add820a18ec062863115ba2b84959809295c32b74082863b0c622b842bb4b3388160b82570c1050c7618c41b789f70ae52b7653e851b027e016c73b90410f4a1e8c92c92c520ce3b94017863b0c5203142b18eb50c1e3b2c56e8a871cb12b76314863709de015436790e30a3e2ab642782cd07ba170a543c2ed0a360ce636c833894fb0bd473b4a7382aa1eca424c247048601bc424800694cf4e0c9644a578d720bd437b4a0f8c7618c44fb85709317456c6c48ec292df303c5a0828517311ece12082431316090412187b2928b29e41408a6a92331dec3c38aac9203144c74748fb8482090c480894511f60a944ab490192022464140896e92030a5c48049f7810243aa4dbc51b0d7a0bec34a49958a1e4a2a4c5c98b14c20a4c535498b853e0a1453c497b9bea387a4a7c2f505fa398249dc13b0896114c4858a8b097a1e1c541490b8c6218a434648eb95d22006409839e8f1314448bb439b869e4fcc27a40838126020c6a6807b1ad201e46ac86df1a96357409d801d05e60e6c1a78d791ada143c0a48d811aca1b843c486fb10fa35f23c4cd6d1aba352c09d863b08ba112c31483451aea158c18b854d0f110e6e6a68d5d00f23564179805900f635a436f82d90ffa20544008d75001e090412188eb073624ec08e8a6f1216298a49dc24104862e2c59a890b850a354a041c093010635a403f8d511aba02046ac834d08a6041422e837d1215200618b839e8107024c041807d1aa235c40828d4b1aba)) (q (ReplayFast.packedGroup 6 0xcf441d8e4689af090412384d68af701840038241048e04dc2bd802d006a03ec2ad8e8a8af704dc06380070482091c2bd80fb01f214ec2ad8e93061a0cf474592b11c8e211c2cec797107515ee09b86d7018e09040268e470af6013c7458a650dae45022bdc0ff061a20ec96392fe8a8f031ca3244f78ab63b0a0bbc241048e373c0bb8dc489af00b401a80331d16391c0bbc55b067a04020b9c0c7012605dc0b9807909ee135c2a38d911cda39ec8bb8e708a8f13dc0bb84d70a8e3bcc01780311b72361c6cc939b1b69151e36c809300b204ec06380970f46485c2b38547069e4b7c7474547818e1b6409d92df1dd113de063817709ae001c37d809300b204ec27b86d725be4bfc779802f109a1b1c6d288651606162227bc0c702ee135c00386fb0126016400e801f0c7618c431486371d1e368426c8e4f1de21b2437086b51de21cb477644dd8d764b2226bc5130a363b720b9c0c7027602140b98a8c82ef024c04280c700f605dc49d43539cf64f7c73443199ce20d346eb40c7800e0d4c063894f09ae10740498081018e135c20e8093129e01e418c44d785fa0bec7234319818e18ec31883190af5031e06380831aba107417c8d568633253c37284d71fc20bf426b89011c163a3c26e82fb0dae391c97f86c9083a214c049813b1b2a1eb4007802f012a0c641078dec89af0bf4743441d809a107222cc05503bd0d4e00380c706a618ec31481df0666013402a84f686a718ec3188269141e1fc4318863b256609a613482f505f6390a134cd5905de355a063c35304d2031c31d86310486151c9c88459030e16742b886310c52133429181970d123abc02180a714e6366222cc0730562259426b84588b3b114c22584ba8a8f0d4c15480c70a8d12de10f80ac88b33aac2858ea686a70f241a9441d8d920cf416543538126010c22c8245048e0d4c20e802a86a709a422980c7089612dc31d8631099a0d4c473878f0ae50d4e120824306a5151e72582ef1cc909a671180c78c6218dc12180c7046208941e4826905620b6c4b285ed0a8e224420481871c79151e15882db048a09041238243015602a4004802b26fe109471e88e706a70d4c4b9829b126d0d4e141828f129109a61e48353099a2b74063823104d10d4e1e48245048e16743c7854724fa1a541a945478792031c118859d0f1e151c29382430162061c02484088f1f05ac0b780928b3b0f2406382310b3a02a413481df08b2024a2cec0c70a8e08943188637046217ac1e48245048e090c0c3840924fa1fb22a3c97b0a8e0aa470c423980ea22a2063c239018e167403980711c120bcc705459d818e08e40498043001211641a98fe11c0e0be47054459867a248a063c239048a090c15484591c0e01c410081ff081e102c3fc8e431b1e001406385cb0c7618c431486371c9e17a4287806d0dde4e64726445988b208e4039807105de382222cc63b0c62167422c863b0c6205bc2b9459d84721e3c3d987ef08161d4c2ce47ef8c7618c431b82ef1c124e4416d85f30bda43ac29193e70aed1ece12286310c6e090c0ff82ef1c120b6c9ec85f28f1f0914121820105de382416d8e1689af4e4431d863121d60db42bb42a9808e077a11cc2a904721bec3c7800f0086024c31d86311216135c05a816f0aed1e3e154804304721bec024863b0c52157c6c58e271c5e242c2a5863108a61dc469186818ef634aa11cc2a9047218ec0248629008613de2af871489af003c0218093008a18ec31880a70f1e200c29184598d2a15ca11cc2a9001e011402386310c5213dc3408459272e1a34172884f0f1e083411c8dea88b302d4283800f0086024c022804700920ed41a584591b1638c42918e2b0d2a38bc03586d71b8204fc3f744598c76112c120845904864c4c3d9925b09ad200e1068df88fdb1674005478f8486090434893088d031a64154804300924b0438744f78552003c0218093009218ec31483ab0abe0aa402280470896116426bc70f0d8a4bda134c2691ce90aa60e4863b0c520aa426b88810d0202cc3fc80ad0f1e1fb4401855f061e1c4c1d38247048a02cc004862905ca13dc01586311152148c34488fb109f151c70c44f78c7613da187c245048e0c3a401c6310c5218dc29289650a4217ac34482b1001623ec2a347ed8c7618c41d58715258214842b9478f848a091c35686af00551a0603a84d7110222a22cec2ef1ce9151e1778e1a89af0f2426b453d80de22a226bc2a9015a024c0b583530c760914318824705621eea20ec2b106a50f2631d863125710d4ea3384d71cc10aa631d86310d92077c165833d05510ce631d863105534ae4049426985de395a11cc2ef1bd1077e199942883ab1b344274007800e3bda064c50d25fd02ee2db873c800f18ec31881d50ae608e40038dad0176013c26581d51bb6032472c845d048a114c123819700ea39dc01582691d320df417581de84d302ec0038dad009e08e42908247048a132c03a802b0d424f3c004850502e202bc2fc8f048473001c6d680bb009e132c0ea8ddb019239646a482391aea00cc0a2805b04d225d40cb8e7717160d4c04b426983aa22a20cbc245048e0ac4040802a8177075445480c91cb23b2c3618041098618a431d855d03aa376c15580071b5a352411c8241048e237409b8a0b1aea145c02d8975012e0ce43d287a7061a) (q (ReplayFast.packedGroup 6 0x3540c38e1f0f56035404980c7000e18ec3188573024a1fbc1bd47ab848618ec31882470ae61e3c09a40d581aa3b742858ec286731eac2928797067113de31d86310f1e13dc2b84797801e010c04943398fda1e5c19c47ef8482091c3f7479781421e5c0494339800e090412383390fdf0cf407c47ed8672141c063863b0c621e5c20992db06f51ece75f8e6924ae373a1bdc241048e03ec29d80f9061a18ec12286310c5218dc12187b300560dec35d83531c9e001436b8693112623d42ce932315a637fc2b8437b8c7618c41218ebf1c9a1b5c35e86f711ea224c3a98ad3264639a41bd85708f67090c15888a9264605ce1a587b30d7a0d4c75f81731cd11ece31d86310c5218dc7278e4302e701b40b9435380820d4a209ce471d16010420947978c7618c43cb47ab80b2031c00382410486020c29586c7009e156c278860523fa354a3cbc16b0ae50c6618c8e928ea73b0c0a58dce8b3b00140a58dc48af7010436192be89ef091c121837b00f204d226bc01f2605104e06380070482091c07d80f90a760c3419e8e470d860d4e964924d257d0afe14f8293159107661438acc82e71b7c8bf4059810a001c0b980590a0e05de1bc915a821f0abc026802a80b305cc04280c7000e0904123817700b200b401a803309ed01660bb84d702e6043c02c859d099a076202cc17309ae05dc08784cd00b207660cb804f1d85016626b8177021e01640638245048e076493e80051df63a4c73886bd057d076673481d900be3a2c6e78143012e3a2c6ef835280b3031c02c80810af5043e0bb84d7018e043c20980590af701ec749857b1ce1104e087817709ae104c2cece7100be3a4c063856f0af7375c0a1946b10fd104e08786bb09a605dc26b80c71d2607646ef841300b60d4c2a3c143012d0d4e3d19357242e22642b383528827371c77d82bf80be1f2a0ecc0851bee3bec09b86d51ce2017c4c5410f82ee135c0b9810f03b204dc2668197009a031c0038241057e225492c92770fde03fc186883b000907662b78e930286375a087c0c709ae13340cb81730096013435d859d02ee0214003824103b21e9492c92770fde0afc2b7800510760c3408741d9899a065c025804d0d76167404b81d90ade0afe9ef8efa83b3016c6eb417789ae05cc063854702ee013c025804d03b20afc209856f0af61aec2ce93df1e423ae49ef8f1f15263a8a2cec00f112a226492c927726ae136c04b809b00ba082c2ce8de50ea637e22cec713138115ee1218e4d1be21af476786d50dee22649ab809b113a3a9c1058e151c19104e02782bf009a13340638007082639346e786bd00b6025c9ab88990dee1b547698ed90af63b3a209c04f057e013402584cd010a031c003824108264ac429d817b01fe0c343cb87a526ae49dc44c883b27be16723cbc0970136016c6de82131b81104e12188470f5a025c04d805b00ba082c6df8de308264d1a389c19d0581167672d8e5f1cba15ee37d872d0d8a4bca15fc0c7000e090409b815d028a3a2c6e5856f1d3a1b5494c889524b249dc3d9879701fd07660bb800f09ae076409b815d028a37dc6e541d982ee003c2a384d7018e076404b809b00be01741058e090ea639d20ecc17302ee013402780150a8e135c06393571132076415f805f150d0afe9ab8899099a031c00383530df61b8c73f86c51d061cb435a41d99c9a390c35d86d90ded05de2a384d7099a05cc0638007048a091c0cb857b0a76156c2ce81d9057e025c3d287a324b2485c3d992b11c9a39a4157887f005601ec0bb42bf848a091c02c805f00560abc72141d982e6151c2bd859d000e156c29d84d7099a065c06381d9057d16760038241048e04dc0ae80f90f2e49343d942bf857e025a0ecc0070ab614ec06387a526ae496444c92b103b239a215fc2450482091c121805900be00ac734893912c64ac44208e1b10ca0afa2bdc4d7099a065c2a38173018e0914120824702024c3418681370af620ec3fa9357012e026c02c805f041600ac4a08e1a8af74c3409b8007048e0904080833d061a13340cb80c71c8e390c02f86d90736025c72d87a326ae485c44c887f253215ea2a3c4d702e6001c1208247005a00d401985470ab60de4080851f067a395a2bdc56f02ed151e20e8e4c89af05cc04280070486313c26b8547005a00d401980310af6156c389457b8482091c080833d1c9a37a4363837909e216e429644f789ee040419e87aa8a8f021406380070482091c2bd87ed0a8e04dc07d80f90fde0c3419e88470b3a1eaa2a3c7ed0a8e3b723f7c53b09ba13da3f6c57b018e05743f687a5012e018402f805b00ba374c7368e0f28ee16fa3f6c15d018e001c31d82410c6218a431b824724b249dc3f787ed256214ec080830d067a20ec2a38e4e8fdf021406380070482091c363855b06f213c4080852d0b6e0c3419e883b1cb91fb604282430e2714ac8c3457b800e1bec063800f009e01343f6857b0a7603a4389925909ba3afc27b8e4d02ba1bfa3f6c04d001e031c31d86310c5218dc18680e70e2649dc41d8e4f0a8e056470c47138e261e94425809702b24ff47154713848e090c030805f00b639b46e9837b026915ee12080ff026e001c2a38eed0d8a1c4a26bc0c7000e3a3c030857b09ae025c3d2925924ee1e5c38a87b38a76156c74992b11d151e5e0638007061a) (ReplayFast.packedGroup 6 0x470a6dcc763060e118a6c0c23d241e20246c0882a9a8f19a46a34aeb83ce2baa6dacc6114ae2e02509ca1319112b3607b8acc8f371e6c3f3412f825e4cb26c7c49104e1339e80f8ce6825b04b46c74a93821612445494db1a8764f226d6c2d321e536a640387da9b4b4c8c007931e9b4301f41724d9d8cfa07a26ccc73707d136560d581b900552cd632b8b349b2312242458ba69427042c5ec4883910601e45094d8f824e00aa39ad29f246608121dfc3bf0e69362651d8a3f0d69361e1de802a9b0b06ec6754d8186b20fcc1354d7d91721d92566c65b04c51d1e3a38acc9af306ac0154d75800a0bbc87b4d71a02a0bbc8094bb78916121c5db4d6d87220e5c61d4d6980f20b6a6b2c07926fd358617d80049ab331dc607838f202e355e6078c77198a50ec6a74d51a4fe0fb26a7c2d3071e43c26a6cfaf1f8e43fc09f90169a9705447e34d49877e118a6a3c10b04e1313e34e86990ea1300e90884b097e711fc1e9906097d7013c2784be9804208125cac78319e51cbe39786b4972719e43b54b8b80e60b8259ec44106b52cd626f855c960702fc1854ae187a6118a56ec67d09521dca566c7430d6929563828a5495931e0c64d4a938cce09c2544c10524252a1e0858a7d839e09aa539c4a108c529ae0269062837712040dd4a6583ae199c1374a578c9e29d252ac0cf0645283e2409204941719cc2bb49cf819e51120b2c49102c91ade02586b684eb142413a48618a1221823f8c7ef0fe1035628780d4932b052c4ca49c18db2295a26cc2f909b1265e375916c9317143c92046938dae1a4a0a4c51502910da628a83688e33004438c47958a661e524bac49b2811253e330922a82e70a240b940c980c203224a0c29928b124ee153945684db199c136489d80622272043c13d010d248e24093a2921711bc9984141805e05021f7c51107dd1bfe17d86fe920300e48bc44018316100211fc04f26cd060e11f81828fbb11cc3ee48fb8cda4efa473c66d27f510ee23b843a91c3194c0ed48df808245f246ec4752825196624191f6837719640dd48d980fe4572448c2f3254521fe24d92208db71b6c1a886f90e3d20d6120883490a711f412f41338cf604ca167c6c9059d0c663658318832f13340cb484781022242401c05521591fc633e81030a7a07a437087508fdf126c68847eda8360c7a3eec64d28b91eee326923528b91ece33886030d151ec6323819b08ee09423d4c66f0f511eae234839709611e5e3248a7487fb19341fe4133894a04cc13f45e58dce17942824795a6c2157a3c7c4830fb91d4e07681b28de7189c1314631891e073c13587e70fca2034412921e8ba31744137416784e23ed40b3459d8cce074413745678cf6155e09192128a7b19f4254876e89ef484c0c3443b8c9e094a209c47704a61f7c46187648813196c13043fd819a094a1fdc4a922cd0b3e026833d059d0f262a985570c790dee1fe843b07f50ba6174929e84af012c12b939324d90d4e02f856686731b2419d82ca8633014c3ca42d980821b0c26d42d78cae14cc3da423984720bf417a903084733cec1798f3c821f0914123810e8413177c3a741cb8d8a4e2a0b9c281051a29aa06ac06d2481020e92c84dc80b31bcc16c400980b200246b8808301aa044e037878e81ab001c00480d50472141c3cb8245048e024c1bc8409099a065c015845308ba0df474b8dd91cea0d344ea40d581061e5c00480c70c760914318824701aa044c3dd8243030e387c6e084530562516c4e7834d1c35044e3cb863b048a18c412380ab0f76114c158945b131a250470d8dc1069a387a06ac45d0c62114c31b824300ea02840398071013e0df42f58bf31726072a041c797018e001c1228241048e020c283820901264c3407c87ef0a76156c186841301aa0ac401584cd09ee0b5c46c40d58f2e091c1208209012603e41868007261a156c29d87ef0106141c063824301aa4c8c6fb817281ab08240498797000e1fbc0418507261a156c2098247048203e4186853b018e1174122845306fa0b5c06a811311be238401540d5818e020c28380070f2e082404987ef261a14ec2ad8247048203e4186841305ae091406a84cd11e200aa16bc75300d21672104c0830a0e1e5c00480c7000e18c431b807500e6028c03780710bd6082409d930d0fde156c06a800a8413114c22e837d048629fc52a8a6f151207440e5ce0b1c120d346df40d5848e090407c830d261a14ec00387ef018e104c03487b281071e5c1e480b080d31b0c1a94009818e01a406a80750a4613343cb8197048e09140158093000e0de400485050bc2020a0bbc0ef0e1d020e049879708ba114c12180b102d60df40418e8b1b9e39a47068e27069a099c4b4408388a611741be8997131a145418c406981aa133402c80c7000e090404181770a0e147c6b68d6500d2065c016804d1aae35f436281cb041222549ef8d790df64bcc3968d808413496493b92b10af614ec18680fe8397001c02c80c702ee03542668069032e020c04082b1048a1c9c074871480d3147c6b286bb1aba141c6ac86d906d24a646a68893242e15bc03d8d590db2141c6ae8245048635e43e5834f00d20b5c27c8d5107e208220bbc1cb00b2020c0bb8006839701643d840d580b2001c121833901aa020c1bc81cb1a8d035619c800704861e5c29e809306f2)))) (q (q (ReplayFast.packedGroup 6 0xdf21bacbdd0fb102fe1ba80be99731dd465c4e118d8a384272bc6c9008e0b321b0c1991ab2242a10ac19904290d761b0843d06b93936401887d22c9387e0cf83ce9bcb11bc324819f04a129962478a649b9751249dc877294af11c46e58a568b9301542e44dcb833236463ec881b07950fe60eb866707f24f341374d798026006c05644138c9e104a6b6c3450682352602690b09a8f39347418bf69a8705147ac4d33801e06fa693c669092a09ba692c043275d323645884a5097a0dc40814bed89022fb23b6c76d008e0f920b0c1611a7d318e28388de987711e4607c42109752fb60d88c732839058694a926102c12e9e3828d22972b2c5c0458c2c970b13e45c1c6731bc92c6635586a30ea12a1e3e887e48fd30c24a1747ab8cea1dca3bcd3cd07e91db61f28ef1059507e60fc81f300550ffe3b08d48875b30b41abc39518c105863b68d4717da04dc0b08421075a388470f84230776130425183ff1eb22e543bc8c8b0902118c72b801900e601bc185872106ad1de609b87ab17063f1a0b0cd4702c2303c217461b8cae49ea249cf5705de3d521ffcb950fd105863b68137076205841acc49d280905860b08479098105860b084c0817f02fc1ff41618c361db46a38bed084e058424d8ecf06b2188472d9213020a1de406784930cb6349c692477985c21de409b8f271f8a395c6e587bf17010d66130835909272a1c5c143598ef204dc79380b5171640b47e2902b00e2372c0098045009208147db94530eea2e120b0cd47084e1db45f681611d9e3224067830109260d646939251150f1dd4763461b8c3613023f4c7e916311eae7278043003203e230dc0c50c36126c61d84bc8ef32c5c73687e88c371db45f68161181e33cc6c88c6308d21eac41b920f174e2a1c180861b0ef1303e3b681371bae0eb460741618eda351c5f6842719123b3c58b83011a8611d40b08bd8970b2e1458d819b1a6520d65ee87e48e3306ec24082410cb6407c41a87191af2283a639cef11fb60f925d3cba7191a2bdc6f68c729a8f04dc6a3876d076635b487d4ef187ca1b341f44ddb8cf6376a772c47506463b2e99b876494e70eec5394d6d9ada3b9463b4ce794aa339a6a3c0b7187704dc3b683b09247248c227943c8fd3022c61747bd8e361fa20b0c10b1d96186c61d87bd011605826a1cecb17b6350c6178d4702163bc21accbdb150e372c1ac4ef181163bb2693c7751a4d3bb67da81609dd301140df4ee587220e346244da99b520c8a770c08b04393b76180831e97bb1f4410b47798ef22f72631cc4918c61de46324ed98936484a769c6570ab9295623a88dd266e2952736ced3011639b2769c775163533664fb8574892712342498cd89c1319ec0f4465f8922483c404827106be197c704461ba41e186c6a38cd89d9f318c3ba8c649d9712442498bdc9707318c0658b829d8f2e140658c649cd339a40e684189d8718d431385c09d7f201c18f4eb99eb60bd48794c3b9cda30ba5f6cc3b071a0e3c5f64c3b97ee0e5461d4eb58cfa48c22e8c58f0cce1742751c2ed1f8935668f4821c9aaf19247514d4fa646003c9874ccb9c9e010c6654c0f998a303c63b8d571ab2353c08582e1177e3abe0f3934e9d2f3a5c17a82fb226d3aae27c85ea9d4f19242358ea38336094274ec2ef21e53a6619883e49bff11fc1e98dfe9d2f3dac1778f729d27066c9164e8f802e00a40df4e8b8dca1ca2743c6790ee21dbc3908746849f03341274e83871e322273fc0df018539ee23b83fc9ccb39943f2476d8eda39d424e8e609cef11dc9134e75a52a34fa3b6cdd719e61db423f83a5097939c62858f969cdb1dd46184e6987761052732c7d104351db63b68e619bae33ca6ffc32d08c51db63b68dfe9cbf19ec72dd29f00ee484a72cc47f037203c412d4e57815a393c022825a86af43c480b83572205393e02180ac9c9b0e3c6164e4b80e207fa723d2a926460d12719c6730ae138c622b833e9beb1cdc1f6476d9bea38c469f93b726d210849dc876d252938c66fa8e3108424eda379c47f17e60cc41ee86f29c6330b46fa8d3f026e0ed409b84271c624a545098e471c8638ca723c75f1b822fcc6b84e4380de04d400888809c63109c09b92950cfa14f4081929f242601dc2b78e311c672c5c6448cd501160b4c7ab4e31816a40ac0098049040a178c2934e2b85a63352713c6e900f20b9270bc06f0162004409a4e138e36507a3dfc43b0f7e058210ac477042a489a707c3bd08c5383641087d49beb37d49db4d818cf64a7c6c092129c1701e403e900e9c131c6c3b84e0780e208126ffc47f097937ee9dc94490ed937e643587ce9bef0e0c1be86e500e64dfa6fac47f0975332e00c80fa80d302340344c7f98fe0b4c66543598fce042c40683589be3073c1fc4ddfa772377a6f6c669254137ae9b493b91caa0b84a1d808980fa02226f4c65b03b5379691e85ea9bc7512472a82e100fa17ba6efce55287615d2441c67d0952220a543cb1919162f6c5438cd69b97372c66b47498e921dca6edc44f077a04bc9094dd98ce6211a6c0c1e1025d1c0629b87210e0114a627c85288c37483c0858d810c3609c2668c11107f5320e64182d319a1375e3c18d3e9ba703349034dcf88d60ff26e5cc2f05a6322a6e3c229253d371627c85748c67188c31985649b7f0ad46c34dbd8a9e) (ReplayFast.packedGroup 6 0x30e45f88395152d0e2e5f2838a9ac31a9434c8736881303b42044d51891a4e126a3c389071a2a0a547c3e90e5a29fe7788d9887170e2c547839314fd2f961cb839107322f925f4c01917d12a461c783891521343e091916a84e7199c0eb827299a314cc0779282950f048c45846f38de632d245fc49d19a1209e248859c8de739d49308b95093a32243798b81282a497469f8d23070e0eac2388db518c22e9c1808321100e22fc46e46f39cea4984644867925362e542ab8bd9092230b424e871b150e335437983b9270a209c4068c8318c2334623d940899070e246684a879cea4984644867925361c843918b950aae2f64248849d0ede3dbc5438425201a11ec69f864f185a28ec6da8c6107120c047268c831a462e9c0688ee4990714cc64191650e7e38447694a879a722c5c14081d10b3a2a1c78c4cd186020d6a641d0d5101e4cf42b04c7f833e36446f24c2f83a220d42ce435586aa3cea2abc67b0936155a5cac057157d284e1dc8f3c83470a3c5d640579cc2068c73a849d00ae0584a1e931a80af39d493080570cf24a6c38d81a31a8e32245098c2d17b21bcc66a8cb509220d741dc934b2709015e73a8f6f24c2068c02b84252636068c5ca8c8917b234e458b8a9317ef07447324b41891e3d5257fc49d07092bde366873880af39d402b8aed88fa50d252bcf1d1fc21ad2379cc891c5630b20d1c05703463cec730435781e206bc12d41a386ae068a208c40f08550eb620883ac86af39d429e81030dc212a433e805704821d7c09b847d247646744588e5b253e0d541ab86f31cb204a451f840f03f6376c3fb8d5086ab14f423e919d095219f494f840f1162040c120875f075a118c05f8335273e096a02bc0571cc10d1e95d8f3102a63df20d1ce75026e06541da4057868e04dc9668e75068e068c23d849d09764e5c25e83870a7a040c33e88b1253e1c6c08281c9081e0d5452b943d00ad295e57f8af704430b4c1ae934b06f5015e73a81a3068e0d5429e847b093a12ec33e929f081e040c370875f048648ec45884bd19a24e5c1d6842d066a118c3f787f11b8e21240f08221060a0c9494386b11d5e15bc02b852d16822bb452b8cb49683056c6b04aed9eee05547944a579f56343c047884f1906139c63f80cd0afe3cc2427c19f1e950d5629e847b093a12ec33e929f081e22c408281030e364e5c25e838715da301c5a08bf7287a390c11d848d185e2ffc17f875708ee0ee41aa4347868e3982424c225253d0d1e1a381a31d0639d2201cd791c0d0f1602380ac868f39d409b8fdb03460d1c19283330662295c1d2847b1cea12746168161080610b41c28e75093a05843af8e431092213c2318731078a004c16686991cea19e40b08731078a1d440c585951d4617fc7554ea38036004c09b80b1201e284c79c4849893a1d7c09b84d704ba118c6c588491c5e05446a94e43893a1d7c12193b50fe1100e0d18347064a295c23d8e75093a1d7c2128e4308c6100c1c24e4383460e9461681370486407c6a98e43109f284c6e043479cea12741c28a57185a405473a81a3074a12746fd90132056295c61690151cea068c1d2849d1bf6404c23d875f0cf24a6c37087210ad630b44278161026e135c12e92ad068d135e010801b02690d1e6168d75026e0d1c6a7902d09ad0d1e09b834725d2124c0a88ea31f85135e99183350e62135a397d2310e5e18f2816cd7502c204dc34e875105ae1cfc368902d0ab20d1c974849302a23f4a816c63d03b616541e28334a02b39d424e8385185a068c1d28a5720264da480a902b942635c280aca5703460e946169369084a404c09b8e432029407e0458b16a02b2e5424950139cea12740b0853d020619f466888b1253e103c2b7842d1b8e0894249852d201f023c6874a579cea04dc52b8fda9fc3135c012813499a3505c6684fdba4c20ed275fc3c508c5295e73a81a30fdb11eca1a43ad831609720d1c1a31cc1097639883c48347097409b92cd075a39d424e81a3287a04dc081867d11620d5c94f8111016e08943f8869d05923a5c61643f9891e0fe21abc19507610976616835702c234fc5c08cb518c21fb46da8477019609720d1c1a30956071c52b41a399e6068c3488a5782c2295a0d1ce75093a19f494f853d1d7e32340ca81a3016d3afe73a849d0cfa4a7c29e8137076202dc25e81a3881e068a52bcc2d06ae34fc5c08b17196a31843f68db508ee295c06587db08823afa7e2c46f0c924b7259ec2d3167a4e127dac2e1171601f41194b6187623cea079c65b035e03ca576caed052a2d0257bcb51052a2bda57fcb61052a2bfa566c48315992f760e78bdc9f5f126c8164fab96a20b4c5b04db5985a0ae463047ed9b6a34fa12ec7db0fb2201c40d87ec81e703cc12e4eaf825e3abc0154f978dce4b3a7b9c58f09aa167a7aac7e5104a37c279ec30108da1e4279dc47d263937c61dc8df09e4311c43b24ba79a7e2e9c6304f1f831a18f278ec023003a04d278ccb171e27066410b4e83893a3a0a787c48d25d53c1e33c86b50e8e1c8c3b947338e6616541e24f058786105a2d7c6210b5d3bee010801301f53bde01080fa9de707040cd904e9d9f010c07d4ec78d321ca2168c2d106b93a0e23d84bc9cdb50dc416419582060dc44584183832a060a3a4c4a30e912f762478821241e0fd413582d1020a)) (q (ReplayFast.packedGroup 6 0xcc40b882068b8f171c1f18d9b1dfd2cb601d8b2c9b37171c6cd8dee9c073ee47884d9b8a9615247018d9b083a3ada701c3e3115e1b2478a4def8a0230843af87751845171e70186270c6a171c57b8dee9c073b8c3b087371c053b8e3668e029d871b5c06441c39af2070a52ec2290c191a4678586cd0d2122be02891808d231d841f18ec30e6d140631c86270abe10742ae40218a02008434885070f9222bc6b989458b6e35fa457c5131dc616dc7774691915e35ac2858d6682e71a440b9894514b90086010806f0c5e140431c857298e73c942774021808e140401084cb21d6141c059823118e6142c7564c7389963aa2010c507008e02cc226845b00423bd48ad85c88043141c02380b122e200840598501089a116c15790eb27e208c4778872718e60b1a778c0470a0e02cc280863908be02c48b890eb04624fc43b1844d0c4e116c061855f02de45dc3b68ef10e1e0d128b8c0470a0e116c31a82af005645c477ac5011dc6143c77a517788be113416382cd0d920d128b8d35527e2063a8b6c34f17f1456e9af91709e4b18e43138459203e158a280c5010a0e3b243e4862f099a0abc31387630c7211843678f971e1a16dc7924ec98ec21d7c764915b1db53c8e26687630c7211843178627055e3b443678f971e45140626687630ec20abc8b686b50a020abc3b184cd22da18bc313863908c23e5c28a85190a0e360c15784cd08be116c31a80471a960b2c77a935527e2063c015872727ed45c69f8823107d145b628a86cd1dfd1d563b0875f0dce1d528b3c0351fc53c763b18761099a3c728b1c62f09960abc36786270ec618e42308f971d09457657b8d7ea2b71b9c2ef874aa28721449fe51418d7614649c74af78ec22bda89cc6f72802406280bc7a3258a4ecc80b4af787be2bda881c04d066243ee0b6931ea1e706141118204a1e31d8c31c84610c5e189c76d8ec1099a3e5a5b3c02f02a2025a596c54f25911f1e28c87c68eab177c3aa48af8a26146476041d983b222bc596828b05022d9a596cbbf052e2cb2875cee30a163b22872c6cd0e6d436e3b18761055e132c36786b4a1631b5c36c8e6e94cf152435f8a670b19351e18a92be80cb0194179834d00b1204e0398d4687470be418a857b10260e8a856c7df1cf507160df943d038942a65628705156d41ae23e825a80b31b6402c449389260bec17a90daa0c7066c1ba8d56a0c30a6c1fe5031a53e061a816c67109364a7a6f0c5331bc135261ef8d48902301c402293d6873b01b41a784f510220e72815c3f1242e439259dc0331675407e19890d4a033017c1788096a02f1b7c97d47098a9e00ec38493f49b6b36d465a501598b21c1468d5013a33a02dc23d83b0a01f1244085866302cd15f68078ab10afa2ada807c5830b0233fa7f0cb1115ea034456a4fdb9f16458c17691989a67006c6994fc3983a2bbc0468a8c9f6739dc9c3826e9f57242c9c3859c9c4f11bc1284d999b3215d20eece2703b9093e326824e9247109c4914d4d9f6635324cac06713290da61798368989b11ac6264f3185163cc2139c48f04e534960b88d2492eb11f48ce47b38ca21eca4a0c47b12e91fa62378940825704ac3f44f7d88ba0024381844b068903f617a80fc8b0f0bd42c345bd80ee16f23ddc4730f753dee03f94389b2b12046ca8dbf07d9139627281ad00553dde27e8e9c92f74b0c4bd8e6506562b8417e8d549eeb048c0bd4f6d9eda2b5c14c8b209eb33d640804f6d850e0a345654f59804206fa626c47318993d5600c800f02013cf68ca82f11f053b4e2dc8ed29e731b2c2784f31891616726c7c10b1b1d3cae31786390aed17ae33985ea9e5301fc2824f1d8dd61ad26ccca0b0a092fae2ad8bea9a87350c6cc8f3902ba406278dcf830a163e1278cc6990a0907760ee93c728913c162a78fcc9d5706240df4e43855e390a751ce9715c2357c17a8e629c2338447444e9d8c5e18e42b84e7588f24c1a626c477189905ce33f8172835b164c0d64e659eb20bd48784a73848629ca726c7c906621582708c2fd1ac52f9e7088be69c870acc1a04e2b8e0600225a4cb49236930e618a831320052fc627784e920661b2c1f54a538d8a4b4438b4a51892e126472a41738d2205cc33f869114a60a64530417382e60a1c528439388e60e4c3dd43479e623e7c2a78f8e82bf2fc41a392bb02aa057c7954bf198722fc2708c2fd05e63dd21ebc5490d7e0f5a174c6e926320ba2591c0cd1645381e27680150d69376e074802a835b0ef40d64dbd8d923c6a6cccd430286052c7b042bf80f20afa2dace9d21bd16b6008800f02690a962da85ac853f19e456e84a90bce4a7a149c2a505260a7c5904b279b7a473256cc0b3008605e2152c2a517210afe33c8db1039a128c3b942a5850e2ce20ecc2a503b20a9456c8299164d0a9615282be83b30a340ec4d918d8e13a25f5c6c717d5361e25187431e09352e03a8d47808e02c20dbc1b704dd350e80b8d4321fd2ca606780cb16512b861ec8ae094d31d7c1dd90a894b3296417782fb1ee929667b682f5227124ee0da81a7025d071e33f893b038e29a414c8a58987330e47e6814f1ec130e60ab815d1e4d2fc687f8d4b1eb12f9e8c682f51ef51a9628286a50b312d267f6854f23552a460668b4887170e2c5484a97a476361c2314a91952e2a446a38be6952f) (q (ReplayFast.packedGroup 6 0x1ae401882da810f0214381806521b6172486a80550996008431c844d0c5e1154313845b0c6a0abc04385631e4a03bc07181f70f923b4c2db83e9035a09fc372820709ee350c4bd8a8484ff01947bb90da835b019486d85c90a0617840d6927c83ef019486a80870c72189c381856301c603bc86d8055099618bc31a82af0a3e07dc74e82078dc217cc0fd80770e4a04d20fbc0650d9e1d8404384df0e6e17ec2ff851f21aa18e431387030ac603dc07180ef1e4a021486d85c900aa132c010844d0c5e115422d8635055e07dc10386e10be64a9c0fd83e902e625ec7168e1d1c42495c6e142078c5e115437685e31f6209fc0b98e391c3a388435c87ca83ef019486d86cf09961d8c22f87610c5e115431a92f30dd20e0c2f9807d24fa07dc170408789de17dc8714065810e0fc44fb80811b360abc04383f11e3a1b34103806506e21404010875f0a5e3a842a4803505fa05746118c210eee299a1f8c3f10a5f3b2404343f180420194103837122ce496444a89c11c51081e04384cd0ec61d8415788a1040e3c4437188810d690b6e17a86d902ba44e2103c8a1010e01941b8845f08aa1c6c16d8e7913ee0fc41038e9b070605740928a8c87e3228404382db1cf227dc38d8d6e85b722841b882db1d9a152c6d786bb00ca00d4280802105ea017c8af87cb1bba440c74d42db810e140422f8455055e0b6c76688450d921c5c38d8f1d1d1a081c1bf8e6b069e2fd20a7c34f029d0b6e0328035010a0dc416d852f0a024ac441e92171bde1a4404380650e1239e436c805f27860fc43aa80d28e13021c15788811e391a4628082070e2e3adc57b8f1485b7021c0328501004218e460b82070e2e0bd473c89f70dd602048bd836d1b31081e103808700ca0abc74d82f50d923c74731420785fa0192043c2db15e63ab2032c37105b600840328ec11ad622847738549010e368c307884110ca38b40aa8588810f021c02385010c4e081a043c37105b63b044508ee70a92011c2808021089a189c1578e91010e368c3488e6f05e60da44ce8dd500de2d12348cdf31d39021e35d8709010e1a4477581111ba922862808dee8d2339bc85888a080cb140403286911bde35da450c2f30291211626687630ec20abc7668ed10d921b8c35a46918d22011c010862f08aa148c1ed935520623902032c065114221126cdd17b1adf0db47954d6780ea148c1ed80b326aa08c420c4c1b846202ca450c04711423c2403a8523016608c475d48a1855e1d843b184cd0dc61ad43668075008e008431784551e16148c2b780b309ee08c4712484580ca13343b18761055e35ec37186b50d9a35fa032c06522ba358a032c371099a1404010844d0c4e0abc02380750d72211403285490e1233fc29188a1168a36aa450cc1f070e1c6c22f8455070627dc64083511b9101961c386b900ea1c6c266845f089a115431388a1168a0e0c6e889f700ca39aa5a2c16b017a4c3c056802b034a4812450c3870e06117c22683451b3e153418b8c56908b1c6c42286990d9a3a8445080750c72352c282816f1415228642286cd0a463c2a422c04706e2133428080210ec61d8415786b5059621141988e8d0a9213ec67f484585b60abc878804705960c3431784cd055e189c3b1863908c23e5c35c83710a924eec45088450c1e36ea25bc071096d2bce57b8eee8b8f30d43ba8c3280b30bd402f805886a70d3c1a9414f85e2053c02f8c1b20310dc677f82db1dbe13343b1863908c218bc31382af0d9a3e5c78142db89e614042e382db06e23bfc35d80210c7218bc3668d671d2a1c5c5358ef91b4e153c5968841113e35bc18693bb1dfa2bcc73982f5168935be40b8eb09acf0bf45a2cd6f097e3ac21b8cb451b360b6c1b8854b1d012d1616d83710a92152c28087171b5e29ac440c6cd1e290dc66cd850109e600843b18761089a1d7c22d8b4519fe149c29580471ace0dc4440806f02de1ca405686990c0a08b453f82cc968b366c16d84f300422d1c5a2860f108221946e685889d0313cc31c862f0ae62d162e384f302223a040268ea91cc60bf46ad8b451ccd3aa602685c709e60bd41798d5f1d122d16037816b168a0f12740cd9705e6364a714ce8115ee399a6e6c15702aa3882430c067027e21826e4cdcd05e637226f9c6390c5e2bca103c331040e05c4163922501fd366e2798e9c9acf13cc5a3c63926490b6e76285c70a0200845a38dd1134e213443282db1d1a1c5c7668d671b3e366c5354d678a9a04fc2c447178ec61b24199871685b70bf41798ea91ace39ac03982da968f171c5a38e8d05fa0bcc7548d671cd601bc16dc2db1db52d1e75485c709e622046b382f51cd6044474e4881808e01bc0b78881168b02c41188526934f019c9fe45c78b8e269c6f983e31dad269e2e3844d0c4e06444d38ecd083a367c1318b470eea38a45a24b478ebe2d1c714c24b1c51269e2e389a71b371b3476b4af3822215ca4d3c5c71db6171c35c8ec50ec61d8415789a70d6a1ba43708e6b01aa3b422e3caf30b8e00fc0108d9b0d9a3bfc7f192491b6d366e57985011b36152460f4d9b8dae171c01087611de12bce28087631b362bcc77c4ef1a5ca166c39b8efe9bdf1d8c5794d9b8dae05246f78d9b0ec243926f7c5c7004237ba771d2f31d3937be2cd86d725c936de36b92989b373c5420e8db6840f) (ReplayFast.packedGroup 6 0x422412586be8ae3117c356869f0e210716556857111fe1bb424e845f0d5a1a7c0148017004a0714388933f0ca60404374900321121594125895c8acb1ab434f87110ebe19bc2b286530dd244922b2c6ad0d3e1c4426784cb2462159400386e98dd2291a2b8c5710ca22ab22b8c571267e28fa47fc8ff0dd9117e376845f11ff1c5c55647cb950a28fa392c7250f9624da468c5fd201a48da35fc66f11a2252435f82a10d4e23fa22fc45f155b28fc2b8c781148d117e376866f12ba1ab434f84cd002e133c26585730ae2117c4a288f50ca64c3c511870f15620a54353892e8ae319bc26784cd0ae6132c2b8898314ce2ab451186ad0d3e132c3878ab1050a22fc5014ab1a2323c148924aad82da291c74187831405299e0779270849f066c12745f38be6299c50b4a858f0e280a533c4cd0996149a4bdc64312f515c633c84cd003e133c01292d50ae1292e2898f8e933b355c0cd8d588d4f14f40f486a6928b090c4a2497b853225ea442c643053a22124bdc68724aa1fa24bbc4911f5525ce33c87290ae925be0108976928b1d7c75a493b8c9248b22d1cde5274a168a440c47911011a9e35386b10ea21d3448ec4a91a21241632d909091ab3c6c2898519238122868ab914505e23dc2440c3bb08420fa2422c3bb0842125c20a47cb8e4a25cc14b89048ec70fb411783e68abf1ab434f84cf099615742af83370e211d5614e86868e4b1c9448e828112911c96145828511fd1c5e120865508091c261d2924a8ddb291c3ba8a4a8dd3288c38289c282ff126c0bf46cd884e39d2360c451067d1afe35f829b050a235235fc8d1051e24da348c6c11a8d17ce26685f30996475c28a91ea8be7132c287850b23bd170e33a863c8ac7074481f452f8a7e20c2281c65328a1140632980fa89f719b431e44f7899a132c28a850f222d139628c8e7089b70c0c23d834089a70ea4898445f899a133c33d845e88c31f6443685a088bf048c2b944598a9a44720f8c1f1248910163af866f24610fc679e91a287df146c35d803525924b9c1b843a1880a0e821cdc19d03322cfa1bfcbfd166e066c571437180b6051428d809685270a1414b8ad68327152c0c942078d7e2cb20fbc2f9234906b627780ef21a9065e149896e829f1af417c869281c71bec763870e810f010426d406580aa00840cb926a804301940108eb080cb01942e483df010d026e61a87771865021e77f802180ca172486a8055089a116c0108087013614949af85b909de31cc1f48231016602d403780ef02f1026e75980870042019436786270c6a12fc04d408780ca1b3c01085f11d3a0194367802125a6436c3708f0c8043019401085c907be07dc777802100ca021c6398f250a3e038c8714087855e01943678f1d22c6019486d86e30b92021c15786cf1e3a06b422f802107be435418684d300be3c8c1cd8ea0810f01942e4802107be35fa010cd6303ee019486d80210dd63ab2010c37103ee021c75b841d1d5a019486d86d30d9e132c01087630c7211843178627055e3e5c3718dbb040e3a2475d814f1ccd0dc6043806508b23ada0fbc08700ca07dc22c8d771d6e021c032901f08b236bc0a8802f21b61b4c01083711e221b9473c82f525bd0dc60328459010e1b3c4578dfd203e36bc1f782131c6907de279876300ca132c3b086cf1dc600840fb83711abe356c6bd82f31f710dc6279806521b61bb404385c900421d7c03081ad06e20fc422f8097005e0dfc20e8e031d35117e043815d02a23a6c20e8d9687e31e8c815901686ff365c7dc8db286e3021c73c8e7d083a1e246c941f780ca436c37081f71d0a019486d86e1010e0dfc7528061004205741b8901886ff081c20e80d286e30084a034207805e36ea0fbc06521b61b846c1408780ca436c36986cf004218e431782af010e07dc1038d5f0d720dc46b585710dca356c1798fd686e3357c22f84551e3a1b8c6ad8d7b06fe0bcc8b6420780ca4354381845f089a07dc1a28371040e019486d85c900aa132c31c862f08b618d415785730e4a01bc0b580bd026a02b493e893b15d6063a1b8c06521aa1c0c22f844d03ee0d1474e820780ca43542908d4b01de13ba0fbc0651e4a438c0438c73040e038c0fb90db1d3a1b8475e42078a4a25120fbc06518e6021c28f85211ae5021e04380850e0607dc03286cf004218e4313863509de1f246398c1d0ac638446a488af27f107de043808500ca436c27d852c81c7019436780550c4e18d4556409b915e170a043c06521b607dc10386e5010e3c94871860101360bd4714409b8ebe30d461987771859021e03290db040e1b940fb851f0da6172401086b9035a1bdc44992c5010e057474890671cc5021e03290db0da617240fb82070dca06b401086b90dee22649ab827f185a4354381845f089a0d1428f8b47017a021c26582af151a026c07780eb0246047c10590e31eda139499480e2835b021422f846108aa06b4708427f8c5e189c346420780ca07dc28f8e9c83ef021438180650b921b3c86a802108be18e4230844d08aa189c22d82af09de1f2463985631da616dc07783e903ee3c741038ea3183907de0fb8e9c840f057455841f7889a01943e485b70b92116c31c870309de3b4c1f490d50c4e158c0778c73010a436c010845f08c2115437280e302b62a140d6c2fd1d45038e70e8de71c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41b2489c4790d421acc39c82b1055e228246dc8db0639238e090837c91b71acc35084790e7211f446d8479137a277c4d9891311c5277e49c8299120d26ce15882af136526f615882af13be268c4d9c2b91141254615c906c91b726cc49e462b801248ec23c847d19aa0c7423280b711b6360c3158950936726f414c890c92a3262435082b1002a009c359873912a202ac0de89af20de0bcc83b495193121bd44d9462b8d5e1aa435086b30e722544055822b044a08c4a258d47127226a44c8864f07721d9445b88bd1042206c70f899f0b8a288c9fc862b0b224a7c4d08c2112c5351e35086b30e72266e15c82b1055e266a4a8c6a10d661ce41588015003a009c15781bd0166364c4a889070572266e6a3915692a3254449c89a91346255e14081990c9e258c3588c071335254615782b91b2a06640ce895712a218048c24d9585620abc82f82f320b9364e495829912b1360e23c89e5122608c4347878113bd244e23c847d1286244c140855712d5356e28a913a91b7236c47186a10562005400e86b3055e235c05682b904621ce48a88d4785e6451218ec31d05620abc961431d931211f423c84651272263c4d4864f063a1f7c4618f20863b26a432786af0d420abc129871106393356004923b1b06364c23e84791a8e0054011813701f233546ad4d938d5e1a8438891009b07002491d847908fa1a843598739002a008c09b80f90d5e1c448dc86af0d421c44359873902a6402a6c0c015003a008c12080f9012535fe15982b508f6390c71584629af70bdc1758f789ae7194c99f4d6f92fe0a0c4ac4d6b91e2042c4ea4d6381163d2a59bc66703a22cda4d7c9af121a066449e4d5b8d421acc39c8fd2932726a43c18992863b0c74874831322010c7618e831721b9356670c831d000d351e1ca89be99ab26240658938940b1e1c3c08a0480ff01dc03f87b8998f42a454a4c73a18641e41078f8681f7006400780fa984719cc27c933a9843075c247921c87d30eec21183e8982f1d5c323882e980f19c45234bfd8f06331a5fac123269d2e3e66d8781284233525a5ccd5168b1e0466d4aeb88fa195481e8aeb24091d163a287410d692bae8168aeb10fd2cfe0658da924451a1627c85ea87070c0c1c183a706fa48e4342833e967719bc24e876e8ed719d43b54b378516122c41ac83504dd15ce27c8572966719549ed45a38c92067c2d14b2d83a217424eec7230e421ad24ddc40b17150cee196833b08c502a64d089bb05722772051c0a9014600aa57bc70f0e220cdc3f04af38a1e161497093fc95d702f4025801695cb484c571c44504c12b5e6168c110f0a30ca389c7831865021e01e925924ee1c4c0434acb807a1bdc9728895033a409a2a3c05b0a8d234610788d0955b22449788f16952f44a480e81451ed12a161418e7a950319ac7294a478ca61a3251fc1e303da03720dbc663036e1a1a51ac6e506de0e841714a2d8ea229a43a54017802e3942511c0171c0d285e00b8d949407005c6df49e3802e2a5a0fcc01703f1270e00b8eae9307005c575495d802e3c1a38cc0170e31252600b8d80928b005c743412f802e04ba096c01702591d1e00b87468f1f005c3c741fb802e07ea0d4c01703511c9e00b87268b7b005c2de4937802e4c2a35ac0170d6900ae00b802a925f0cdc87d458780be161c3d548ff8a1e49e44d348f5809201d429085050be20b5c2764275828a4b7a036c6df00da09d40d048eb980e2e3c1488a808833012427541cd839a106417048d18066017404c48c1997631043828ca88f9701cc9f847ab80be2cea3c6c02105f20bcc722476386da2cca392c96312d20e244b347178dae0682376c15d0dfd1ba609e86ac83130624919844524091afe24e87aa8d6311dc06888c08d5b0be418988ea81bb005c06e8dda8d4f005c072922e87370e6c84c8f5b041e413a1cdd0431e8608347a6437f87360dfa34fcad715ca0a145654685802e1b243c6410f802e043c04940039696000c96f45f380264d122b8ce6505fa0bcc7ab4565884642aa1c1c303074e0e0a2b1c4a30ee1157e075833e8a0711cc6ab4501892a16721b5d3a105f20daa27bc231044a17ba012c479004a1d8a267c47d1789133618e83132369132e287851b1f19117e1169204880b113425e436b85de46320e2c4af234900a66018f30804b113c91f401f8a9615247e84017955a1bb438b895d002e1bb41b581c50be6007c27b8a16803f260c38b8029003e181c30085fb1d1e24bc5168201146a066c2b140178dda19bc38b836b002e00944a284a90ace194432980fb12ba1a9c7478a23145a24bc47a80cd03363eda1b5c6ed0be60dac38b866f080a12a42b386a712ba24bc14a88f4880b1c5c202895d13060a04497440589961014328845f0a0619bc38b86b1099a1274a2a876f11a211ec4ae8a471386288c51692e313c513364ae8a03050a260a265c62927d5117e356869f0e061c3c329855f001210121b5ca3f0d0a071637685f308be07142b8850106d61f2c26684cb0e2e19bc3928607030e1a3432986e923da142c8f0436b8ae2117c3768017099e132c01286bf0e2e15941b581008d7f07143e54501838a1f2c35f86ed0952251422f8017004a1c5c2b385010ac91afe37684a9128a19f42b881c508be005c01287cb0e2e159c32886a70ca603ec74786e92006) (ReplayFast.packedGroup 6 0x1f24277827504f7448c4b6912884eb0b5c423423f8f5e44ca07ec51104e9035660d91148133044489940598296441c1758fd5009e05b402c8f6900de026428380b0813301bc0a5910702da013c17786d90d7a1bdc4498ad30d12448a02cc2eb1faa052c883816d017a08fc069804f05de1b6435e81051c7638f47208e3f00be00cc28d89c100b2445444a889311320d2c93b921726ae20ec16093c301320c3418d83110772123498f882d0f2203f42aa8559104a20e406a921d0962448c0e481d300f609ec89684b30a3e096466f42eb820a052c71d8e3f05d63da402f851b02a226dc2c342eb8296441c037816f20ca1494896414b8e0e448c27a8f69029640742b79133069e0bac09b816b0d5a3f52175c369223e13d47b487072246012434f414b89ea3da4383912306d2447c894852105d60d3444886e902961ff47ea881506f20e7c18a80d286d344a41b4901d0e0e448c3618369203a13d47b482eb0dba14540c98fdf1fa91b0e2b7913286d30da489444f589ea447c36180330a320b6e16d912889eb017c383912305d61b6438e84f5112244cc3fdc56f20391c7601987fb242e49dc38e8ae90d22141c7ea837901a5205e0ae92188e0f1c1c28791288e3b1af49bb47078d7a1b7c1758fd68d3f01d4344c5210161177636a815d0a3626d42ee912300ba18be9b190a08abf44d440b91148787152436a85150d760f0c7f188df007e0f8e877905b07c644d21e1c6f9107a2104451889f0e3a1dd4383438380e6011c4a1437d884a1d3a13bc27904ee188457142df8026003c1024293808e4a320cbc47b2609036e06d84a70f061df461b40db893e0e9ca2d830306fa0b7c1e180db032e3df4231847b18261dd42538c14832f127c1d3945b06060df416f83c301b61c9c122846308f604ce3898c1081cf1a7c0738b2105262e42073c28105162ce206dc49f074e516c181837d05be0f0c313862f089a1d8401083830abe036c07381331c4a40a446381970d122d1c6b3817a918f0084313875f1c222d1c6b392ab118e07de0fb8004826707e409943c3893e111c1e083c30e4e0e0a266c4cd1fd9175633285d48677008419d45d1891e1742358c64d0d6124ee0cf893a89cb1454272498d804249aa0b2c66302c912de02284b6931317d4540497f852e3a9a4b6c50f134d25ae235906092d32e3c5b147359cb61cd24b3c48d1679258e1998e4c92bb128c4ae4957804237fa4a2c02117e505961488164928700848b0493d80422b8249cc48f1be1244e251894491530b5c4548247048a13fc06e802b09ce4b02487c6750e8a1dba486c5831839241e2c885f70d09235e2fe868e856b0acc15a875f093a118a2afc4830abd06f63ba8a4882ef1abc35082b3055e0cfc0bb8e4281af06f44ff40398072035c95f48cb8c0e1a3a3c6c0cd0f1923266b5897e914311bc1fe479b9ba6373a3c6c63b02161e6a2f6c225046217b22aec3a5093215746bf45a38b1e168a3a6c5fb0d1d17460eb85d08e7b07242e74725839e418a242c0cb04990fde3c38783148106f63c18a42815306f424e8a490d6606f424e84970d521d341fb80a90932126c24282b1003a009c05b842703fe1cf439286690f1a263448381cf217e0d341a788ca8f1b0ac4157878d121e073c85a82eb217d1e36158838905a624340e790be8e7b1cf4158919321820b4c4b481cf121d1cf64b18907039e43021fbc1bd092e27c21e6c281133902a60de8499092e1a8435982af0e7202a44d889d9139a26441c482b922ad02a60de8499093a02a44f483f7139102a63ba81bd0932125c24d80a912ce25ac4b68969079a258a054c1bd0932125c24e80a913d227244fa83f793ae26ac1e6c2b1055e0e2416982b9226d02a60de8499092e127405489ad1396273423683b9131a0ae41e6881910420fdc61089d087ef1aa435086b3055e1d343bd918b13a644fc39e40a981521d6411e81bd092e12144f289c5142627ca054c9e1037a125c242878d015227cc4118df1125502a635981bd093a125c354874d13e60ee441188c90cd206f424282af18421da41fb834f0d1e45642fe80a88f1b208c3bd89ef07724e144d1463b8cc60a446c746378ef62932315c7751351157615882af0aba39241778e628abb0ac43c6440591ae26fa0dec40503790c7649c8963050e268a0dec1bd08f226fc35086b30e7226944cd89e0837b02dc450831d0e061a8400a82b3003a1acc15a802308c618dc31482410c76024c6c081010aba244c0de87390c5608c405593f9279d18ae35086b30e7218aa489c6a1002a007401386b3056a0abc21380b309be06fc6fa48db9fe2092c83b41bd802a009c11581bc91af290c3828a1e914312f423c86a105621acc157873905da2692315c027048200540de82af1d3e380472e8315135d0c76004923b19aa18ac18e847d08f2119435082b10d660abc46d873911420bb44c748a18d421acc39c89130d421acc39c82b1055e235c4c482ed914235ec8c882ed1f01235e35086b30e7202dc21289b31352235c4c8864f07721d9445b88bd1042206c70f899f0aae258c1438c21137a44fc4d048db88fa11e435086b30e72236c4a18913927a26cc49c48db91b60c7423c895705620abc48982f91d2d255e4c789a91312255c483491388f21a843598739004e11f400a81bd055e244c4c789070332)) (q (ReplayFast.packedGroup 6 0xcc41928fd5146a00dc1034059a29e0b1c16583d30d321a6c93a82e306160e82008c6c90666077c1648011001e0f641e9934924ea1a8c18583a105c100ee001911f0d760174881892f0f8e43bc0258acb20b50036001911f001a3da489a803b24b2016406982071faa307417d91151a9243ba02cd1350006447c0068f69006a00ec92c84dd0a7645042cd81ca807b445489a803d00b243ba01ec3df059d00ee0068f690006447c42588a50076441c03182f505f61bc488a90f921de00f471e8e4113ee265c1a5836f065e0f64899880f0e3e1be4069405d80be017431790f880c700ec88388950006447c01c9298807b0324891403b912a1e94001911f001a3da401a82fd27be151c899901d0ade36dc891400d8006447c00691230dae00ec01e8895253100f6001911f225a00f487c807327e2416c01d86bb226a445411884bf15ce021c8774059a4b249dc46f82d90af614ec2cd830d14a500ee0069123007a43e4001911f00b243bc17c9107222a34947ea912d107e00ea02cc03d21f201cc02380d5225900ee80e88612251003601e90f900e60034883912d00760be406a804721dd00ee01e90f9108e44b42f0807327b227dc01d90ef008e204c1498c1b024a036c2b282c6807744b401e90f900e60034883803b1faa010c06a403b8006447c0c99128801b00f487c912d13ee0d2c3758349203a211c3e585e120b642840c08063222a34947ea80b90006447c01d84c31c7a0e0c9bc90ef026e0aac006403d807a01568779115097e44d201ec6d905de00f444a8054807b00f489180750296441c001911f24b244a43078fd5008605c4058405580064a6488f403da252000c88f82ef00d900de44d91328007000c01b8f68800744a4001807d21dd000e00190f900aa448c36b82fb006603f480e807900ce1bb48834003807a026427091150006016445790ee80b301649ab889905ea1b6401e85070341026600183192269016601e8507010a01f487787ab2252016454b407d80061b3c457911480cf000c0298e3d00ce0bec88a894321dd019e033917b2265019e02a9123225a018400185b92252262c3c486b91faa2fac0694055807a147c896403d800648a489a4003a22a000c883803d00731b5c01c9122807b44b4001910720b638f4720809921f204f47b4803d006243bc02a86cf229e26344a18a6b0596448c03c807d1faa0c94289901d214228d409c820f047d00f6896809921f2000c883813d1ed21af417d81ad22f644cc033803d0a3e448c89480611315019e896813d00ce3da201ec003220e026487c912d027a3da40d6917b22660bec04e8fd506f2034c37c86bd20b600f415589990342225493b888f05821cac89a83c70d9602ea0d6c2fb20b600f403c8081203a448c07e9128827b01242928231251902760019107013243e4896905b226a4d7c7b48067035a234482090a1203a382c3b14099827a013c7ea809921de0bbc04e80371ed2017c0d68b67225106b635e9310827b026487780371ed244d4177905b007a44b436585b7279e147c894912300b203f480e409da25a019c7b480490a0e08c405980752252143c891409980aa075489a40398db21b5487c9133010245ea001c003006f44b49af9134800700dc8778003203a416c71e8e411ed200c401c80992246027428387c9225a16cc2d5856c813b3da487c805f05fa44a40ae80970f46485c1a986c281333da401c90f920b600c42898817225100e6001901d01320bf482d8031006e43bc71e91290a3605744da82ea806f000c80e905b007a052c35e82f921f200dc7b4813d01a61b1c01c889524ee2ba441d8fd5061a44542ad809d2252177489940399ed20be401c8065224500e67b482f900ce15bc01c413d9ed2052c87c82f9007a1a4493b889500ce068436a809880cf146c89440658a261c5a01bc14b21f200dc93b889500ca448c0a7912880cb38f472085211bb215e489a403785f22ba441d86911faa0c34069855b26a1000e00190ef0d7a0be401b80651ed21484891912912da4d943494065806e141c00190ef05f2416c01e805b0286151c26c80650f4a4d5c7ea80d324ee2264363855b10760c3404e8039a2ea44ca01bc00321de052c87c905b007a00dc1a58351226600e406985db1ed2050c032c00321de0be482d803d0d221fd49ab814b21f2227437f90a1224623648964039800643bc0a590f920b600f401b835122661b941a582f90d7a1b1c1bc8fd5027a02e418980390a7642542764037806e3da40a1806501a60de43748fd480cb0be43488315100100de0a590f905f201243748fd506f2034c34883150fe620541cf8137275d000e082905b0006000401b80311faa3da413a86cf00aa04141c38e3d00e6019420e896f2246034c37291330db606b445585072285000e3678055020a0e1c71e80031ed209ec039806512de448c3728067226606b428393fd115a21347ea88a7083a1b6c06941ad902606b40bc427b80063da40828275a1f20d3444887ff10a209ec87c82f30d9e0e1c71e8e4111ea1b8c1c08bf88007416c0a182fd04ea083c88a90a1000643e444887ff26ae0dc4894400388164d8c03e82e126fe448c1a586d30a26000a13ac2fd1c7a2ab487c827505d72634891427584ea141c17e8f170f464b1402d93fc84eb0bf478b87a3258a2ab487c8e3d1c82) (q (ReplayFast.packedGroup 6 0x9ea15ac87310d10ace11e84c9098e187c3f5826e84eb08f426484c70cce20bc43a8274855f02ac0ba426984d21a3a149d3210fb109a62fd86010c0e0a4c134427b8c8e09ea149c5fb0c020a4c519866704ea21ec3f58f3103a20aac31f82af145e4fac158c77514610abe31f823d0992131c60b86450c92281c512895f282a23dc9f582891a4e293a155c66704ea21ec3f58f3110d608f426184c903521d5c21f8a2f140e16742d0828103224bb44af42a98c8e167a149c5fb10ea0a4c309827514650a4e30085fb0526199c519429390ea08f413a8a29146e09ee26184c9098e1d5c990883284eb132426281d10b9d09a626484c5124e2494333924f047a13242638c17126108fe0c881f8840f3f9c4fc41fb88f24be20fcc5a50c2a16a20efc4c10f0e13040edc7810ef633ea0dec161158106b64858e0d243906a626384c9105d068630a86130b99018e61c84cc807b00f4031419380963bdc0df41898e7e444a00bc67b0a66196c040818908aa113494f80172409062612081890c79060617882f7228d05de18480c28297052c0bb8acf033e2c1a0bbc199033a2db20a5cb5515f6066c64f413d8452103c216413982d6393a008c011121d04be00888a881470044051412d802228fa07ec01113b903e6008874481bb004457540db80221a9a06bc01101b9005e008801681ab004450b40d380221cba063c01103f102ee00889c2817300444c140a98022257204ec0110e3102660088948810f00444894081802204ba03ec011025901ce008874680db00444b24067802207ea02ec01103510166008872680ab00443c74041802216f201dc01110f900ae00886b4804f004401540158c424a7a008c0150022035c054847b00821574020801102ee27541c788f0802b004406b80b70022035c054847b0082390c38180c7056a0ac4157801500763a5c00ec2310d1d005600880d7015211ec0208e430e06031c15a80270562005400e82af1d2e02b4059816b00761a3c99f85230f710146338935c8083264c00880a91d0618ac4d5402780220acc15793d50151008e24084088023008c35786a100221c441d580d6802301f4008802700da0172013c07d002200ec24e86790ede1d7c01183a900b20ac400e82af00e6076c0b8816d00aa009c26f85e5275209a403389a2804f14ec09b86a10562005401386b3055e4f3c6118599275209a4028804080e701cc03ec0590d420054949933e80c7007c7e5405980b2018c6b9941100e7035c01d8629056a01b623c806c80c7016401180d7075601742028479096a018a036c6f300cf1e0452140638d421acc39c91d080bb008c35786a905620abc1d483ab080a001c15a8729007609fc99f923b0b5e12cc0b78fdb134900ee01d86af0d521a843598d8880b3008c02c83ab0d5e1aa435086b300ba1c3c50286531b11017635786a115ed016635786a10e21015635786a912e64cea028c5571ae6505418e40418a0e0ac41578e1b1c3238bc6a987ab0f4e21942c4403f81da37a201ecab1003e116201dc03d0c6d00e623f8a688047035c0118a4311e21acc01c8a3b007625646b782950ce240b449581e903d648dc59d81bc8077290c01d81bc80730a7401f89588047035c47886a1002a1acc011803908f211f423d873912b203e44df80cb1fa500e635786a90d421acc020824308a601441d28a57119200e2028c2410d5e1a8400a82af00461c4407c89bf1ab2362a020ca43056a06f201fc03b007b1ddc524403b848211f415a40399b82370c91d40378c0e4aaa008ca0507ee27f2006d0d500a21712001c003223e003428a9128801b44540068003006e14ac894803d220e447c7b48035002200e402e803f112a226492c935709ba459c30780970a76034c7ea803b152d00fe001803d220e00e488f8011253100f600880371ed2000c88f8035007a22649ab8547203a00fc87c800d0d7644a4295856f2266177488a403d8082034c0088003223e4f7c89980371ed200d435d86f70dae448c894815d00aa025c3d292590c1e00f47ea405580b61fea020c0110006447c9ef9133006e3da435d86f70dae448c894854907de1fea01fc003223e00dc7b480350d760b6a01bc00d007e1b5c01b403f807e00440068003223e1aec37b913b112614ec96291290a9205240698fd5225a148c891896d203a3f7c9a8833d21dd00fe001911f007e01041f14037a246148c8964011806e034c00880551ed1004602c90f91c7a390417e82fb220e445400890ee80ab00dc069805921f20034001911f00e6015487782f9220e445489685230462448c89487f91faa2404430883d203a4b141b693fd137601ac8504055806e034c02c90f900e601548998e3d1c820aa420e86c9008e36f48838fd5059a25bc19c832d0dd644548918957074222b45c583772039016617a82ef05e63da487782a9220d015602a910700b243e417a82ef1ed20aa4877405980aa441c71e8e41222a00449c890ef05f63da202ace3d1c820bf417982f91ed243e48779115008e0ce41734037806e441c17e82f900a900de01b90f905ea0bbc02ac0551ed100de001911f006e43bc17d8f69272244cc1e19128806f4454001911f0d7638f401b917b2266250c0268fd5040e153c420889f27760c342af40378006447c71e8e410032003c03c8081203a448c88a914f00b2) (ReplayFast.packedGroup 6 0x279a0fcc981034208fc18c82750936081c0fc8d730aae50f451388f913d6033419c92031f89081e18c8275098a40b40e486710c92081c26184c9053e174c43a886b0b4208fc13a859b040e130c262868d22424754329824b24023ffa0fcc31904ea24cc5278557052623e20d0c1a1063a09d4324823b056506866b981a1063a19940fc894d0caa09ea0fcc1a1063a199418c827509861324158823d03f2216442e887310da0b3c32a940f27b90b3e18c84c9098a24d439e902c83f308fc18c84c3098e07e2158c1a1063a08fc18c84c3098e0b9c42c81f98aa20314870895a83430c7418c82750986131431f86451ae625349ee819103f221a443981a0847f08fc31f933e847f081c50a823f267d09ee18c82750986132426293dd0322168443488730b9908fe11f827b059e194c13d82b10caa0c24159427b8ca60c74158865506120c6413d8a250eae0c6c0d488e90cce0c4213dc653063a0ac432a83090afe0c6413a830b149e23e42ab827b130d0c2e18c849d148a23cc2b38757069a2602184c23b129a15fc185427b8cce09ea173c4c9098e1d64332883084eb0ac4500832d28420b9c1a58961149e19449558603126608fc51c87570c9e09d4184434d8cce06a21a5c65127d50d263ab81a9899213140d442e7865a28c4a10895305ce127411d834928aa28bc3ab823f14521324262873f069625f433381a88697081c1968a310cde131414f91f31b8e472a1a4c207047e1834347432d8eea291218ec23f14650b6624b8c3a859f1dd451b42b38eb2132426284c70cca500a11fc3190566155c11f42b3863208fc154868f0bfa0c74159819b033e24c448a82d90eea11e4434893327ca4c14484880910424a747b7838712221c6c4b3891685670c7418c823f05520b3c326823b0d1e17f42fa84c9098e24944be819905020cb44ed8a310eb219a424a883105661f540e787dd13da26e41d59130863b0c6415482cf0c9a08ec34785fd0bea1324263831d124a25f4140832d14621d64334849510620acc3ea81cf1c4e09444f689db08ca0cf624b8c0e865b1a3c2fa85fd124a0aa41408319098a2cec7b785e30bbe27b40e7909a863b0aa4167864d0d1e17f426184c90b4221a443887df125a260418c823f05520b3c326823b0992131c14087b10a06355c21c88310cd2271c45f8a4e847f0aa4167864d047e1a3c2fe85f509861324476831d11990b3e154823f0d1e17f42fa84c309920b3c47688cd0c920c760cd85a110e21f7c18e88d305021ec447b431d8d1e17d411f88ed055217f4466819b04920c6426184c5205a17842f181f523ba4bd484342cf863219ac52382cf0623155c4bc42cf85521a3c2fa866b148e286c32484c3099217f4490819b0b4221c43ef82810f622892165c66b26b90aa6a10895a847f0c6434785fd0bea130c6b9831d06220cb450d89210596215443582a9059e207c4a6823f27b90cb6188831d06321a3c2fe85f50986131c19689250596215442d833912a6438406285510c9628ba19cc4c3098e03343268550865b0c6426184c90c8a0cb443785a103224bb416782a912bd0cb6188831d06321a3c2fe84c3098e215c42f82cb0aa2031406690e111f90c4618e8d7306321a3c2fe85f5040e130c2638a0d123e28443228a1905260aa44a5886f0622438218ecd73040e285418dc57f14410b3e32482ce8553130c26482a886330ac45004315a6de178c29e431190be03142a8430b847608f446789470aae24d214fc8b10ade0a7a02ec5330f6a1644123824500ba07bc27f939480bb017401384e70b810c269e98986835306a492742eb850a1742165c4c3098a023428e42c189d613a40078f1885631e0c5224269834a02ea103c68f0562180430382691262081c51584c3099219240cd846112fd09a61588269130a01444af42b58e9e000a158c783040f1324262820705620b04165902d0ce2072417588f726721a3c47685fb056a23ba175c2cb0aae0ac2173c64f0c9228ba15ac2d9056a174a165c26913010b0615882690582261406e895e85830ac410384c309920b0406e8671119e291c4a0894d059624fc325870508ea0b8e96c876485830ac4134893528460b02158ca0705621dd450442b1840e23941348a8712e1081e103868e8527193c26184c90525081e10382b105c6251c26184c90c02181c4fc891b0c920a540cd85a110e21f7c3d88a0685c7081c13482b100a225c2158c66f04d2130c26484c505624fac99c868f0c7e19544a985fb126a255481681c90ba621cc434859e85b74e946ab42b1856219bc13493eb26721a3c32985fb0c0e0b6c0e4936f12fa25e448182d9052a42b443842db8992131416d82d9143628a449285d3052a21d43eb8e7a85b71324262886910e221cc3ef85d3143a249c14a8e7a85b3193c167c4c30992167a158c66f04d2130c26484c5130a40b49f593390d1e072431f8a2f0bf6181c51b89310ba6066c43a886b0b41081e13484c9098a131c10382b1130a293c06e902d0ce21d644af81c9267208ec51786490d1e17ec51b866510ee1752158c2cf05621a3c32784c30992181c3ba893305270a5414987b085630b64338933905610b661348775130d0b3e13482c18eea0b02165c0dd0ce24ce44a942c1930e03744b042079412281c103874d13f5081e134897100a2251c11d82070cca)))) (q (q (ReplayFast.packedGroup 6 0xe3c1e784f4828f1e0464740f981f20e0c28e817e81f30e0c07c932726da19cc0bf847b01760e0412f900d0e6e02249228923059a136424985b5045607942f640f98ce60e0c0bf81470ebe12747b7876f0e421d0407c81c70a690c6e1ec83c2838f11ec120838104be118ca1e831b038e0f643e1873f078641ac2758331066e1b420bfc38302fe02ec2a3414382b213640a9808b09ea050c1e745478ce63b64281c4d902a612d427a43f59a520c9e3ba8d2a82ff0e0c193838702fe0da2193c67307063dbc1c3871b01763b64281414787060e1c2288307060a0c9c0a387ef07ea1ca427e86e106d211ec1c0906b0976071c11785ee87eb0e0c0a3832707ea14d61c1851d8fde13fe1c3836982a61e045c38c8f06d234a2273c7811a690fd6182838120d62bb442181c7045e069431183f4828f0c9418383830e3602ec27384ff02fe026c0a38d7109ea042c1e744ff870e02ec7b7845309b2054c27a8581079e2c4427f8ccc8a0713640a984f50b020f3c5c78b1109ff042c31844f58cc61e0458e82b3191d139e0448f6f1d15137e249809a89b31e0461944cd927a0cfa264c75f0b850bc67b090ff05e243da060c9f7022201e406042bf82220afa263cc33168639ec60f445f808e109c27b82cd0d3a491a058c0b50ce6353402180b1003201c403a933b0f722e0c22f8ece898b385c3f780b489874e4466c44c18ce602ec2c1857d121a2f1c63d805d2676042c4b189f71ae112d62c0868088cb13e43dc439da1fe448487b839d224d07fe9a380fb03fd07d6339929f03ea020215dc77b057507fe77b81fe88c300ac59a4459864a0cc46a587c9008e18cc29a81c70bd5115600282ef232d0ffe1ff815887ef02d40ac83f71ec5114e0bf8382887f1a6439d4439a3a60d0a170c0bb1a85022672a943b27720b84a248088883b4fbc3f044059d32096a1ffc57d016a3d841fbc08b1f850fd62f584ff126d0fbe19f88af07c70d14364833e86ef0ddc01543d98c6a1ccc23143d3804e03c4061431b860a0c6a1e7c58119010f0e2ff8684873f0ee40cc83ce83b7076c3bf87851a890e0e3c3878119ed0db61b6850b0a323d7a1b6d1170a263d7219cc1110776107a015c70d0e1600aa168c4e51496475215ec42f07d50aee2c185811a0507be31280c2838f07bc0e340f181be03c2153c4511cb624da125c3b905a60fd20f5d3b928921afa0f2c6232409071e0f28026817702ec0d0c781158902ee05d829102a71e045ef41478ef61e045f140bb828e02ec0d0815306aa070e56387771589068605d87ef028e0a8c0a9835502b32c7c3bb8b1c82a704a40bf40bb81761e1c3c08aaa817702ec15382a3160904a611f824a8177051c1ab8d11089e45ac0f58129017609a4a214147828e071c48e8153054e0a743bd8b6a82a7051c0e3891d1231051e3f78153028e29b20a9c7ef053a0a8c56a41478532297a0a1c63b02163bb2098c0450385049e00d850481e303c401340e185760af407040b99a762af419c83d307060ce41c382d1157a0f0c23d8e83178a1d3c1b681310006054c0ac80b916fa0a0c5ea40b9893211ec81481a106063a0c5e2874f0ce221fc8168849024e3cdc05c80f5073e3eb2098d0290342214c97680550e7e08ac0a1814702b204c479f41439ece050c098901a86db0ce41b68abc87a730a41ca8c5c86db0db46434339867234ea129c46f04a50da614885810f190ce61b48338873f46846b64339870635cc1e9838305a22af419c8d1f019a321c5ea810b05060d342bf868f0c0e342a19cc3d304920f0c1c182d1067240b424d8671157a2cec3f8872d0d1e371c113919d08f603fc1cf90051fa6056c79a43d387060ce4a118b7c87871e0c678435789060d5a1d0c0df0c4602ec05c818e8693509431e41a1874a1b32070c3490341005e33d80f30cb6005c9a780e115c90cbe192832f08c50e7e1cf80cf019a2d321cfcc5501962dca1c1c7811a710e060d780f120d50b4669d878305a10dde3b092848343068434b434983421e4a168cb1506920b44678436f8b5637820b3c08d02cd0b461848d7305a20da6930833885a32af45be829508ee0c2419c929d0e36347c24e8e7b06d21f543ec920f1012206c5ea8c870922042c13581c9039e334c1688cb303320f3c220865f06db0e3c61442d1a26221141c382d086d3033459d929d0dc221fc81680770936090c390868f06a61c5407f803d00763f4a01ec03d15610d4e23d8e830976103c3fb8401027a49fc4a283ec86a3191c790434f83363eca1a6d20708750d26184942306731dd469e432da40240cc904431d8c9e242a18dc5391cfd0c6607b829286230ffc5164309859e0c22185c19126290c2602b8abc85cf11f498042cf8f0234ea159c10b0922022c1c7816685633964a0e80bd01710aae5a092a081c3038405c400d858e47fc00640118e420042154c11724250a4e29992a480bb17e432b805c84f713e42998e3284ef4b5c2d340178252005a13ac483270106860d08a4484973964040423f8b2a07d40d593bc840f078c0f680da823709dc08bc11b022e009a0fcc0751e3217c200ac49b002a4f720d0c781034228f20d4c2d306f50686154831d034207e40d4866704ea192411d8349149d06a633382750c9208ec18c859b0986132426285cd035221d43ab886b055624c42d09455033e) (ReplayFast.packedGroup 6 0xa3414c8781166108fe1698c8282cb051c0718383047e03ec0d0805d048e05940a9827116c2017438a838d019e03fc99783b11fdd09c60b28153071a160424e867515122212134c1cf106907e60fc8362847f0e0c11f82638aae054a123c78118cd08fe07d8f6f04730d14331878119b64a840e787e5104a0dec1698c32844b033c59141fb8dca36820fcc3f308850226241808883eb14cc23041f1926e0f4a0f7c289056507ae0d7826881eb2f9407a40118022507a0f2c46f073d071e24b81fa80cb0bec03241b98706398201bc655006d05fe02e80b882bf14840fc413980de04e20a1c3a51ce90506814830309320e947be847b099904d635d8d5a825311cc59f40f984160dfa07bc6430ea90396140897681b3125490788c504e204146e2871b0ed1019e33b823f01ee039406c811700ce09e207bc677047e03dc08d8067022e030207bc4810372096a07acc79071a312a060d21308a207bc57240bb88f6127474189450975017602e81a0816305fc00240af83824162056c6730e92361c07e405d87064e5c02e4089959a03dc1f7405d811202bc03784d9028e0e3c056805d070611ec05887ef0bfe07c47238e57084e469a058c47b063502be26c8147071e02b402e80bb09f20f0c9218344815b02b41c18089098a017423d80bb09b2051c1c780b1178a50ec2b84089815a308c1c1808900ba02ba044c05d015a0e0c23d84d9028e0e3c05887ef178a054c044810b047102c629986730cfe05046af8d5d0c3618447bf40af88f602c202ec05d070602b413d84f9015e17fc29384e1018102be1c180ad00ba09ec61180bb015e408c07a84e30ac21c34060c01101f502be1a2814709b2308c082827b0e3613e41c3852d0bee139c0578153092218ec3f187e70fae20341ae835f05a610dc6ab89691ede03ea057c27b09b20d140458147184604447ab81fd05a62d1202ec383070e02ec05787ef00ba026ca238153028e160c047900e80bb0e0c0578673015a02ec3af8f6f03d6017426c80f9098a030207cc383093a11ec25d8383015a02bc3f781530ce61d7c02e84d9093a1dbc3a087710e4600ac7b781eb017603e411884591ae2042c0a340f98ce61d7c02e80c192c6124a057c0bb018202bc05680b50182050412180bb01f2355416b40fb8ef61e046a240f98cfe184405d83f6818302d4339838308f602ec24e8f6f0ee200440f584bb085a0b1424984d8815f511c2c18128815b03e406084f9070602b405b847b097a125c6f580af286602ec04d857108be4b0a07cc383015a11ec25e849b015e50cc05d8502818303e41c180ad016e11ec25e84971bd602bca1980bb098a0aec23d84bd093612ac18682f1018103e61c180af286612d407c8383015a02dc23d84bd092e37ac05794330176026c07d82f081f302bc6e280ad017602d46a140c182be4c8c03d839c815b0e0c23d80bb01f20304262806f015a1fbc2ff92e9026a091c0e3910e815b0e0c07c80c100de02b42d680bb015e0f140fe943b283e0cda060c0f9070603043f784d70b5a02bca0f838708f602ec04d900d2876124c75c8021064a109c25982cd06d21a741208ebe81830e1c060836901f20e0c057941f08f602ec24d81fd03ea12eca1d842d0586137a094c1e5013503061c180f9025202bca0f8673017603041ff84d909f214b429585f721c6124a094c97503fa04a421640f9870611ec07c80af1416050c80680890fde18e4a0f80bb0aea13e42608d4b05c1050e0a183830a3a03e20a1c38301f202bc5058625283e11ec05d900d04c2022419884de81f3114c27f8453070602bc505941f070e02ec07c80c5028503e63128842815f02bc1c1847b01f2098c3f785ad044a01bc974932303e20f8c9ff82cc844b02bc131856f07860f3c1c180af01f2098c23d8bc50b7e08921e7c38301f23a0a131c0f9015e0e0c23d8263063701bc056931d0b5905fe17c817e84bb1b141f64225817615f4178809a83e34aa4991833e82831e0468a808d163903e6057856f070611ec07c87ef0b5a0504262806f25d21a540e385ff0ce6149c3f6932726da13c42c8890703e217a20e3c425084e12cc112831a828302bc07c856f01760f0c2be910d070602bc2b780f9078615f43f784d70416044433980bb084a109c2598f6121ee071c3af876f04ba05021e1c5ff0a5905069318f611c5e43dc289833505ea2b4c7e687a3028103e607c80af070604442b5856f04c602d40378695015a0f142d68049093625d429385f70786026c25a8454878719cc33f876f0bb219742644263815e04442b7826301f21fb41c143458f022c7207cc0af022215bc05d80f904c601bc1e28337896a0b866ba809a84c702ec131852d0a5617dc87184de84c702ec2be8f6121ee071e17a809a81f30e0c05781111ede004421682c5017613646ba858101c71e0469440af870611ec07c80af178a038a07dc22504622e1405840e3838e02bc07c936d248a038c1c1847b016e13dc27c80b081c703e405d80890ae21362057c0f901c603ec0578d4c82ff0bbc8c740fb81f20b82008c49d002102be07d86731d9e010c29c8573015d038e07180c5038e0e0c07c8f3b017613640a9817f028508ae23d934081c7071c993838301f211ec0718439068a114418384b90e5222bc27e87b904c5079627a8152838f03e4741838282ff)) (q (ReplayFast.packedGroup 6 0x19e4299941f0e461c84069876e82db124459684e682cb074c5dc415983ce2c12097c2cf025e0e0ca1e849d01f504be174838302ca0564a0a812f050e06da097c38305d205640a38479092203ec0b294151ede0d1409781c309cd04be008849d0ebe195c097879502da12f20e1c781036e336c0cd866304d105661c18159028d059e1c6933282b30a34186805d02ca124433181590386363c08582e70fce0c041c6880d06be1c6c13d94470b06059a186c30d051b0a341488a5e861b017424886630342091ca198d8f02160c041c687bc85d301a40a942af814a0c4201fc65b007e03b420e42a38ce651020f4d2250c4e06c4120842708f2125c1dd84cf065e0b720e6c1cd108901a603480c78f0232ea034c0fb00d212a4a1e8382813b07a4220406981f62a1c07d8383055e0d140d082a3095219f472d936f00ba0c343af82430cfe005429d809d0a66100c21080c7073e0e3c0f981b5251212dc22192f505d23ae47b190e700d2446a201c2a3002a4dbc33e84a90ebe19fc39a84030cae182c7b1808b09b1110e2d88de0855f03ec1c184a908f20ec425e4129871a04a213ac8810e69045e13a865906ae0694312811683cf1e1458e41e19a1e048c33d8bf503c2079c99d80d7277e0abc9474441870a07c658c81f082530c0409441fb83f6202a014c48b00510c86765832088731bcc0dc4437950e077a17ac3b905a629940eb8778804f4fdc013817480530a2c01442ef85de3dc417a9144886b3e2c888821320f50bbe17782fb1ef106160c292f4883f073420a441388d62672200d0e30079036633480d887ff066423782510fb2206c0f241ed83da078c02c43f987562f121fbc76d0465085e24a8b2c82e7066410b817303b90fce0558605046d0fbe0cf93a7127505ce0b987cc86a724ec9f68352812b141c04a4369886a0fe21acd3c5083d09ce9f0879904e507ee4128d5081a7313c06941f1848622c4254853d02062c0c1b4411b884607ea08bc0eb022e046c0f381f0804f047c01341a983ae4f8492981a886a711bc70f43399f8a4e9449d4307860e1c02188c09f004d07ee1dd8bec836b128c940917303f61dca0d3c1a7036a009a00fc01f162e0c441f7833906a60fcc8168b1f1676178c347435387ee0fcca118b1e86732c441a98b1d06960ce21a9d42114be0fdc58e8339163a2b54066929d16761b84338849b1cb640b4121827d06b20d4c34743f7a52e297a1f7c3ef07e71dd458e43ef86220fbc45f8b1e87df2c5c1888b1128422c7458f88b524c23f841accb130c962b5457a8af90e0a0c049718ee515fa0e1c1ac407f97ea048c03f85af251e1ee2130c5fb0a4d06ae02c834281b7120450781ab01b609821f1c0730ee50f0e091817886eb17ec29441f9a34646942a58fe8803f2c5c5888311003e07e458e43638e7e44ba0fcc33915ea1c14a118ad51fc2104a00fcb11163a007ca118338803f2c741b18a5f0c9611ec56a8e7b019a1f6443681f915be090c24d867110fe40b472d8105097a12ec1c3834d0afe1a3c13f868d161619442fd8b13162a10042c78463066a167c37e801e83f30d8c52f8b1d15aa39ec3ea88211012483c3ce84770eae0ce456a823b14be4a749cb871b15f212440858a9304d62c547b78b0103f211046a88aee86c722fc58e83398eea2c7a188cb1d0f062c12185c42f1b59097621c845704b90c260e881dc84e306a49a5823e802b005407141dd86ea242a0b9c6150f41035606a8b57033a2dc206ac1990336329a04dc09b0fa9012e0258f58802b00541c140bb8faa21cc4a7409b90e648aa00ac17302ca077400a82a30616026c4a081a0802b005407d809b88fa126c12181030a7a22c41aa86e1017e0c4200ac9750936090c33f89410612198400a867d020614f49b783551cb61b8420783c305be4a1c05d80d4802b19041f181c301361a1c045888b0fa200520eec1dd053206da0eec17302ca077413886610c82091c0db87dd0fae222434385810aae0682138c557017107760b9894104e219fc0b2817312820c2433086410d0e222c3e888890fae19fc0b2817312820c2423d80fb020614f4370849b04860ce40d08311098e115c1818363168a07741cf80c70842105425b8a5887c71604185c557038505ce07d8173070609e40a98165059e07443319261028e124459688350616139a138c581034108e63f28825035105ce07d867f04e206e40b98165059e091c0a99261028e12442ce87e30fae1f740dbc781170d05ce33f81b7117e05ca0dbc165059e054c0db858103420eac1f187e3067244c411c83d886731f5c3c0833887c7167424883d9a4c2051a0dbc15303a219040db8491272e051a1bac19906e90f4e1c48edc879f0e445624041890603ac02043c3860a00e45f4439f88f6031c1cec42105b90e3e23d80c708424df21bfd0151a6901069b788b105be010412d433999761fa45c340c78ebe11fc539830509460eec1218db9058a0b0c03980c715ba0ce41fd43698dc20c421b1c1d3066d005600a821c86bb3b0c9ba9140802b086c0c881c900290c6e08f831a866f022c10d431b814205ea0b2c16505e3498407d42e78ef631a2170cba30e0a2f7a16bca6101a229c2166c04301650aee1d482e6856710840a14165868a059415982a303410ace1c18557068a059413cc28d02a508fe246823e84e3) (q (ReplayFast.packedGroup 6 0x2ffa0d1c00d0b36128c0d1878301c6326a0d1c48303620eec21183e9151e105c6b08da122e500e60068483048200e464d4099801a005c04c8cb7158207a40634099801a005c04c80c90307060c0d08bdb051e2b020d0c00d02c229e42e88aa2830700346498bad007e1742064c00d177e2a9c0448cc48133003400b8019009a06f40068057153501362418241007e00e60d8941d0072108c19582dc807f00340d18a9a806f00340de402d801a32d200cc00d19e9005e0d28783007e069407b8017003203743d98182803300fc07b93350b96005c3a781a1078e166c39f80dd00320e2c8df401981ba0eca00bc0dd266a0f1c10588b10952220c00c83b30716005c01b8099053e00b40d7920926a2013402781b70e7e03220dbc603085208da064cf81232246cc17691af0dbe143406441b38efa35120d2c03f00a201520d0c019007d01560068057158900fe01f878300a9060e3ba8cee82ff0034644416d801a1dd456141538c8e150c2a2827706a1051e323886b1172305c2d3854106a1015602a80f7007e508c097c7751921015607b803f00aa508c3ba8be080ab04bc07b80552846214c01f81470eea34da0a3c10b08fa09cc8068b8e80ab00fc02a80d38eea33e202ac12f021603dc01f80550c06499c0d9838b0766239c38a8da5206a312c3828ce880ab04bc08580f7007e0f1c39f805507160ecc882903701a605540ad8ff11f0201bc9914055821633b432a8483240a064402a801b0cde1d7c333823d0b9609042c7864704e610145fe853106921ea2097c0f7007e04a6a1181098eea2b1a083c85320d608d411980df062103ee0068abe81cb0e4424480fa807f323c5ef8ac501ca119c1e7803f01f70a3c6018a9281ef00345ca40f1801a015a072cc8f17be2b1467b885308fa042c8068d3504e6336a070c00d078e1bca069c73f236d031e006885328462f6c6458d310183335c044c10b04e502061d4812501e60b3c1518ad880d3122c174403f891600fa00ac303074a11ec3848f7d06ed00361c180fb001a054c0408479002a01a2006c00d093a02040d08291287a034a034cc8d00d102060638015802a03ea00cc089034a07ac040801901e102261ab8099089e120c12d83a12409020633d81af034a07ac04080c080bb2a4462340158cfe06e41e3808906aa005400681a1053a06da00ad261078e02241aa81b7001a068429e81030dc21c6c33e8243093a1d7c0a38015168a220c070824700ba11ec0bf875103861cc48ce84631d06136442483250925038624683b908de08ec91180cb06020e343ea87db1e1e2024403861d0eb61d740b3835b063e04140838109055a0b541fd80e10392060a00ac3c701120d540db800d034214f408186e11b3a3dbc3a1834501720054330897b0b065134072828d03ea1c0c094824681cb05b40db40e3884a2bb2044c00d0342054c148812f02fe038c1a2801501121a0c2c1944d24c2051c24880e5165a06dc18c84e6811300340d080150cc625ec0db84d903de051c81483a50111038e00681a102a60a44097817f0cc649840a3863b01c606dc576842505e9038e3f187d7001a06843218de501ee094c45084e70b060314a26829301c503de9078887001a03dc0d0412f82a6091c1ec800d034218ec08584910fce203470981668177126c1b2400d801a0e0c05d80c7025e0ea413d812e801b003426c81d7168a0e0c0ed80b6801b0f1c006842d03af03ec7b781d6801b0e0c21283c701f613645a2849d0772076c741925d048e06dc15c81d70fde054c143839f09ce17e400690e683af1e040eb41db87720e0c07d83ab0752091c543814708da054c11e841d03ae50cc38d81fb047d075e69d80bb817603ea0b6c5a309cd02ee9308383017605b40ed8345036e051c063864301ca098a0e1c345168a06dc14c864305cd02ee07d8383093a50f4063838303ae051c204855702a612441af824709b2109424e943d057202ec85c90de81770d7c806824709b2076c0db8447084a50f43308415039202ec13784e70fc61f5c0e1819107e6513419e85b483af0e0c2048557028e1274a1e82f5175e325460081d70472299217ac4d902a60bd45a24409870610241438262883b0ae41808757091a0ee4736440983b606da05dc0bb1bc90bd624882f485cf074c0ee41db83b650541c141db85ce03ec0ed838308fa214c8068147150e139c5a284d90352054a202c7572165092e248824a83b749840ed41e383c64eaa0edc2bb03b5100e038817a87f334d40cf8cba87df11bc1f7439f88de31fa08bc6472459010608b804082b3056458b438f8c923a4a1b6c47d28590a8e08f82a286bf11ec1fc4015841600520b6c3c702d904be1e3812e86a7120c202406380c6001219ec803058e0b24834800d06da003c34c8e3681e70ea49c440a38e0a33da01fc4891755009e2048449120a069407980ed0ea64fdc01380a3007d0cbe2df93168623028c304430d87720d4a178c1a916850ba62438bba844b08945948ba0819301849ac80c885cf00541a240d3878e0bc406942cf824a308a146c533166909ee24c940483cf438c0f340898606022213cc39717dd09a617c8bee83cf014c1f641c388e6190c128416d80d2034c13c834481a70d141c18479067a04bc0a38069070603ec00a85cb02a607440b68657093a1d7c00a82031c0a) (ReplayFast.packedGroup 6 0x51c52f812914f603745368199093603ec8168775158e2cec20784bb08f62a54358833c821304a453d831f0211051e0948a7b0936051ca1e8054828f03ec0948a7b266a2a943f78abd01ba29b418687b3157504a607d81ad0252297c07d8319064a08f41958abd0cce2b140a986530ca22adc55d819f0b1e4b8c0a38a95104611ec9cb900d151a2a6455293ad0495054e327832b157a199c0948a5f01f60c9411e8775158e19bc34586031576067c2c78339080a054c19ecd73156d0cae0948a5f01f619ac2fe868b064a0f1c07d8651063204a452f873f158a2aec3298ab725c62a5423d85fd272e40345468de315322a94169919e835b29b4a11833c825304a455e81d10cce0c9407d832b158e508c536828102e504a656280fb035a04a453641ad86922a940e7848f158a0c94140864f03590d265628f6f02110d1616c8054867b2b1c195c77515890c96562832502110c6618c8aa8864b015418c8aa901f6515452f942314da0a0418f8a7b01f62b14a118a6d08ee515452f82d9154a073c831834b15750c7e07d866f25361c6c23c902d10fe32340e493e505b2041454c8387154a088454643198f062b1203fc07f0623155c21b407f9a1e01fa17ac29708d6418a176cc670eea31a203ec24306ce383c03e42e98ca65042170c2e1179905965a7932f16e9043e0e881648013024c087845d08960024381834112510b9e22d802107c9037624d856705ce037407d42e781ba03c216ac1b9156a026421381b883d3111c71841d7875606e20e1c51707ad015600f8cba805b082c1248ef2803f00b400f8baf038601545ac41c3805a1dd465e834b005a007c5d78783193a1dd465e864f08ee09240eb8cb303862bf4656873f0382066c1c7905910da0a5445e8a9d0eca22fc60388c083af00b40f4802d003e2ebc3c18c9d205a070c57e81d716b2066c2cd81c10e7e1dd465e908d0bc62cea0ebc01f175e00b402ac0dd00a9070e016801f175e070c54e86710f06327424d81d71b8e02dc25d838708f61dd46208cbd032a31ac1808d7314aa32a20ebc68f0059070e00f8baf0eea2a1c65e401f83ae2d6400f828115fa00b4347860703850b3e33381d1069d07a689f8cac80ab1e0c64e401f803e015464e401f803e059c0f48cbc82cf00b433793eb148e194438a88c106c5007e65d8167153a22fc3ba8cbc801b003400f42b1801a2bca156c00d11fd0a8e0068db4853b00345d34161801a058214cc00d176d0a4e0068dd6852300344ca428d801a4ada143c00d1a7d09ee006858c84ef00342c54273801a33aa137c00d1a71098e0068bbe84bf00345ec425b801a33ca129c00d1635091e0068b16847700346304239801a30c211bc00d185908d60068584846700345a841fb801a31da0fac00d1a4507be0068b8083d7003469741bd801a35020d0c00d18c9059e0068cb503d232f494e871b1976075c5ac816718823a0c9cb838718d630040858d73001a32d465d8137195203341a687bf0342022c347860715f9059e0eb8b590c9e06f43ea880924c231ac248810b02cd07a63ba8cba83b711cc24241d7801a508465a41c399421bd460041bd850629d20dbc5f511cd06c621880f901ce413a0d7c6d90dae44f20d2c7831551068e296816d0a55068654e8ca10afe32a20c1cb6905162cba0b6c60121c5039633780e50d1d046e9308038820f1e0c5c340f7817a05ac767407f8ce201fc34640e58c1a194434640e38f724cfa06fc66f148d0326006801f04060b4c85b81cf03a62ef2063c46b246a25fa060c0750a0902762b482588133003421c408989162f5202bc0570f0634ea02bc00d0f0634fc3c180550efa2e1c02b8a871a89015e5ef82850b464dac69a40558f0632ea01fc0f70caa005c9b880b8806f1dd45d9401781ee005c01b847d09324bb425d822f27d100e601c878301a500de01f87750f0600dc67c403f806e00e66a2877d19ed00de9308017802e00dc8cd8039284631bc3ba8c6c807300dc8cd80170072508c01f80572846214c06e919b287e1dd402a40578eea2a8201fc017006e00e401f943f10a603748cd8bb1192e02246574055976632c40448c98807f00dc8cd8017153d00e601c8783006e005c8cd8c9c807300dc8cd8017197500de0bf8017006e015401c803f093650f4026c00d197100fe0ef8039806e4dbc45884a900720d5491f82b1076100e601b84a90cfa22c49b785cb00721204158809c8073003402a8017159100de0068017007200fc01b805702d900fe006803f17b603045604039a87e077c01bc00d002e026401b803910a61274a1e8caa8073003401c803f801a00fc4298d30807f003400c803f158200340b0828f17b500fe0068a9b19262eb401f836901c900de071800d006e026400b80398072120402680c702c20a3c12f8bd0818f00340dd8ab8809b00346c24039801a2b2201bc099002e037c006803710a607a465540378072013401b802c8133005c04c811b018e1e0ca2a80c8818f003400b8099020e03240638ac08237003454d8c9301122eb2083c00d0305026604c801701be1e0c071800d18922a9c64d838d0602339a06fc0170236003465b4099801a005c2e5809903461e0c064849d070206940d88427247e0684a0e8fb506a60cc406f83bd1406041c0388a5915162e6404488ea834b00346498bad0352))))) (q (q (q (ReplayFast.packedGroup 6 0x31e14b80c6836317d44c483ad2729033e06680cf169d03c6078831101f506b623f834304ba0cfa071c1f10a7902b63af80388153188c812403d89460f8a00cc1ad03ae02a400c800d01de194c3ca401983ae22d401e83ab035a10c40eb801903f607d41d380e3007a075c9bd81fb075606b40d881c101521a6421883a70736368452c8eb906621b3c93881d8815300f41d581ad0862075c9bd801903f607d41d3813704a2096405488d50a56061c119910922163d6c2cd835c81530eac0d6803d074e006421889f70072361c0568537015102b61d389f7035a075c12c8a67001a0eac0fa81fb00324dec01e8251086219b40568d8701fa02a42bb86a3060e047c199850514b218040d8c1c1036109661d583a7035a07d40fd801903ae4dec01e82511ae610c400682590c0217ec0e084f10be60e6a12cc431001a497c27484ed073617d42f942518862038e0b784c301c6148c1ed8075083602cc2f085f2846707041078187029641447a09053006a3b0c36b92df10960bec92c904b09ba258c128420f85a2139426541dda13e3d941079056807b006423f81d707564cfc314803d0652096201ec1d71ae604241d5803903ae35cc45a823304a206b499f862904fe098c00c83bb03ea0eac25187a91ede0cd4206860d007a14940ee4263846600641dd83ab1c4a388c1318273221a444401c84a302120cd42a68fc884e7098c00c83bb08fe07d419982dd07ce16ec0e542639ae6075a119c1fb035a0eac0eb937b1ae60766006823303b10966534803881933d1428a8f468033075c1d58133075606b400c810926f60e9c6ef88b5019210bc11985b504a30cc419984008467003414b810681930eac1d381f503f606b400c800d26f622d46ef810919ee10bc63c80c90bf608cc198833309de076401e40c9801a032412841d983b22da2128cbb516ba31c4660828109220b3c66142338b6a060e0c181d9852e0a045e0416da38a47342a58ff682b305b427740199ae605641d580191ae62b5a0ddc2590d4900666b98251074e377c90580ef03f607d40d683ab070e02640ec81bb0032334432b83330fc216e42db82bc83770c2c119401983760a6400c826304e611dc392429988d612c441c87d712fe07aa128cd731695088603a8523251d07ee54383ab007105660d683ab02b107d61d5868f0371079614082ce837b009c69641ad85aa1a3c16a86070bfa06b41d581bd25961e0c0138d3a837b06f467041dd892604ca0dec0271a1506ee14c81fb0922098a0d6c1ad0c060b520d6c1ad0ca20b520d6d2ab05a905ce312939c82a718943164117835a2da2075c117051203ec145828102e611e416c930512d2073c07581ef16fa2d0c5a9868f0cd60b4c0a9849d167622fc6e585e302ca1c5485d40eb822e03aca10826e81d70a04145811702e60b644b481cf051203ec23c9305037a188432a8287046e05fc16980eb20d606ec1f081b3093a372c3b790bd0bc6467a0ddc0b707561c5414e90c481d7195411b82870c7e0314075829d037608ea0dec10910861964062940d050e08dc0bf829d0476192c0ddc30107123b920b9cb6904b60b2c6784153970e04a63ba8b88822f0a040a981170251054e0dd88b503dd04a60f5942116f1045e1458281022e2da4a10825a822f0a2407d828108f20b649828969022e508411b81a902fd045e1788b52821334a4193812919d2045c00681f528462dd40a9817300aa042414a855701f505ce0948ce903ea054c43f8105205a0724337929b0e36127423c940505b2323460f8387199a0884640410983ea508c5ba8d29022e003418e87d9103604240f28ccc821304a467481f502a640b40e4942316ea045c0068f6f0212347a0a9c1f528462dd46948117001a2f34140815300aa0c743ea8821127233347b78d1f0cce07440b94153822e00340fa812919d2508c5ba8bcd050234a423b93eb05b2194466687251a35045e69481170f0633a208bc153022e01520a9c12903ea235c0fa8d2902a62dd4a11832682a707d46748d290eea34ac337921502a63334806847b18ae347c0cf893b10e21e7ca188c1e82a7347c0de8bcd01ba2dd418681531a3506f60fa8c21105221e49f0936b1a35054e3d981f482531e0c6944117a8aa0fd2013c293034a054c0948117041606f401382eb050a172c02b81dd0a0e037c3c18cdb1a52108c26a8bf12211045e09481ad022e09440cd815284a3077428385cb0c1a19bc9fd800c83bb06b40948317022e054c0cd81dc822f11ac1428b371626192412887d910da045c58e4317919643d2094c1290329092e0de812915be2f4c597897f03361f64436811717bd07763c18b1c837b09240d641b38eea06f2013c2930cce08f43c18b1d170e466c9bd81b31a6a1cfc3be8d451666181c68a81dd004e34a20eec58f0a76191426a8715065a3dcc76a91e723c614bc43441b3970e180c9f44023a336008c00641ad8526508408341a5895600e20cac78317bd054e3c18d34828f01540ce8b7882531e0c54381b281f703ec562410982e6184c0ee40fb834a042402a814714be04a453d80dd14da066423b864f01f640b443f8077039219c40a98aa503ca1dd440c881d10362b1c410879d117a4a6c59d831d04aa1d9437080c5243a123454c8195272e2a5466383170ca61a2c2f190f30fee236a0a9c10900aa) (ReplayFast.packedGroup 6 0x195490480451119065e1d780190769064614083ff0c260aaa046c08d0021038e38a80e305c23f4204ec09d0a0906266068b39033e2fea038c0710465061e009801b016505fe375809a82cf2f040e88cf082c306f4676413b978233c42198c2e82431534593411d8a920422064c0c90021020e36392d2800308d415888630002020a081c199033630fa079c47720c50246048801081cb05b47f985491fe9026e295820f0021010626a80108057026c6ab401182ce513c00881870aae00ac02081a11a2d01060a58b6f0022048414a9372805700ac00880f1030d00ae0088187093619dc818868f0bc62cec6894011803e00ac89f801f00561944008867101e605fc0a58b6f00824fec68a8e770322039408e8533020504763af8d128207126c12182a504e9039602a814b16de03cc68a8e7702fe066458540419a2a03cc020814b16de03ec73d8cfe8083155c008402b81e6052c5b78d1503121ec468240159ae6007a008c18900220474079801f02962dbc015846f063a242c6f281990c2e1934683824d1a02031408181db18a611ec0728c7d09320e94181870902760cfc15b833b076e0f2c40c881d00821f4c6648197002a19ac93981b081cb0624079814b16de00ac18e890b0c9a34046f28d0703320474072801e82070624079814b16de00ac18e890b0c9a34046f28d070332047400f90f50206039624881b7185e3432015cca10023007c0bf934d0022003406f8b0e8023004400f82d9199204740e7817f1a26039445f801f167611e4008802b05b2332401b866b148e1c540b0909f278244aa0b0c1d718f60584628402b897612746894011825204740a58b6f01e6345473b819108f2007c0bf801119920eec2108775151e2cec58787b11a11004668a877502962dbc0798d150876031400f817f002200345878b0714b62cec94e87970ba21b84578802b161100460a58b6f01e6345421d80c5003e1ec40e78d09155e39ec67e801125421f943e8833718310046329866701721e54008402b8e8200aa094c8b5003d0476079801f02fe052c5b78adb17921ec445a8bc2805700ac47040f383662f1c3ea920f031203cc094801f24c231ec413811c825304a468b40f38312007c0bf868f0c1a03cc7b78cc91676178c2ef81b3178e1f643e887d51042483c24781cf04d6426c84e821b06f6051414640f383660624079814b16de04a45e58d19194a342423b82d90e4a3322094c1b3031203cc3ea920f0eea328c5e482d9025106ce00f86710d1a1a3c328801f205a05fc30685e3000506860bf80e481e703cc3ec87d1032e03cc3ec87d1003e05fc0a58b6f0c9e2c2c6858f13061207248168bc6832f007c0bf814b16de2c346868f13039207448168bc881e7007c1e3817f0296065c07981c10e7e41620cbd13f003d062600f8121824205fe00f88d71a26007c0cb9335030e10940bf83c7241a06220cbc17f003e33240d0920d0296065c5b741a182fe332400f814b16de0ad40c387b3032f342c1868d0482ff065c0c3817f1941065e24d943d194105fe16c94550569059e87a8ce08297508400f41299bda3322090cd730019047689f8d0a820731f46718037156503ce0c892ed0295038e11282d714ed032606485190a364202070c1d1039e301203ec07d06ce29cc16f40bf8776125c0e6409988ee1ec43ea899d1012208417e896680cf11e41ce401f8372038400f4041891e08f441582ff17b9007e04c8247003e015407980fb01c6047412d8297051607bc12f82410902019c090875f0cfa4dbc45884a90082396c16f8be913c602fc081412183be0476071805501e603ec04c824702420472071c055037203cc07d812908f20a1c04c801f16964c1411b817f05a606cc24e94051bf6006484b823b02c2038c1014161a8661c6c13841298132091c00f8b4b0392073c0e9825f017609ba079c0990252058204cc1b9013251540794129848e0a54150931b03de037412d4121850203aca0a81ee823b155c12f40f383660a1a00fc29304b60a1c07982d9003d03ce1e38098809b1284539929f03e60a9a01bc3a9093212f4224803709320ea40928df701e500de24c83a9006e02dc25e840d0099032e82382111e9502061088f48809b1124a054037806e0134143403789320ea401b808124ba2e1a040c03724de2f7c06581f5084a0202065c281000500de01b8fe703ea10941d4812502f205ec16683a9023a100c065408181020032026c1f5084a059c026877504a5013626981f502ce0134094864f08ee0ea40908199063a1f643ef881b11861dd411c943107a21d940d082b70e06136a0b3c12903ea10949cb824709a604840b3819908ee39dc3ec881b003e0a8c1e84037825207d4110803703d6134c39f8249084a07040cd905902430ea424f8281097a112412f83a9093e04849e8840b11c500de11084d303ea1cfc0948249084a07041d4926f1676065c01b819920b20a043ba8b9f0eea2e941288950806f1cfc01b819b0eea32c201bd059050200da110c1f5084a07ee0068d73048d0206092808111ce22cc079822111f504a60fd8b3b057604a2128c2c7267a011c0be42338be602ca0fdc2bb03dd032e0fa842509a60ea4a13811d019507d61d480b683e3194c29984fa83af04245f787051865032e24f835880bb033c02e80cb16c9051e02a8199028d)) (q (ReplayFast.packedGroup 6 0x5bc113801d040e1edc99540238082007c006816d0056006401183bb0846016c055809f0152180c2fe8227045a10640ae8207049a0542054c09f02e205bc00f80190152054c06182af034e078a061c4230776030c0bb845108921db410f8e6880b7094c00680410846007c01186070c0617f45f883bb02da00ac0cb8207049a016a103c49f108e3dec995417580f605d20eec223040e4822034c1f500223e7a020c14b001a094c00f85fd0c0601040ee82550f0607740b6801900d209c412e8b7f17ae0a14139427182da00645e98b7b184e316c142839284bb00640b682e102da01a400c8165050a0bac1384255801a007c12986030bfa052c02081dd02da09545bb8bcf1a3a34841758cce84ab0034129814b00821e0c0ee4041803e17f430186070056095413a8b69003200ac13a8cf704ba00ac67b864f04ee09e40dc8041181909e665f8ce527c235f443a40418b1e01041714277805633c213ac019070e08d42458107050a12c441b920f0f060a14245827114ca09ce6158d210726317a138cc0b188a0e4c6674255803e181c12a819582da065212ac16d005606e45c841eb8e7e006438a81dd23ce3ea410791fa812b02548ed81eb1f2502561078094804f009c614423f91ae007a0b6ca87047d04860f78f6081cb05b409080e4847f00ac01c41dd80560064051c0a3189502060ee8081042608347a7408181024112051c0a3021108d62358469169d02460488f608467066c0ce8b24842f2dec0cc81e5995e066c5ad410382062d3a0e1cf6f035200e20dbd201083205f20d4c02b226105460a881f503be445a0d0c655003d057621183bb07ee111420f4151a242073488c41498ca605ec0be807701ae19b429982451e3d03be33680ef14ce3df41b741358fc21e54969817c822305740d940d185f2075a00bc0170171025e12381b905062d0a048c0112231016e02d8090812b3e6c0e18fa081233d740e68f5e80c30f6c0db405f80be0e641ca8c4a80bf09e4608405b83de004488b400b8016454201dc23525c208da005c00b1ed645240d08005007640840a2805b055a453428f914b0d7600d402f823710ce1eb49b190a50352025202fcf6b034244dc74b86d9012e500411d403b8076017c8a6403b801600ec74b8111229235a48de8f6b0342007c303800500c20ac429d8235001a0344426405f801600ec74b8f6b2292068400f8607000a147c9b1914b214a00d410b853b25624e0c119403b80163dac8a481a1003e181c002803b226e017c8a6851f26c607948a590a5006a085c29d813480bf02447ec803b226e002c7b581a1003e180400284f300c2026c5f591530d72262c02f4091807644dc0058f6b000a06840a8810d2296147c8a6878900bf04448aa403b80163dac00281a10db2017c0488fd902a200bc0a4809722961e9c28f8865229a08e43c4854d22aa454c8ab91590df600ea048c00b1ed6017c36c81a1000a08fc8a6851f22961aec01a823b11324d5c048423f80163dac02f86d90342007c30084f301362fac8a986b904761e2c449400b8342148c8a6801f0bf6002c292914b0c0e001409c80011fb1085e0d4800c83cb1b542b791548003152c00041b7908e106a0d0c1a11ed606f400241a9842243720d0c1a122964d7c8ab41a1839a45341ed91588123024404b40d190ca022c11b409182b64372015c0150212007c0158019070e1a3c0488557116a03440db81a117de2e8c62c84910352003430381b8836f068463440d1812200540158019003e319c6a28109253a508c9f58c330e362e1c31f865101a211cc0db82550faa1f6c4048807047e0f4c66d82b9068906de69a9423170e0fe40cd94550019068632587050602237477281a1116e03140688809104243845a18b8905724a7402a871b05b2259c4b441a9a846319c12e8b4f036e07946218f6f18b902460d485570eea00540068767003e0064a1088b505da2f7c6198d35170e0a04239821701221d3469d41a98aae007c34786030bfa1d9c00c87750352125c21282d905da34ec6198d35283201541388b8683531dd400f868f0c0617f43b3802b0b8e34ec69a8cdb03522f7a138c2b907dd05d67aa8174825f16bc99f402b805609c41d4812e805709c4129801f0752006406f942304ba00ac2fa8f6f0bfa0c540068ba916a632140db8c7480570ea40158a87175100ae1d4801904e2007c06f8253005600341398c3c80570064138801f284609741d49423190e2d4c9f5866703a20a04328802b190909cea1194550c063214084805525c62d4a138c3a9191d09be2a5854f1f3d09ae2a48f2e84b717ec12d409181222672130c4f904c1098e3718f2884bf1aac581425d88ee11d45a7403b8dc200ea071c0ff01c5096e23292aa84b309640dc825b14c60a3c59c425b85060a145414259837229bc5c8829b1641094e347801e849b045c1268285048d09360dc8c10803b007400f424783722e6a04bc507012d08ee28386f68473141c13d42378a0e09da11ac50725fd08ce283823480231464008408f811e0042110c57f0021083e28b801083eb145400841ef8a2600420f5c5110021077e287801083b7143400841cd8a1600420e1c509002106f628d801083731bd400840018a1e000205fc421017d06de1408724821b145408641b3806a070a0d8c44d05cd068623a8320833f) (q (ReplayFast.packedGroup 6 0x1840a8812d02d6078c126412d83be091c86482672071001e0cb8175003202240bd809b108e01ec1f885050dce106c09681ed087e075c0034147802a08c409ac1ad003205d40db817b032e026c03d85050dce05c2088c16b04e101a60ba81f480a3068409a401f803200540db400b834e05d40ca800b010a0a44016873f0a4a01a4028842d003e04240a481e70382051c08841498212125c39f805500320dfc0ce925d0382044613c85492105014600c8137238e473c11c854922ca04248538250805b10c40b0802d022205243238cf6805b05840288287005a045a0a4c05502c206740888cf102ce08646fc922c822301540ce8111166e0a2c0a5802d16f904461258bd4801705d40d3814904560224062817503f601a40ca81a7026e01540a581470556044414e81b3001504460fd82f70e7e04442e482a485572d0c61283391851002e00c813720e2147c2e482ab0dfe002a115c17503f6069c115814b028e1cfc7a54111828e1cfc13c811121050aae87e821320e50a96836821321d908e62a4823880d3069c0ba814900d108ae0ba81a70293052c0e04069852201a404482a5029201a40ba8435010210ac2088407070a00e20a4c069032a05d400c8557043605ec0408153029202f4101822b02010a96034819502ea02a42f98080852305d40fd4069834e149414885230e7e01a2148c73f02d604dc8fd91e7021a402a034c01923f646e48fa82912075001e00380691f32077c7cf4069837a07bc8f6400780d20a947c88fa505561784003925f01020a9a003c2ab0bae35dc00381f0855735dc00382ab058216dc7d442a5854a0ac41578015058216dc0de91fa855f0abc2f0801524be0202158c1bd23f10abe0de91f9055b005415342ab824e16ac0f842a9835a065c093c16d03e2013c9e7869d0d32049c2cc42a7801a06b40cb82c0854b06f48f042a38e2a00340e082a3028e415a151c00d03820a8c0a3904485470034106873f211d0a86292841880db01d4036429d803241d214cc1df03ea41fa14bc01926f10a4e849820d21b105be0b78f9d037a47c20e6c0190399074e56881d316bd0a3e2c88eaa83a7074c0e78b2a851b0b841408164813b027427e856d0b261832143c0d3052e045a0f9c4a103e60aa2142d1ab03be46a213fc213041a3d420e6d1b1039a46aa13dc1e70e29027603d809c84f3051c8454277a10a07348404275972600e204bc09701f508e611c938318c506ae00c81aa803f0ba400f402b8056007a014c029003d0986130801e825f04bc00f425b84b6007a139c8cb003d05260a4801e833f067c00f40df81be007a138d2ef003d07c60f8801e82b3056400f417382e6007a0d1c1a3003d09761ba801e84ab0cb400f4235a846007a111c74d003d08867f3801e843f291c00f421ba5da007a107d19b003d081e9f5801e83d7438400f41e7a6f6007a0f1d209003d077691b801e83b74ce400f41d9a4e2007a0ead25b003d070e335801e836b17d400f41ad8c06007a0d3c601003d065e2fe801e832b17ec00f41898cda007a0bbc651003d05d6303801e82bf19c400f41358d1a007a089c653003d01b600f815311ce01b4938811302d64a3c47d4113803e194c3f0816b116501b600f8653003219b403688b302d6044c1b7813480db007c336807502be01b41b7417182e200440fa8fa282e33e540de91e482df077c0f78fa281a72a1c0698cf682db238400f415d83722d0a0a9c27f003d04ae99f801e824b432c0e690ce81fb11e41f640ef8032012407740f397c21dd45ef40f180de03ea02fc05f01f503be027817c81b7123c53e40c9839e086a063c019016d030e0f384f080a3014407840a980323dd2048c16b00ea158408480b3003a0392044c01902f901ce03981f5039a47b2039d1d903be4782037c2210211015e1408b4e807b34d43c18cec80570eec253847f0032128c3378f7d02fa05e45348db900de00ac16282c3007a01cc49b81b501fa07542cb83be80572a1c00c847f1efa29a4182817d02f201bc25388bf0cde1d7c01581ad034e0afc00c937b03b24b0c099402b8032194c9fd80ef0269008e2b7809a803304a400f9421012202240158019004605b41c380a900ae2f4a054c091011200ac00c8023070e122c0638d2c812300640158b7c81130064015827680af0224063402b803e1a3c00a802a808302440de81f51eb900ae0208023041600ac21781c30861010600f85f50bf6008c020841924be3644900810901523e1c63981ef00ad02a60de8f2d0a9a3e2a020c0410211016e06481f500b50106054801f0bf6030c02040c9a38600447c340419eb6010488640c382e24434884854b1f9102a600f866b004605b4015801f26ba060a02dc1bd1f05015e2f091c88083083c88440298caa036a00cc16d005600645e081950033052c0118019070e00a401181d1029605b4015801f0306045c67b80f3116a33b2014c2350051008e00a801f0d1e007c00685fd0c06181c01182c10185008e0068041004602a400f85fd03ba015c02d86030c0e07aa054c00d0082008c05480c2812b02548f78fa103b6478a061c01f02e600ac9778125032d02a600f9421003e181c2fe86030582211c02d802b0032015c0ba85050d321b9ca1582c9083608bc06482ef0311016e015819702e2016c1e0812b055d016e00f86070bfa) (ReplayFast.packedGroup 6 0xc4c5f74063803201fc2a780a500c60d0c1348004814b12fc8fd40a3803204dc05180a520060e8c00284bf200902961e3811d200202947f284bf2015029635d814f05f242ba051cffb1ffa12fc1a180d11fb9027e20981668057003c218842f005600e204bc4ab095e12b4083899d00790256292817303aa0422049c6c9115d020600b81fa80ff055c086407997ee09b2038cc69072e33e2034ccf716d2034c676847701f64af4032c2db071d016e39681dc80630424018805480af057c038404f82c2045c17a9063033604ea025c47719ed011e023838900ae2e8a023cba905022d4a021c02704a5010602d8150807f01dc8604035885e080c0fd818300ee426200dc075008e006a013c0071175006e00780b28013091404980d70011004e09581a10036004c223844f097a006407f93971a9d006e06380b701fe0e946a740138256068407b817704a6005c05e801b08f211ec12b873f1eaa0404009804f004e00fc1004027825605dc39f8017001a010482c812b02ee068400b800d020601b406a87050545006e01a812b034203dc0bb8017017a006c07f81010096006425e8715004d010613f80ca804f005c24b9347001a020400c812b03420a342b881d6803700d409581a101ee05dc12993971a9e006408f8059097a114400d809f21c60d0200dc019097a125c45f812b0c46094c00b800d085a026c1048043031e0f7402082b50036084407580271735006e03b801a8083088c02080eb01e5010e2f08202807f088c2f08094806b04ac0d080f70c52054c05e8079006a00fc23d8335097900fe07f8101006e013c0bf82e4806b125c528832e804f0604860401d8e7e12fc52984790d82501200dc74f1ea5003e1298007801e006c114800702ea009a00dc00f02ea065c00b82630bce09d2007c00702ea005c00e800f0136006c01a801902fa03b40f0824c806b003c00e800702ea065c00b803f04b238249b7874f02dd006e0038175035a065c00b825509d613a407782591c12313c0b7400f803a001c0ba8197002e082c00782a7003600fc12c8e09053e04b200dc18902ea007400b8bf500a20932007c01d02ea005c0568007035a065c0c48035001e07c400d8170806b05d400b82430482093200ec175002e02b400381ad032e010c02082c10312003c71781bd1aa5001e11380068037179400d9424800f001c00b811a800f007412980ab000e08c400a807f0252006400b910d038a00d40d0820f0cb209ec39f80a323f500d600b824c803b005c01f8035003a09cc12c401d803a00d411f8253022605dc0ba82a100d10076103801c806b4dbc00ec039002f08fc1298175006a019400b801d0082089c7d780698082385c0a880c10dc604ba00ec253035a05d400b820b002a0a841538042802f00d400b801d00ca404a00bc25300ca005c0ba8096803b094c1148faf02ea019400b809704a605d400e820b00860ab4020406584a605d40d6823f0032001c0a980c7084a007409a817d01be03a41be812d1e0205bc9f782a8802f094c11f8017043650541168134806b094c11f8035002e086c117836c806b005401b9397006a094c0d68499287a1cfc38a8175225e06e40eb403584a605d413e8096806701a400140318c9a0d82000d0d3005e3d4c2928523219a434401880011f8100c6869802f1ea605d409c402f837a00bc01890b505f603140329011028a0dc48c182368063021405290d8805f06f40d38175005e00d401980311f82433485a90490d9e056435b83dd218d0316062889710ca08dc0de406585f61af4032823b21a21b542b790d6814b431c1ef8d491ea606f40ba81fb034e10c40f581c1014a000a062c15b000502967a982132091027e5f581a706f102267e4910d021a4422034c069200e3cda034c155029a3e8a030c54d04d5010e021808880b7016c1068068808706f4030400f8226049c1e493ef0086004c00781ba812311dc4ce40898242448203bc10f19a6073c5ea405b824a07d402d90c880e705cc0884071894207cc94f406d83ca0f1c0ce821680b7077c0924027804e07bc0de91c88087154c6c84025804a1bbc0948089009e4f3c34e84d1240200640bd815300ee0c3c0f84025804a026c2f38170804b016c00c822726a6010c1e1822701224d4c023805b003220440c3812900e2392c2f0802500da061c9a98047008605440cf807280db01a4012800d0032086c033806d01f10246113935300860762039c0e700db01b40588e1503ed01b617c81f503be45a2034c29904ed016e94881290136178452e805a80c3077c7af40279f0e077c7c24025803207340fa8284803f00645a44007800e051c0d6819702ea0064012809f045a029400f87c9036e486c969890507d61a649bf836b00aa30246148c25061a2d0a00fc025028e01a40cb8175004e007c0b5856100c201cc084854d03be3fe2030c175032e01a40a38025004e007c0528090803f05d40cb8069028e009404f801f251e04ba013c027087e030400f402780da007a012c00702ea065c00c817b004a026c096807b251e14143738b92804b05d40cb81ad028e001c04480c5003205ec3e481b701de486c03080ed0d3235945f382ab004e01540128c10825b1d3c0b8406181de4f3a00fc1df2381001e0a380c7000e06b40ba801e800f38240a38069032e05d4003822d044e)))) (q (q (ReplayFast.packedGroup 6 0x52c002819502b9002e0a5800502b90026046821c800b002c0048015007200140078017001a02340378039021200c4027808d00720bb43ee87db0fb21f043e8804700ee03241c391311811003e00b800d011a092402581090c9a013c1b0805508f21274a1a94051f9e0a5c793400580de00e4002800f091600e49308109010e1eec01680511879003e124804b003a003c93080371f8d003e9308086800b003c002803904920074037810918961f743ed87c1008e023c608400f8072122c007877d02121eec634400f8efa003a004c00b0492007c111822100fa0044004816d0cce313401c823d02121934027805d1f9a36347e887df0a7e3ef41bf4011802a1c52004c015002e00e412482650e2a012c0068109009e004457f8223044201f400481d1002640547df900927823fda008c109002e003401c82ed0fba1f543ef920f1186237401c8d450082140403e400b802a004401a8109002e003400580a3002700ac00940418072351406c87d500be004e1108d348017005c0068039049201cc3ea87d9241e1f440209261001601f406c80130566018402a81c9120e000a009d261002e003401c824904ca337404f80db02820414041801280c3005c00682b300aa30d401f8214801709940e8809d001501069078017001a00e4111807d005601841108c84806b004400a80350072046c0848cf718f201cc3ea920f00c2028a008c01500d601bc01a8039021219340278cf700e61f543ed920f0f82217c08d8c7900a201b4020861900221542035c017001a00e4017808d00de3d8201ac1a524c201ac03780a1006a014401681088147088c03e406b834a01ac01c9261044601f403080a18f06323a035c7e30fae01ac084409f80aa064466e401b81ba08d407940038006006a02fc24f003500ce019801a805b00b400d4005800a017a037c06f0035027619b801a812f0014071408f811e006a046c08d00350256067801a809b06240264093800a40ba045c225003502260029022810f03d400d4083800a07fa040c0051df501fe002813080fb001405c407b800a064a03bc9cf003501d600284b680e72a1400d40719dc2006a036cd8f003501ae4b5801a80cb00146bc4063800a0f12030ca93003501761fe801a80b34a5c00d40578512006a028c10b0035013e066801a8097001407f404782d2006a020c163003500fe045801a80770a5400d40398506006a01bc005076500d61c8801a805f001405a402d85361e6a015c281001100960ca86848047129403e401f800a005407f401d800a017407d400380062e1c1e3800300da1cfc00b81c1052a4162001c3c70e7e005c0e08003003a066408480cd1f7600146128ccb1ac500765bc8003878e1cfc00b81c1000600740ce83c7002e1dd4846907d252e2e247d7813d15fd00760ce83c70e7e005c0574003800a067423883c70e7e005c0e0829500ca042405c80cd1f76332c427808d032a4232000c74f0002000c0408017021e00140a58abd052a074a000c01504a600143a780170406006c86980f1029600bc0008f532022332c09f8fc08037001407d4019868e0184799826f1f21004e0ca8b84801f001403880fa801730d46938b9a80132cb42198064800b003c00a800d001206240ed80190636001400f875f0296006c129812b02f605f431481190026007404385630d3215bc012800b004603bc0808373005604ca011c189003e006c00c817b003a008c2b1402597d6026a00ec005001206240ed800f002a0034012814b0032006c0bd817d0026060c00e402b803200140c18570804b088c004401f802a001400c801b02f605f40098038803b01dc02740058012001405440098036007400c817b00f605f40a98253001e007c0898009013a035a00fc12b003205ec091801d0ade05f4129800f02ee183400985df0ed600e200ec01d0036026a00ec019002a04a40db401b800a094c007801903f600740218129030e070c01280511dd200ac0638037043e02ec00f8419008201d400d89f7035602c49618047051a07d48d6402b801e001402181c300a2094c09481fb010a00e408b803d0052267418a8182805311ac025401f84a604a4041800f000a061c02181c300a23ba401281fb0032087c02081cb0e2a007c03a801b00b207a49f1401d84a604a40028043038601440128085184a2d0c099800f03f602ec619824708ee0f32002c2530a4601cc002809504a5001612981a7032a029c050800f010a14ec006802d0052001400e80570306058408b809f009d00760028253001e10bc050802d005214ec0068525026e02241438253001e065401a4005805a00ac002800f0a7600341298523034e065400c80c7006e06a4a028179093a126c3a78203003a00ec0498293000500ee0ca800f04061d3ca1d803b000203840878b968077006409b82f305f202c40d7913d214601ac01d402d801e14ec0068253034e0654042802d000a14ec00f80c68057094c29d8005001e149400c81f9003e10fc006819523121c5401588bf128206a43a58203007d007e0078019086210b424b84bd08f61c52002c2530a4614940d380a10032002c0148005003e018c7f585491fdd018e00c8137021a15348d64005801e039429d800d010a006404b80a300c601fc2a691e3097e0d0c068800480ff006403f84bf23cd01fe8b7834305f2) (ReplayFast.packedGroup 4 0x108423c820b1a6649fc7d7800115fe507c62780df00f6030c3e28109000a00247d7800d003200fc5cd4017802a082c0048479233a003c00882211a664ca403d8017028602fc0008aff283e0774627805b0f8a1cc408480c301c9005e00780110442082c03d800908f24674002808b05c21c547fb4011804e0042007c00f002206d4009c08d03722d0c6198c2500760242008c08d001a3e241f08fa6801f0884006820b001e061412e400f801a003c029825c801f082c1478024801b00441108005001a2f4c00480130436003a009c00d04160194004801100fe01d402281bf0112024c11a884504b60002008c20b005d003e002800d010a082c597805901222f7a006c20b005e0034004811501ba082c0448139009200240ec82210005003600481150936397c7d7820b005e01d40448063009200247d7820b00aa019c13082de801300240a58116801711fc01082c300990026094800b001a00140058129007609241058bc119da066c03480a30011003601e803b033601c4389400b805204a401d87cf0fae355c01e4005802a052c0028b430296001408b800b0442094c003800d03f6000c02a810900ae01f40e8803f013a01e43e687cf00a2483c402859d14ca10f42198969226210841c3800f20522d4a007cb4f02ca0254191400d84a6)) (q (ReplayFast.packedGroup 3 0x2f4c00580090002086ca0f8db117721c6c00a8b9b165e02645d44015800a04a45e980090002086c5988b9d1756066c169904c80230024000821b04160162007c0090002086c1058059000a0024000821b012e044c10380f2801704a400580090002086c00a800300a9002e004800f03fa3ebc08a82430002082c23c842100ce0eec0d89131038e008c005825f14fd003e0028bd30012000410d800f165e00140088001001a00ec82a8f41011a00fc0ca8b8d0b462e5a008c0050012000410d8232801f0b6400440018002082c00781290381003e002801b0011000600280090036003c0088221001e005c1f083d50012) (q (ReplayFast.packedGroup 2 0x2c3a7820b0012001424d8e5f1f5e0814000821b001a02040194003801200147d7800b0416126c72f8253001e0654102818b05be069c000821b001a147c09581130006068c79c80fd00a9003e021800904a606d4000821b002500160028009001e004474180f2802300140078009074a004407980050252) (ReplayFast.packedGroup 1 0x4a6000400381fa8003054c00480051f5e002c105849b1cbe094c0078195040a063408a8243001a000c04d856f283e07c4129800f032a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33457 : (runProg 6 (evenMask 217) (s33457,get4 s33457 0) p33457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h52 h56 h60 h64 h80 h84 h103 h104 h120 h124 h126
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z7004,(R u1 Z3 1)⟩,⟨Z560,(R (R Z4539 u56 56) u120 120),(R Z7844 u59 59),Z560⟩,⟨Z1389,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1389,Z1389⟩,⟨Z2279,(R Z6222 u58 58),Z2279,Z2279⟩⟩,⟨⟨(R u65 Z130 65),Z3737,(R Z7249 u104 104),(R u65 Z130 65)⟩,⟨Z778,(R Z4787 u84 84),Z778,Z778⟩,⟨(R u93 Z1532 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2444,(R Z6440 u58 58),Z2444,Z2444⟩⟩,⟨⟨Z298,Z4054,(R Z7429 u80 80),Z298⟩,⟨(R u29 Z1044 29),(R (R Z4998 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1810 103),(R Z5759 u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2731,(R (R Z6622 u59 59) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4239 u56 56) u120 120),(R (R Z7543 u58 58) u104 104),(R u1 Z408 1)⟩,⟨Z1197,(R (R Z5183 u56 56) u120 120),Z1197,Z1197⟩,⟨Z2045,(R Z6022 u59 59),Z2045,Z2045⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z6826 u58 58),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,Z7083,(R u65 Z28 65)⟩,⟨Z594,(R (R Z4607 u56 56) u120 120),Z594,Z594⟩,⟨Z1440,(R (R Z5388 u84 84) u126 126),Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R Z6304 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z174,Z3816,(R (R Z7305 u59 59) u80 80),Z174⟩,⟨Z794,Z4837,Z794,Z794⟩,⟨(R u93 Z1591 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),(R Z6484 u58 58),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z334,Z4087,(R (R Z7453 u80 80) u104 104),Z334⟩,⟨Z1117,(R Z5057 u84 84),Z1117,Z1117⟩,⟨Z1848,(R Z5805 u126 126),Z1848,Z1848⟩,⟨(R u103 Z2827 103),(R Z6694 u59 59),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z480,(R Z4290 u84 84),(R Z7625 u59 59),Z480⟩,⟨(R Z1226 u56 56),Z5213,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R Z2158 u44 44),Z6066,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3341,(R (R Z6860 u58 58) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z7174,(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4702 u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R (R Z6344 u59 59) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R Z7341 u59 59),(R u65 Z233 65)⟩,⟨Z907,(R Z4896 u126 126),Z907,Z907⟩,⟨(R (R Z1658 u80 80) u128 128),Z5656,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2529 49),Z6536,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z358,Z4134,(R Z7494 u44 44),Z358⟩,⟨Z1143,(R Z5083 u84 84),Z1143,Z1143⟩,⟨Z1930,(R (R Z5865 u56 56) u120 120),Z1930,Z1930⟩,⟨Z3037,(R Z6749 u80 80),Z3037,Z3037⟩⟩,⟨⟨Z508,(R (R Z4355 u56 56) u120 120),(R Z7688 u28 28),Z508⟩,⟨(R u93 Z1292 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2184,(R Z6110 u80 80),Z2184,Z2184⟩,⟨Z3395,(R Z6930 u59 59),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R Z7204 u28 28),(R u1 Z92 1)⟩,⟨(R Z721 u80 80),Z4751,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z6402,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z282,Z3996,(R Z7401 u80 80),Z282⟩,⟨(R Z983 u84 84),(R Z4938 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1750,(R (R Z5713 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2612 113),(R Z6574 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z374,Z4187,(R (R Z7515 u28 28) u44 44),Z374⟩,⟨Z1173,Z5133,Z1173,Z1173⟩,⟨(R Z1973 u104 104),(R Z5986 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6785 u80 80) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z539,(R (R Z4454 u56 56) u120 120),(R Z7743 u104 104),Z539⟩,⟨Z1349,(R (R Z5309 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2224,Z6156,Z2224,Z2224⟩,⟨Z3460,(R Z6951 u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R Z7017 u44 44),(R u1 Z11 1)⟩,⟨Z564,Z4551,Z564,Z564⟩,⟨Z1393,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1393,Z1393⟩,⟨(R Z2289 u124 124),Z6242,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z153,Z3759,(R Z7267 u104 104),Z153⟩,⟨Z782,(R Z4793 u84 84),Z782,Z782⟩,⟨(R u29 Z1555 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6452 u28 28),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z306,(R Z4059 u84 84),(R (R Z7434 u28 28) u80 80),Z306⟩,⟨(R u93 Z1082 93),Z5015,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z5773,Z1819,Z1819⟩,⟨(R Z2757 u56 56),(R Z6640 u44 44),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4254 u84 84),(R Z7559 u59 59),(R u65 Z441 65)⟩,⟨Z1202,(R (R Z5189 u56 56) u120 120),Z1202,Z1202⟩,⟨(R (R Z2053 u39 39) u56 56),Z6038,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3317,(R (R Z6832 u28 28) u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R Z7087 u104 104),(R u65 Z32 65)⟩,⟨Z601,Z4651,Z601,Z601⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5404 u56 56) u84 84) u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R Z6312 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z182,Z3823,Z7310,Z182⟩,⟨Z799,(R (R Z4855 u56 56) u120 120),Z799,Z799⟩,⟨(R u93 Z1595 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),(R Z6496 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4102,(R (R (R Z7466 u59 59) u80 80) u104 104),(R u103 Z341 103)⟩,⟨Z1125,Z5064,Z1125,Z1125⟩,⟨(R Z1866 u104 104),(R (R (R Z5812 u56 56) u120 120) u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2835 u120 120),Z6718,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z489,(R (R Z4306 u84 84) u126 126),Z7643,Z489⟩,⟨Z1235,(R (R Z5231 u56 56) u120 120),Z1235,Z1235⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6074 u44 44),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3355,(R Z6875 u58 58),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R Z7186 u59 59),(R u65 Z65 65)⟩,⟨Z671,(R (R Z4718 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1486 93),Z5459,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6356,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z256,Z3882,Z7353,Z256⟩,⟨(R Z931 u84 84),Z4904,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5668 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6544 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z362,Z4148,(R Z7501 u28 28),Z362⟩,⟨Z1147,Z5091,Z1147,Z1147⟩,⟨Z1936,Z5935,Z1936,Z1936⟩,⟨Z3044,Z6759,Z3044,Z3044⟩⟩,⟨⟨Z512,Z4366,(R (R Z7697 u28 28) u104 104),Z512⟩,⟨Z1315,(R Z5275 u126 126),Z1315,Z1315⟩,⟨Z2188,Z6120,Z2188,Z2188⟩,⟨Z3422,(R (R Z6935 u28 28) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,(R Z7208 u44 44),(R u1 Z102 1)⟩,⟨Z732,Z4757,Z732,Z732⟩,⟨(R u29 Z1502 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z6410,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z286,Z4015,(R Z7406 u80 80),Z286⟩,⟨Z988,(R Z4943 u84 84),Z988,Z988⟩,⟨Z1759,(R (R Z5721 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2616 113),Z6586,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z379,Z4198,Z7522,Z379⟩,⟨Z1178,(R (R Z5144 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u103 Z2016 103),Z5994,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z3237 u59 59),(R (R Z6791 u59 59) u80 80),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z544,Z4466,(R Z7761 u59 59),Z544⟩,⟨Z1356,(R Z5317 u84 84),Z1356,Z1356⟩,⟨Z2236,Z6178,Z2236,Z2236⟩,⟨Z3465,(R Z6971 u28 28),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7066 u59 59),(R u65 Z20 65)⟩,⟨Z570,Z4563,Z570,Z570⟩,⟨Z1402,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1402,Z1402⟩,⟨(R Z2294 u124 124),(R Z6262 u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z161,Z3773,(R Z7285 u59 59),Z161⟩,⟨Z786,Z4802,Z786,Z786⟩,⟨(R u29 Z1567 29),(R (R Z5583 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6460,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R Z322 u39 39),Z4067,(R (R Z7439 u28 28) u80 80),(R Z322 u39 39)⟩,⟨Z1102,(R (R Z5025 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1825,(R Z5781 u126 126),Z1825,Z1825⟩,⟨(R (R Z2782 u120 120) u126 126),Z6676,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z459,(R Z4266 u84 84),(R Z7575 u58 58),Z459⟩,⟨Z1209,(R Z5197 u84 84),Z1209,Z1209⟩,⟨(R u109 Z2110 109),Z6050,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3321,Z6843,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,Z7095,(R u1 Z37 1)⟩,⟨Z611,Z4671,Z611,Z611⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5411 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z6322 u44 44) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3861,Z7315,(R Z190 u84 84)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4864 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u28 28),Z5637,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2518 113),(R (R Z6504 u28 28) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4115 u126 126),(R (R Z7481 u59 59) u80 80),(R u103 Z345 103)⟩,⟨Z1133,(R Z5071 u126 126),Z1133,Z1133⟩,⟨Z1871,(R Z5845 u126 126),Z1871,Z1871⟩,⟨(R u113 Z2934 113),(R Z6723 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z497,Z4322,(R Z7652 u104 104),Z497⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5245 u126 126),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2172,Z6086,Z2172,Z2172⟩,⟨Z3373,Z6887,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R Z7192 u80 80),(R u65 Z69 65)⟩,⟨Z694,Z4733,Z694,Z694⟩,⟨(R u93 Z1490 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6368,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z267,Z3980,(R Z7368 u59 59),Z267⟩,⟨Z936,Z4915,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5688,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2574 u116 116),Z6556,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z366,Z4162,(R Z7505 u44 44),Z366⟩,⟨Z1158,Z5110,Z1158,Z1158⟩,⟨Z1946,Z5966,Z1946,Z1946⟩,⟨(R Z3049 u124 124),(R Z6776 u58 58),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z519,Z4398,(R (R Z7724 u28 28) u58 58),Z519⟩,⟨(R (R Z1333 u28 28) u58 58),Z5293,(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,⟨(R (R Z2212 u44 44) u59 59),Z6132,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3434,(R Z6941 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,Z7228,(R u65 Z116 65)⟩,⟨Z748,Z4769,Z748,Z748⟩,⟨(R u29 Z1507 29),Z5521,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),(R Z6418 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z290,(R (R Z4034 u56 56) u120 120),(R Z7411 u80 80),Z290⟩,⟨Z995,Z4956,Z995,Z995⟩,⟨Z1763,(R (R Z5739 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u60 (R u52 Z2637 52) 60),(R Z6594 u59 59),(R u60 (R u52 Z2637 52) 60),(R u60 (R u52 Z2637 52) 60)⟩⟩,⟨⟨Z391,Z4211,(R Z7531 u104 104),Z391⟩,⟨Z1184,Z5158,Z1184,Z1184⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6002 u44 44),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z3261 u128 128),(R Z6803 u58 58),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z548,(R (R Z4498 u56 56) u120 120),(R (R Z7774 u59 59) u104 104),Z548⟩,⟨Z1360,(R Z5329 u84 84),Z1360,Z1360⟩,⟨Z2240,Z6194,Z2240,Z2240⟩,⟨Z3489,(R Z6979 u58 58),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R (R Z7074 u80 80) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R Z4583 u126 126),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1409,(R Z5375 u84 84),Z1409,Z1409⟩,⟨(R u45 Z2303 45),(R Z6294 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z165,Z3799,(R (R Z7296 u28 28) u80 80),Z165⟩,⟨Z790,(R (R Z4822 u56 56) u120 120),Z790,Z790⟩,⟨(R u93 Z1581 93),Z5597,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6474,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4078,(R (R Z7445 u80 80) u104 104),(R u103 Z330 103)⟩,⟨Z1112,(R Z5049 u126 126),Z1112,Z1112⟩,⟨(R u52 Z1834 52),(R Z5788 u126 126),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6682 u59 59),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z471,(R Z4275 u84 84),(R Z7583 u28 28),Z471⟩,⟨Z1218,(R Z5203 u84 84),Z1218,Z1218⟩,⟨Z2133,(R Z6058 u28 28),Z2133,Z2133⟩,⟨Z3333,Z6851,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7128,(R u1 Z41 1)⟩,⟨Z618,Z4691,Z618,Z618⟩,⟨(R u29 Z1472 29),Z5420,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2325 109),(R Z6336 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,Z7323,(R u1 Z195 1)⟩,⟨Z894,Z4884,Z894,Z894⟩,⟨(R Z1654 u128 128),Z5646,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u52 (R u49 Z2523 49) 52),(R Z6518 u28 28),(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩⟩,⟨⟨Z354,(R Z4126 u84 84),(R Z7490 u28 28),Z354⟩,⟨Z1138,(R Z5077 u84 84),Z1138,Z1138⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5853 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6733 u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z502,Z4343,(R Z7679 u58 58),Z502⟩,⟨(R u29 Z1255 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2177,(R Z6094 u59 59),Z2177,Z2177⟩,⟨Z3385,Z6903,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3671,(R (R Z7199 u58 58) u80 80),Z88⟩,⟨Z715,Z4740,Z715,Z715⟩,⟨(R u93 Z1494 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z6382,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z275,(R Z3988 u84 84),(R (R Z7395 u58 58) u59 59),Z275⟩,⟨Z959,Z4926,Z959,Z959⟩,⟨Z1735,Z5701,Z1735,Z1735⟩,⟨(R u52 (R u49 Z2579 49) 52),(R Z6562 u59 59),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨Z370,(R (R Z4174 u56 56) u120 120),(R Z7510 u59 59),Z370⟩,⟨Z1169,(R (R Z5123 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1968,Z5978,Z1968,Z1968⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6781 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z533,Z4422,Z7736,Z533⟩,⟨Z1344,(R (R Z5303 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2218,(R Z6142 u44 44),Z2218,Z2218⟩,⟨Z3454,Z6947,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R (R Z7240 u28 28) u104 104),(R u65 Z126 65)⟩,⟨(R Z772 u80 80),Z4779,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6432,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z294,Z4047,(R (R Z7421 u59 59) u80 80),Z294⟩,⟨(R u52 Z1002 52),(R (R Z4975 u56 56) u120 120),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u103 Z1796 103),(R (R Z5749 u56 56) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2682 49),(R Z6612 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4219,(R Z7537 u59 59),(R (R Z403 u80 80) u104 104)⟩,⟨Z1192,(R (R Z5174 u56 56) u120 120),Z1192,Z1192⟩,⟨(R (R u103 Z2028 103) u104 104),Z6014,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u64 Z3268 64),(R Z6815 u58 58),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z555,Z4527,(R (R Z7798 u44 44) u104 104),Z555⟩,⟨(R (R Z1383 u28 28) u59 59),(R (R (R Z5336 u56 56) u84 84) u120 120),(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨Z2272,(R Z6206 u44 44),Z2272,Z2272⟩,⟨Z3498,Z6992,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,(R Z7011 u104 104),(R u1 Z4 1)⟩,⟨Z561,(R (R Z4540 u56 56) u120 120),(R (R Z7846 u58 58) u59 59),Z561⟩,⟨Z1390,(R Z5353 u84 84),Z1390,Z1390⟩,⟨Z2281,(R Z6224 u58 58),Z2281,Z2281⟩⟩,⟨⟨Z139,Z3741,(R Z7254 u58 58),Z139⟩,⟨Z779,(R Z4788 u84 84),Z779,Z779⟩,⟨(R u93 Z1534 93),Z5567,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 Z2449 64),(R Z6442 u59 59),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z299,Z4055,(R Z7430 u80 80),Z299⟩,⟨(R u93 Z1070 93),Z5007,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1811,Z5760,Z1811,Z1811⟩,⟨Z2734,(R (R Z6624 u59 59) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z429,(R (R Z4240 u56 56) u120 120),(R (R Z7544 u59 59) u104 104),Z429⟩,⟨Z1198,(R Z5185 u126 126),Z1198,Z1198⟩,⟨Z2048,(R Z6024 u59 59),Z2048,Z2048⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z6829 u28 28),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R Z7084 u28 28),(R u65 Z29 65)⟩,⟨Z595,(R (R Z4608 u56 56) u120 120),Z595,Z595⟩,⟨Z1442,(R Z5389 u84 84),Z1442,Z1442⟩,⟨(R u109 Z2314 109),(R (R Z6306 u28 28) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z176,Z3818,Z7307,Z176⟩,⟨Z795,Z4844,Z795,Z795⟩,⟨(R u93 Z1592 93),(R Z5615 u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),(R Z6486 u59 59),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4088,(R (R Z7459 u59 59) u80 80),(R u103 Z335 103)⟩,⟨Z1119,Z5058,Z1119,Z1119⟩,⟨Z1853,(R (R Z5807 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u103 Z2830 103),(R Z6696 u59 59),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z483,(R Z4294 u84 84),(R Z7633 u28 28),Z483⟩,⟨(R Z1227 u56 56),(R (R Z5218 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6068,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3351,(R (R Z6861 u59 59) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R Z7177 u28 28),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4714 u56 56) u120 120) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),Z6350,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z244,Z3879,(R (R Z7345 u28 28) u104 104),Z244⟩,⟨Z926,Z4897,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5657,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6538 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z359,Z4138,Z7496,Z359⟩,⟨Z1144,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1144,Z1144⟩,⟨Z1931,(R Z5868 u126 126),Z1931,Z1931⟩,⟨Z3038,(R Z6753 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z509,(R (R Z4356 u56 56) u120 120),(R (R Z7689 u28 28) u104 104),Z509⟩,⟨(R u93 Z1293 93),Z5270,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2185,(R Z6112 u80 80),Z2185,Z2185⟩,⟨Z3401,(R Z6932 u80 80),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3690,Z7205,(R u1 Z99 1)⟩,⟨Z722,(R Z4752 u84 84),Z722,Z722⟩,⟨(R u93 Z1499 93),(R Z5501 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z6404,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z283,Z3998,(R Z7402 u80 80),Z283⟩,⟨(R Z984 u84 84),(R Z4939 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1751,(R Z5715 u126 126),Z1751,Z1751⟩,⟨(R u113 Z2613 113),(R Z6576 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z375,(R Z4190 u84 84),(R Z7517 u28 28),Z375⟩,⟨Z1174,(R (R Z5134 u56 56) u120 120),Z1174,Z1174⟩,⟨(R Z1974 u104 104),(R Z5988 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6786 u44 44) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,(R (R Z4456 u56 56) u120 120),(R (R Z7745 u58 58) u104 104),Z541⟩,⟨Z1353,(R Z5312 u126 126),Z1353,Z1353⟩,⟨Z2225,(R Z6162 u59 59),Z2225,Z2225⟩,⟨Z3462,(R Z6952 u44 44),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,(R Z7028 u58 58),(R u1 Z12 1)⟩,⟨Z565,Z4554,Z565,Z565⟩,⟨Z1394,(R (R Z5361 u84 84) u126 126),Z1394,Z1394⟩,⟨(R Z2291 u124 124),Z6246,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z158,Z3760,(R (R Z7269 u58 58) u104 104),Z158⟩,⟨Z783,(R Z4794 u84 84),Z783,Z783⟩,⟨(R u29 Z1556 29),(R Z5579 u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6454,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z308,(R Z4060 u84 84),(R (R Z7435 u28 28) u80 80),Z308⟩,⟨Z1091,(R (R Z5017 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u52 Z1821 52),(R (R Z5775 u56 56) u120 120),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2770,(R (R Z6644 u44 44) u58 58),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),(R Z4256 u84 84),(R (R Z7564 u58 58) u59 59),(R u65 Z446 65)⟩,⟨Z1203,(R Z5194 u84 84),Z1203,Z1203⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6042 u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z3318,(R Z6834 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z7088 u44 44),(R u65 Z34 65)⟩,⟨Z605,(R (R Z4659 u56 56) u120 120),Z605,Z605⟩,⟨(R Z1462 u124 124),(R (R Z5406 u84 84) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2318 109),(R Z6314 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z185,Z3824,Z7311,Z185⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4857 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R Z6498 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4106 u56 56) u120 120),(R (R Z7469 u44 44) u80 80),(R u103 Z342 103)⟩,⟨Z1127,Z5067,Z1127,Z1127⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5813 u56 56) u120 120),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2893,Z6719,Z2893,Z2893⟩⟩,⟨⟨Z491,(R Z4310 u84 84),(R Z7644 u104 104),Z491⟩,⟨Z1241,(R Z5233 u126 126),Z1241,Z1241⟩,⟨Z2164,(R Z6076 u44 44),Z2164,Z2164⟩,⟨Z3357,(R Z6876 u59 59),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R Z7188 u80 80),(R u65 Z66 65)⟩,⟨Z682,(R (R Z4720 u56 56) u120 120),Z682,Z682⟩,⟨(R u93 Z1487 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),(R Z6358 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z261,Z3885,(R Z7354 u104 104),Z261⟩,⟨(R Z932 u84 84),(R Z4905 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5675,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z363,Z4151,Z7502,Z363⟩,⟨Z1148,Z5093,Z1148,Z1148⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨(R Z3046 u124 124),(R Z6761 u58 58),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z513,Z4370,(R (R Z7702 u28 28) u58 58),Z513⟩,⟨(R Z1328 u28 28),Z5276,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨Z3427,(R Z6936 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,Z7210,(R u1 Z103 1)⟩,⟨Z745,Z4763,Z745,Z745⟩,⟨(R u29 Z1503 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6412,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z287,Z4016,(R Z7407 u80 80),Z287⟩,⟨Z990,(R Z4946 u84 84),Z990,Z990⟩,⟨Z1760,Z5733,Z1760,Z1760⟩,⟨(R u113 Z2617 113),Z6588,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z4202,(R Z7523 u104 104),Z380⟩,⟨Z1179,Z5147,Z1179,Z1179⟩,⟨(R u103 Z2019 103),Z5996,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z3258 u128 128),Z6794,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z545,Z4467,(R (R Z7769 u44 44) u104 104),Z545⟩,⟨Z1357,(R Z5318 u84 84),Z1357,Z1357⟩,⟨Z2237,Z6182,Z2237,Z2237⟩,⟨Z3467,Z6972,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R Z7068 u80 80),(R u65 Z21 65)⟩,⟨Z576,Z4567,Z576,Z576⟩,⟨Z1406,(R (R Z5371 u84 84) u126 126),Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z6274,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z162,Z3793,(R (R Z7290 u58 58) u59 59),Z162⟩,⟨Z787,Z4804,Z787,Z787⟩,⟨(R u29 Z1568 29),Z5593,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R Z6462 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4070,(R (R (R Z7441 u28 28) u58 58) u80 80),(R Z323 u39 39)⟩,⟨Z1107,(R (R Z5038 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u52 Z1828 52),Z5782,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2783 u120 120),(R Z6678 u58 58),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z460,(R Z4270 u84 84),(R Z7576 u59 59),Z460⟩,⟨Z1212,(R Z5198 u84 84),Z1212,Z1212⟩,⟨(R u109 Z2116 109),Z6052,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3325,(R Z6845 u58 58),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R Z7110 u104 104),(R u1 Z38 1)⟩,⟨(R Z612 u80 80),(R (R Z4679 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),(R (R (R (R Z5413 u56 56) u84 84) u120 120) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R Z6330 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3866,(R Z7317 u58 58),(R Z191 u84 84)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4866 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1637,(R (R Z5639 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u113 Z2519 113),(R (R Z6508 u28 28) u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4119,(R (R Z7484 u59 59) u80 80),(R u103 Z346 103)⟩,⟨Z1134,(R Z5073 u84 84),Z1134,Z1134⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5846,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2939 113),Z6726,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z498,Z4330,(R Z7657 u58 58),Z498⟩,⟨(R Z1251 u120 120),Z5246,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2173,Z6088,Z2173,Z2173⟩,⟨Z3375,Z6889,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7193 u80 80),(R u65 Z70 65)⟩,⟨Z695,Z4734,Z695,Z695⟩,⟨(R u93 Z1491 93),(R Z5471 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),(R Z6370 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z268,Z3983,(R (R Z7375 u59 59) u104 104),Z268⟩,⟨Z941,Z4916,Z941,Z941⟩,⟨Z1712,(R (R Z5694 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2575,(R Z6558 u58 58),Z2575,Z2575⟩⟩,⟨⟨Z367,Z4163,Z7507,Z367⟩,⟨Z1160,(R (R Z5111 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1956,(R Z5970 u80 80),Z1956,Z1956⟩,⟨(R Z3050 u124 124),(R Z6777 u59 59),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z522,Z4402,(R (R Z7725 u28 28) u59 59),Z522⟩,⟨Z1335,(R (R Z5294 u56 56) u120 120),Z1335,Z1335⟩,⟨(R (R Z2213 u44 44) u59 59),Z6134,(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨Z3437,(R (R Z6943 u58 58) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z7229,(R u65 Z117 65)⟩,⟨Z750,Z4770,Z750,Z750⟩,⟨(R u29 Z1508 29),Z5527,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6420 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z291,(R (R Z4035 u56 56) u120 120),(R (R Z7412 u28 28) u80 80),Z291⟩,⟨(R u52 Z996 52),Z4957,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1765,(R (R Z5743 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u60 (R u52 Z2642 52) 60),(R (R Z6602 u44 44) u104 104),(R u60 (R u52 Z2642 52) 60),(R u60 (R u52 Z2642 52) 60)⟩⟩,⟨⟨(R Z400 u80 80),Z4212,(R Z7532 u44 44),(R Z400 u80 80)⟩,⟨Z1187,Z5159,Z1187,Z1187⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6004 u44 44),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z3263,Z6806,Z3263,Z3263⟩⟩,⟨⟨Z550,(R Z4506 u126 126),(R (R Z7779 u44 44) u58 58),Z550⟩,⟨Z1374,(R Z5330 u84 84),Z1374,Z1374⟩,⟨Z2241,Z6196,Z2241,Z2241⟩,⟨Z3491,(R Z6982 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R (R Z7079 u58 58) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z590 u28 28) u44 44),Z4595,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1410,(R Z5376 u84 84),Z1410,Z1410⟩,⟨(R u45 Z2304 45),(R Z6298 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z166,Z3800,(R Z7298 u80 80),Z166⟩,⟨Z791,Z4833,Z791,Z791⟩,⟨(R u93 Z1582 93),Z5603,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6476,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z331,Z4079,(R (R Z7446 u44 44) u80 80),Z331⟩,⟨Z1113,Z5050,Z1113,Z1113⟩,⟨(R u52 Z1837 52),(R (R Z5798 u56 56) u120 120),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2787,(R Z6683 u59 59),Z2787,Z2787⟩⟩,⟨⟨Z472,(R Z4278 u84 84),(R (R Z7586 u28 28) u59 59),Z472⟩,⟨Z1222,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨Z2136,(R Z6060 u28 28),Z2136,Z2136⟩,⟨Z3335,(R Z6853 u58 58),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R Z7164 u58 58),(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4694 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),Z5426,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R (R Z6341 u59 59) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3875,Z7327,(R u1 Z206 1)⟩,⟨Z900,(R (R Z4885 u56 56) u120 120),Z900,Z900⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5648 u56 56) u120 120) u126 126),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u52 (R u49 Z2525 49) 52),(R Z6520 u28 28),(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩⟩,⟨⟨Z355,(R Z4128 u84 84),Z7491,Z355⟩,⟨Z1139,(R Z5078 u84 84),Z1139,Z1139⟩,⟨Z1924,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1924,Z1924⟩,⟨(R (R Z2995 u124 124) u126 126),Z6735,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z504,Z4346,(R Z7680 u59 59),Z504⟩,⟨(R u93 Z1281 93),(R Z5256 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2178,(R Z6096 u59 59),Z2178,Z2178⟩,⟨Z3388,(R Z6914 u58 58),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R (R Z7200 u59 59) u80 80),(R u1 Z89 1)⟩,⟨(R Z718 u80 80),Z4741,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5492 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),Z6386,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z276,Z3990,(R Z7398 u80 80),Z276⟩,⟨Z960,Z4927,Z960,Z960⟩,⟨Z1736,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R Z6564 u59 59),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z371,(R (R Z4175 u56 56) u120 120),(R Z7512 u28 28),Z371⟩,⟨Z1170,(R Z5125 u126 126),Z1170,Z1170⟩,⟨Z1969,Z5980,Z1969,Z1969⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6782 u28 28) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z534,Z4443,(R Z7738 u58 58),Z534⟩,⟨Z1346,(R Z5305 u126 126),Z1346,Z1346⟩,⟨Z2219,Z6150,Z2219,Z2219⟩,⟨Z3455,(R Z6948 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R Z7243 u28 28),(R u65 Z127 65)⟩,⟨(R Z773 u80 80),(R (R Z4780 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6434,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z295,Z4050,(R (R Z7423 u28 28) u80 80),Z295⟩,⟨(R u52 Z1005 52),Z4981,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u103 Z1797 103),(R Z5752 u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2708 113),(R Z6614 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4220,(R (R Z7539 u44 44) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1193,(R Z5176 u126 126),Z1193,Z1193⟩,⟨(R u103 Z2029 103),Z6016,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z6818 u28 28),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z556,Z4531,(R (R Z7809 u58 58) u104 104),Z556⟩,⟨(R (R Z1384 u28 28) u59 59),(R Z5341 u84 84),(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨Z2273,Z6214,Z2273,Z2273⟩,⟨Z3500,Z6996,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R (R Z7013 u58 58) u104 104),(R u1 Z5 1)⟩,⟨Z562,(R Z4546 u126 126),Z562,Z562⟩,⟨Z1391,(R Z5357 u84 84),Z1391,Z1391⟩,⟨Z2283,(R Z6234 u80 80),Z2283,Z2283⟩⟩,⟨⟨Z141,Z3756,(R Z7257 u104 104),Z141⟩,⟨Z780,(R Z4789 u84 84),Z780,Z780⟩,⟨Z1553,(R (R Z5568 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u64 Z2455 64),(R Z6444 u59 59),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z300,Z4056,(R (R Z7431 u58 58) u80 80),Z300⟩,⟨(R u93 Z1076 93),(R (R Z5008 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,(R (R Z5770 u56 56) u120 120),Z1815,Z1815⟩,⟨Z2754,(R Z6634 u44 44),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R Z4247 u126 126),(R (R Z7549 u44 44) u58 58),(R u65 Z434 65)⟩,⟨Z1199,Z5186,Z1199,Z1199⟩,⟨(R (R Z2051 u39 39) u56 56),Z6030,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u64 Z3280 64),(R Z6830 u28 28),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7085,(R u65 Z30 65)⟩,⟨Z599,(R Z4615 u126 126),Z599,Z599⟩,⟨Z1445,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1445,Z1445⟩,⟨(R u109 Z2315 109),(R (R Z6308 u28 28) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z178,Z3820,Z7308,Z178⟩,⟨Z796,(R (R Z4845 u56 56) u120 120),Z796,Z796⟩,⟨(R u93 Z1593 93),Z5616,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R Z6488 u59 59),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4095,(R (R Z7463 u80 80) u104 104),(R u103 Z336 103)⟩,⟨Z1122,Z5060,Z1122,Z1122⟩,⟨Z1859,(R Z5809 u126 126),Z1859,Z1859⟩,⟨(R u103 Z2832 103),(R (R Z6704 u58 58) u59 59),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z486,(R (R (R Z4298 u56 56) u84 84) u120 120),(R (R Z7635 u28 28) u104 104),Z486⟩,⟨Z1229,Z5221,Z1229,Z1229⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6070 u104 104),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3352,(R Z6864 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7183,(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4715 u56 56) u120 120) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5452 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6352,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3880,(R Z7348 u28 28),Z247⟩,⟨Z927,(R (R (R Z4899 u56 56) u120 120) u126 126),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5658,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6540 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z360,Z4146,(R Z7498 u58 58),Z360⟩,⟨Z1145,(R (R Z5086 u84 84) u126 126),Z1145,Z1145⟩,⟨Z1934,(R (R (R Z5871 u56 56) u120 120) u126 126),Z1934,Z1934⟩,⟨Z3042,Z6754,Z3042,Z3042⟩⟩,⟨⟨Z510,(R Z4362 u126 126),(R Z7692 u28 28),Z510⟩,⟨Z1304,Z5271,Z1304,Z1304⟩,⟨Z2186,Z6114,Z2186,Z2186⟩,⟨Z3413,(R Z6933 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,Z7206,(R u1 Z100 1)⟩,⟨Z724,Z4753,Z724,Z724⟩,⟨Z1500,Z5502,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z6406 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z284,Z4007,(R (R Z7403 u80 80) u104 104),Z284⟩,⟨(R Z985 u84 84),(R Z4941 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1753,Z5718,Z1753,Z1753⟩,⟨(R u113 Z2614 113),Z6582,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z377,(R Z4192 u84 84),(R (R Z7519 u28 28) u58 58),Z377⟩,⟨Z1175,Z5139,Z1175,Z1175⟩,⟨Z1975,Z5990,Z1975,Z1975⟩,⟨(R Z3183 u58 58),(R Z6788 u80 80),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨Z542,(R Z4462 u126 126),(R (R Z7746 u59 59) u104 104),Z542⟩,⟨Z1354,(R Z5313 u84 84),Z1354,Z1354⟩,⟨Z2229,Z6170,Z2229,Z2229⟩,⟨Z3463,Z6954,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R Z7029 u59 59),(R u1 Z18 1)⟩,⟨Z566,Z4555,Z566,Z566⟩,⟨Z1395,(R Z5366 u84 84),Z1395,Z1395⟩,⟨(R Z2292 u124 124),Z6254,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z159,Z3763,(R (R Z7275 u44 44) u58 58),Z159⟩,⟨Z784,(R (R (R Z4795 u56 56) u84 84) u120 120),Z784,Z784⟩,⟨(R u29 Z1564 29),Z5580,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6456,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z314,Z4062,(R (R (R Z7436 u28 28) u80 80) u104 104),Z314⟩,⟨Z1095,(R Z5019 u126 126),Z1095,Z1095⟩,⟨Z1822,(R Z5777 u126 126),Z1822,Z1822⟩,⟨Z2779,(R (R Z6648 u44 44) u59 59),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),(R Z4258 u84 84),(R Z7567 u28 28),(R u65 Z447 65)⟩,⟨Z1204,(R Z5195 u84 84),Z1204,Z1204⟩,⟨(R Z2056 u56 56),(R Z6043 u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3319,Z6839,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z7090,Z35⟩,⟨Z606,(R (R Z4660 u56 56) u120 120),Z606,Z606⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z5408 u56 56) u84 84) u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6316 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3830,(R Z7312 u104 104),(R Z188 u84 84)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4858,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1621 64),(R (R Z5634 u56 56) u120 120),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2516 113),(R Z6500 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,(R (R Z4107 u56 56) u120 120),(R (R (R Z7472 u44 44) u59 59) u80 80),Z343⟩,⟨Z1128,Z5068,Z1128,Z1128⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5839 u56 56) u120 120),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2921 113),(R Z6720 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z495,Z4314,Z7647,Z495⟩,⟨(R Z1248 u84 84),Z5242,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2165,Z6082,Z2165,Z2165⟩,⟨Z3359,(R (R Z6881 u58 58) u59 59),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R Z7189 u80 80),(R u65 Z67 65)⟩,⟨Z692,(R Z4730 u126 126),Z692,Z692⟩,⟨(R u93 Z1488 93),(R Z5462 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6362,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z262,Z3975,(R Z7360 u59 59),Z262⟩,⟨(R Z933 u84 84),Z4910,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5676 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z364,Z4155,Z7503,Z364⟩,⟨Z1154,Z5096,Z1154,Z1154⟩,⟨Z1940,Z5958,Z1940,Z1940⟩,⟨(R Z3047 u124 124),(R Z6768 u28 28),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z516,Z4374,(R (R Z7707 u28 28) u104 104),Z516⟩,⟨(R (R Z1329 u28 28) u58 58),(R (R Z5281 u56 56) u120 120),(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨(R (R Z2210 u44 44) u59 59),Z6124,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z3432,(R (R Z6938 u80 80) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R Z7212 u58 58),(R u1 Z104 1)⟩,⟨Z746,(R (R Z4764 u56 56) u120 120),Z746,Z746⟩,⟨(R u29 Z1505 29),(R Z5519 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6414,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z288,Z4023,(R (R Z7408 u58 58) u80 80),Z288⟩,⟨Z992,(R Z4947 u84 84),Z992,Z992⟩,⟨Z1761,(R (R Z5734 u56 56) u120 120),Z1761,Z1761⟩,⟨(R Z2626 u116 116),(R Z6590 u58 58),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z382,Z4206,(R Z7524 u44 44),Z382⟩,⟨Z1180,Z5150,Z1180,Z1180⟩,⟨(R u103 Z2021 103),(R Z5998 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z3259 u128 128),(R Z6795 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z546,Z4487,(R Z7771 u104 104),Z546⟩,⟨Z1358,(R Z5322 u84 84),Z1358,Z1358⟩,⟨Z2238,Z6186,Z2238,Z2238⟩,⟨Z3471,(R Z6974 u104 104),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7069 u80 80),(R u65 Z22 65)⟩,⟨(R Z586 u28 28),(R (R Z4575 u56 56) u120 120),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1407,(R Z5372 u84 84),Z1407,Z1407⟩,⟨(R u45 Z2298 45),Z6278,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z163,Z3794,(R Z7293 u80 80),Z163⟩,⟨Z788,(R (R Z4809 u56 56) u120 120),Z788,Z788⟩,⟨(R u29 Z1569 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),(R Z6464 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z325 u39 39),Z4071,(R (R (R Z7442 u28 28) u59 59) u80 80),(R Z325 u39 39)⟩,⟨Z1108,(R (R Z5043 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u52 Z1830 52),(R (R (R Z5784 u56 56) u120 120) u126 126),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6680 u58 58),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z465,(R Z4272 u84 84),(R Z7578 u28 28),Z465⟩,⟨Z1213,(R Z5199 u84 84),Z1213,Z1213⟩,⟨(R u109 Z2122 109),Z6054,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3327,(R Z6846 u59 59),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7113,(R u1 Z39 1)⟩,⟨(R Z614 u80 80),(R (R Z4680 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),(R Z6332 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3868,(R Z7318 u59 59),(R Z192 u84 84)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4867,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1643,(R (R Z5643 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u113 Z2521 113),(R Z6514 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z347,Z4123,(R (R (R Z7486 u58 58) u59 59) u80 80),Z347⟩,⟨Z1135,(R Z5074 u84 84),Z1135,Z1135⟩,⟨(R u109 Z1906 109),(R (R (R Z5848 u56 56) u120 120) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2942,(R Z6728 u58 58),Z2942,Z2942⟩⟩,⟨⟨Z499,Z4334,(R Z7662 u104 104),Z499⟩,⟨(R (R Z1252 u84 84) u120 120),Z5247,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2174,(R Z6090 u58 58),Z2174,Z2174⟩,⟨Z3382,(R Z6893 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R (R Z7195 u44 44) u80 80),(R u65 Z71 65)⟩,⟨Z696,(R Z4735 u84 84),Z696,Z696⟩,⟨(R u93 Z1492 93),Z5475,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),(R Z6372 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z269,Z3984,(R Z7390 u59 59),Z269⟩,⟨Z954,(R (R Z4917 u56 56) u120 120),Z954,Z954⟩,⟨Z1723,(R (R Z5698 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u52 (R u49 Z2576 49) 52),(R Z6559 u58 58),(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨Z368,Z4167,Z7508,Z368⟩,⟨Z1165,Z5117,Z1165,Z1165⟩,⟨Z1957,(R Z5972 u80 80),Z1957,Z1957⟩,⟨Z3051,(R Z6779 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z528,(R (R Z4406 u56 56) u120 120),(R Z7733 u104 104),Z528⟩,⟨Z1336,(R (R Z5299 u56 56) u120 120),Z1336,Z1336⟩,⟨(R (R Z2214 u44 44) u59 59),Z6136,(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,⟨Z3451,(R (R Z6944 u59 59) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R Z7230 u104 104),(R u65 Z118 65)⟩,⟨Z767,Z4773,Z767,Z767⟩,⟨(R u29 Z1509 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),(R Z6422 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z292,(R (R Z4036 u56 56) u120 120),(R Z7414 u80 80),Z292⟩,⟨(R u52 Z999 52),(R (R Z4962 u56 56) u120 120),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1788 u39 39),(R Z5745 u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 (R u52 Z2648 52) 60),(R (R Z6604 u44 44) u104 104),(R u60 (R u52 Z2648 52) 60),(R u60 (R u52 Z2648 52) 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4213,Z7534,(R (R Z401 u80 80) u104 104)⟩,⟨Z1190,(R (R Z5161 u56 56) u120 120),Z1190,Z1190⟩,⟨(R (R u103 Z2026 103) u104 104),Z6010,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z6807 u28 28),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z551,Z4510,(R Z7788 u58 58),Z551⟩,⟨(R Z1381 u28 28),(R Z5331 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2269,Z6198,Z2269,Z2269⟩,⟨Z3495,(R (R Z6984 u28 28) u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R (R Z7080 u59 59) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z591 u28 28) u44 44),Z4599,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1411,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1411,Z1411⟩,⟨(R u45 Z2307 45),(R Z6300 u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z167,Z3811,(R (R Z7299 u80 80) u104 104),Z167⟩,⟨Z792,(R (R Z4834 u56 56) u120 120),Z792,Z792⟩,⟨(R u93 Z1583 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z6478,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z332,Z4080,(R Z7448 u80 80),Z332⟩,⟨Z1114,(R (R (R Z5052 u56 56) u120 120) u126 126),Z1114,Z1114⟩,⟨(R Z1840 u44 44),(R Z5800 u126 126),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z6684 u59 59),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z475,(R Z4280 u84 84),(R Z7597 u104 104),Z475⟩,⟨(R Z1223 u56 56),(R (R Z5206 u84 84) u126 126),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2145,Z6062,Z2145,Z2145⟩,⟨Z3337,(R Z6854 u59 59),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R Z7165 u59 59),(R u1 Z43 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4695 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R (R Z6342 u59 59) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R Z7329 u58 58),(R u65 Z221 65)⟩,⟨Z901,(R (R Z4890 u56 56) u120 120),Z901,Z901⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5649 u56 56) u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u52 (R u49 Z2526 49) 52),(R (R Z6528 u28 28) u59 59),(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩⟩,⟨⟨Z356,Z4130,Z7492,Z356⟩,⟨Z1140,(R Z5079 u84 84),Z1140,Z1140⟩,⟨Z1925,(R (R Z5859 u56 56) u120 120),Z1925,Z1925⟩,⟨(R Z2996 u124 124),Z6736,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z506,Z4350,(R Z7683 u59 59),Z506⟩,⟨(R u93 Z1286 93),Z5262,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2179,Z6102,Z2179,Z2179⟩,⟨Z3392,Z6918,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3674,Z7202,(R u1 Z90 1)⟩,⟨(R Z719 u80 80),Z4746,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2381 u126 126),(R Z6390 u58 58),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z277,Z3991,(R Z7399 u80 80),Z277⟩,⟨Z962,Z4932,Z962,Z962⟩,⟨Z1737,(R (R Z5704 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2588 49),(R Z6570 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z372,(R (R Z4176 u56 56) u120 120),(R Z7513 u28 28),Z372⟩,⟨Z1171,Z5127,Z1171,Z1171⟩,⟨(R Z1971 u104 104),Z5982,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6783 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z536,Z4446,(R Z7739 u59 59),Z536⟩,⟨Z1347,Z5306,Z1347,Z1347⟩,⟨Z2220,Z6152,Z2220,Z2220⟩,⟨Z3456,Z6949,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R (R Z7245 u28 28) u58 58),(R u65 Z128 65)⟩,⟨(R Z774 u80 80),(R Z4784 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5549 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2424 109),Z6436,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z296,Z4051,(R Z7425 u80 80),Z296⟩,⟨(R u52 Z1008 52),(R (R Z4987 u56 56) u120 120),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u103 Z1808 103),Z5754,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2714 113),(R Z6616 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4227,(R Z7541 u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1195,(R (R Z5179 u56 56) u120 120),Z1195,Z1195⟩,⟨Z2041,(R Z6018 u58 58),Z2041,Z2041⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z6821 u104 104),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z557,Z4534,(R (R Z7810 u59 59) u104 104),Z557⟩,⟨(R (R Z1385 u28 28) u59 59),(R Z5345 u84 84),(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨Z2275,Z6216,Z2275,Z2275⟩,⟨Z3501,(R Z6998 u58 58),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R (R Z7014 u59 59) u104 104),(R u1 Z8 1)⟩,⟨Z563,(R Z4547 u126 126),Z563,Z563⟩,⟨Z1392,(R Z5358 u84 84),Z1392,Z1392⟩,⟨Z2286,Z6238,Z2286,Z2286⟩⟩,⟨⟨Z150,Z3758,(R Z7263 u59 59),Z150⟩,⟨Z781,(R Z4790 u84 84),Z781,Z781⟩,⟨(R u29 Z1554 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2457 u44 44),(R Z6450 u28 28),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z303,(R Z4058 u84 84),(R (R Z7432 u59 59) u80 80),Z303⟩,⟨(R u93 Z1077 93),Z5014,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R Z5772 u126 126),Z1818,Z1818⟩,⟨(R Z2755 u56 56),(R Z6638 u44 44),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4251,(R (R Z7550 u44 44) u59 59),(R u65 Z440 65)⟩,⟨Z1201,(R (R (R Z5188 u56 56) u120 120) u126 126),Z1201,Z1201⟩,⟨(R Z2052 u39 39),Z6034,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R (R Z6831 u28 28) u104 104),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,Z7086,(R u65 Z31 65)⟩,⟨Z600,Z4619,Z600,Z600⟩,⟨Z1451,(R (R Z5401 u84 84) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2316 109),(R Z6310 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z180,Z3821,(R Z7309 u28 28),Z180⟩,⟨Z797,Z4854,Z797,Z797⟩,⟨(R u93 Z1594 93),Z5618,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),(R Z6494 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,Z4099,(R (R Z7464 u80 80) u104 104),Z340⟩,⟨Z1124,Z5062,Z1124,Z1124⟩,⟨(R (R Z1865 u104 104) u116 116),Z5810,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u103 Z2833 103),(R Z6716 u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z488,(R (R (R Z4300 u56 56) u84 84) u120 120),(R (R Z7636 u28 28) u44 44),Z488⟩,⟨Z1230,Z5230,Z1230,Z1230⟩,⟨(R Z2161 u58 58),(R Z6072 u104 104),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3353,(R (R Z6866 u44 44) u58 58),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R Z7185 u58 58),(R u65 Z64 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4716 u56 56) u120 120) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5455,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6354,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z255,Z3881,(R (R Z7351 u28 28) u59 59),Z255⟩,⟨(R Z930 u84 84),(R (R Z4900 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5659 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6542 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z361,Z4147,(R Z7499 u59 59),Z361⟩,⟨Z1146,(R Z5087 u84 84),Z1146,Z1146⟩,⟨Z1935,Z5907,Z1935,Z1935⟩,⟨Z3043,(R Z6756 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z511,(R Z4363 u126 126),(R (R Z7694 u28 28) u58 58),Z511⟩,⟨Z1307,(R (R Z5273 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2187,Z6118,Z2187,Z2187⟩,⟨Z3417,(R Z6934 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3696,(R Z7207 u104 104),(R u1 Z101 1)⟩,⟨Z729,Z4754,Z729,Z729⟩,⟨(R u29 Z1501 29),(R (R (R Z5504 u56 56) u120 120) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R Z6408 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z285,Z4008,(R (R Z7404 u44 44) u80 80),Z285⟩,⟨(R Z986 u84 84),(R Z4942 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,Z5720,Z1756,Z1756⟩,⟨(R u113 Z2615 113),Z6584,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z378,Z4194,(R (R Z7520 u28 28) u59 59),Z378⟩,⟨Z1177,Z5143,Z1177,Z1177⟩,⟨(R Z1976 u104 104),Z5992,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3211,(R (R Z6790 u58 58) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z543,(R Z4463 u126 126),(R Z7760 u58 58),Z543⟩,⟨Z1355,(R Z5316 u84 84),Z1355,Z1355⟩,⟨Z2235,(R Z6176 u80 80),Z2235,Z2235⟩,⟨Z3464,(R Z6956 u58 58),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R Z7053 u80 80),(R u65 Z19 65)⟩,⟨Z567,Z4556,Z567,Z567⟩,⟨Z1396,(R Z5368 u84 84),Z1396,Z1396⟩,⟨(R Z2293 u124 124),Z6258,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z160,Z3767,(R Z7284 u58 58),Z160⟩,⟨Z785,Z4799,Z785,Z785⟩,⟨(R u29 Z1565 29),(R (R (R Z5582 u56 56) u120 120) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z6458,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z321,Z4066,(R (R (R Z7437 u28 28) u44 44) u80 80),Z321⟩,⟨Z1101,Z5020,Z1101,Z1101⟩,⟨(R u52 Z1824 52),(R (R Z5779 u56 56) u120 120),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6674,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z455,(R Z4262 u84 84),(R Z7570 u104 104),Z455⟩,⟨Z1207,(R Z5196 u84 84),Z1207,Z1207⟩,⟨(R u45 Z2084 45),Z6046,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3320,(R Z6840 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R Z7093 u59 59),(R u1 Z36 1)⟩,⟨Z607,(R Z4667 u126 126),Z607,Z607⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5410 u84 84) u126 126),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),(R (R Z6318 u80 80) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z189,Z3854,(R Z7313 u44 44),Z189⟩,⟨(R u113 (R u65 Z866 65) 113),Z4861,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1626 64),(R Z5636 u126 126),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2517 113),(R (R Z6502 u28 28) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4108 u56 56) u120 120),(R (R Z7480 u58 58) u80 80),(R u103 Z344 103)⟩,⟨Z1132,(R (R Z5069 u56 56) u120 120),Z1132,Z1132⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5843 u56 56) u120 120),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2933 113),Z6721,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z496,Z4318,(R Z7649 u58 58),Z496⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5243 u56 56) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2170,Z6084,Z2170,Z2170⟩,⟨Z3372,(R Z6886 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R (R Z7191 u28 28) u80 80),(R u65 Z68 65)⟩,⟨Z693,(R Z4731 u126 126),Z693,Z693⟩,⟨(R u93 Z1489 93),Z5464,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6366,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z263,Z3979,(R Z7362 u104 104),Z263⟩,⟨Z934,Z4911,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5678 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6554,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z365,Z4156,(R Z7504 u104 104),Z365⟩,⟨Z1155,(R (R Z5098 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨(R Z3048 u124 124),Z6774,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z518,Z4382,(R (R (R Z7709 u28 28) u58 58) u104 104),Z518⟩,⟨(R (R Z1330 u28 28) u58 58),(R Z5283 u126 126),(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨(R Z2211 u44 44),Z6130,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3433,(R (R Z6939 u44 44) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R Z7224 u58 58),(R u65 Z115 65)⟩,⟨Z747,(R Z4768 u84 84),Z747,Z747⟩,⟨(R u29 Z1506 29),Z5520,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),Z6416,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z289,Z4027,(R (R Z7409 u59 59) u80 80),Z289⟩,⟨(R u52 Z993 52),(R (R (R Z4948 u56 56) u84 84) u120 120),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1762,Z5737,Z1762,Z1762⟩,⟨(R u60 (R u52 Z2636 52) 60),(R Z6592 u58 58),(R u60 (R u52 Z2636 52) 60),(R u60 (R u52 Z2636 52) 60)⟩⟩,⟨⟨Z385,Z4210,Z7526,Z385⟩,⟨Z1181,(R (R Z5153 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u103 Z2022 103),(R Z6000 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z3260 u128 128),(R Z6798 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z547,Z4494,(R (R Z7773 u58 58) u104 104),Z547⟩,⟨Z1359,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1359,Z1359⟩,⟨Z2239,(R Z6192 u28 28),Z2239,Z2239⟩,⟨Z3488,Z6977,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R Z7070 u80 80),(R u65 Z23 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z4576 u56 56) u120 120),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1408,(R Z5373 u84 84),Z1408,Z1408⟩,⟨(R u45 Z2300 45),(R Z6286 u59 59),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z164,Z3795,(R Z7294 u80 80),Z164⟩,⟨Z789,Z4815,Z789,Z789⟩,⟨(R u93 Z1580 93),(R Z5596 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R Z6466 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z328,Z4075,(R Z7444 u80 80),Z328⟩,⟨Z1111,(R (R Z5047 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1831,(R (R Z5785 u56 56) u120 120),Z1831,Z1831⟩,⟨(R Z2785 u126 126),(R Z6681 u59 59),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z469,(R Z4274 u84 84),(R (R Z7580 u28 28) u104 104),Z469⟩,⟨Z1215,(R Z5202 u84 84),Z1215,Z1215⟩,⟨(R u109 Z2128 109),Z6056,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3328,(R Z6848 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R Z7115 u58 58),(R u1 Z40 1)⟩,⟨(R Z617 u80 80),(R Z4687 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5417 u84 84) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),(R Z6334 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3873,(R Z7321 u28 28),(R Z193 u84 84)⟩,⟨Z883,(R (R Z4872 u56 56) u120 120),Z883,Z883⟩,⟨(R Z1653 u80 80),(R Z5645 u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2522,(R Z6516 u28 28),Z2522,Z2522⟩⟩,⟨⟨Z353,Z4124,Z7489,Z353⟩,⟨Z1137,(R Z5075 u84 84),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5849 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6729 u59 59),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z500,Z4336,(R (R Z7664 u58 58) u104 104),Z500⟩,⟨Z1254,Z5253,Z1254,Z1254⟩,⟨Z2176,(R Z6092 u58 58),Z2176,Z2176⟩,⟨Z3384,(R Z6902 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z87,Z3656,(R Z7197 u80 80),Z87⟩,⟨Z714,Z4737,Z714,Z714⟩,⟨(R u93 Z1493 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),(R Z6374 u44 44),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z270,(R Z3986 u84 84),(R Z7393 u59 59),Z270⟩,⟨Z958,(R Z4921 u84 84),Z958,Z958⟩,⟨Z1733,(R Z5700 u126 126),Z1733,Z1733⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z6560 u58 58),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨Z369,Z4170,(R Z7509 u58 58),Z369⟩,⟨Z1167,Z5118,Z1167,Z1167⟩,⟨Z1967,Z5974,Z1967,Z1967⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6780 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z531,Z4418,(R Z7734 u44 44),Z531⟩,⟨Z1337,(R Z5301 u126 126),Z1337,Z1337⟩,⟨Z2217,(R Z6138 u104 104),Z2217,Z2217⟩,⟨Z3452,Z6946,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R Z7235 u58 58),(R u65 Z125 65)⟩,⟨(R Z771 u80 80),Z4775,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1510 29),Z5537,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),Z6430,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z293,(R Z4043 u126 126),(R (R Z7415 u80 80) u104 104),Z293⟩,⟨Z1001,Z4974,Z1001,Z1001⟩,⟨Z1789,(R (R (R Z5748 u56 56) u120 120) u126 126),Z1789,Z1789⟩,⟨(R (R u52 Z2651 52) u56 56),(R Z6610 u104 104),(R (R u52 Z2651 52) u56 56),(R (R u52 Z2651 52) u56 56)⟩⟩,⟨⟨(R Z402 u104 104),Z4215,(R Z7536 u58 58),(R Z402 u104 104)⟩,⟨Z1191,(R Z5163 u126 126),Z1191,Z1191⟩,⟨(R (R u103 Z2027 103) u104 104),Z6012,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u64 Z3267 64),(R Z6810 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z554,Z4520,(R Z7789 u59 59),Z554⟩,⟨(R (R Z1382 u28 28) u59 59),(R Z5335 u84 84),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨Z2270,(R Z6202 u104 104),Z2270,Z2270⟩,⟨Z3496,(R Z6987 u28 28),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,Z7082,(R u65 Z27 65)⟩,⟨Z593,(R (R Z4606 u56 56) u120 120),Z593,Z593⟩,⟨Z1412,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R Z6302 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z172,Z3813,(R Z7302 u80 80),Z172⟩,⟨Z793,(R Z4836 u126 126),Z793,Z793⟩,⟨(R u93 Z1590 93),Z5610,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),(R Z6482 u58 58),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4083,(R (R Z7451 u59 59) u80 80),(R u103 Z333 103)⟩,⟨Z1116,(R (R Z5053 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1846,(R (R Z5803 u56 56) u120 120),Z1846,Z1846⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6690 u58 58),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z478,(R Z4286 u84 84),(R (R Z7615 u44 44) u58 58),Z478⟩,⟨(R Z1224 u56 56),(R Z5207 u84 84),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6064,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3339,(R Z6858 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R Z7173 u80 80),(R u1 Z44 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4696 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1476 29),Z5436,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,(R (R Z6343 u59 59) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R Z7330 u59 59),(R u65 Z232 65)⟩,⟨Z906,(R (R Z4894 u56 56) u120 120),Z906,Z906⟩,⟨(R (R Z1657 u80 80) u128 128),Z5654,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2528 49),Z6534,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z357,Z4131,(R Z7493 u104 104),Z357⟩,⟨Z1142,(R Z5081 u84 84),Z1142,Z1142⟩,⟨Z1927,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1927,Z1927⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6745 u58 58),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z507,(R (R Z4354 u56 56) u120 120),(R (R Z7685 u58 58) u59 59),Z507⟩,⟨(R u93 Z1287 93),Z5263,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,Z6106,Z2182,Z2182⟩,⟨Z3393,Z6927,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,Z7203,(R u1 Z91 1)⟩,⟨(R Z720 u80 80),(R (R Z4747 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5497 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,(R Z6394 u59 59),Z2382,Z2382⟩⟩,⟨⟨Z281,Z3994,(R (R Z7400 u28 28) u80 80),Z281⟩,⟨Z979,(R (R Z4933 u56 56) u120 120),Z979,Z979⟩,⟨Z1749,Z5711,Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R Z6572 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z373,(R Z4183 u126 126),(R (R Z7514 u28 28) u104 104),Z373⟩,⟨Z1172,Z5132,Z1172,Z1172⟩,⟨(R Z1972 u104 104),Z5984,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6784 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z537,Z4450,(R (R Z7741 u44 44) u104 104),Z537⟩,⟨Z1348,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1348,Z1348⟩,⟨Z2223,Z6154,Z2223,Z2223⟩,⟨Z3458,Z6950,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,Z7248,(R u65 Z129 65)⟩,⟨Z776,(R Z4785 u84 84),Z776,Z776⟩,⟨(R u93 Z1531 93),Z5554,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R Z6438 u58 58),Z2435,Z2435⟩⟩,⟨⟨Z297,Z4052,(R (R Z7426 u80 80) u104 104),Z297⟩,⟨Z1042,Z4997,Z1042,Z1042⟩,⟨(R u103 Z1809 103),(R (R Z5757 u56 56) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2720 113),(R (R Z6620 u58 58) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,(R (R Z4238 u56 56) u120 120),(R Z7542 u104 104),Z406⟩,⟨Z1196,(R Z5181 u126 126),Z1196,Z1196⟩,⟨Z2043,(R Z6020 u58 58),Z2043,Z2043⟩,⟨(R u64 Z3274 64),(R Z6822 u44 44),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z559,(R (R Z4538 u56 56) u120 120),(R (R Z7825 u44 44) u59 59),Z559⟩,⟨Z1388,(R Z5347 u84 84),Z1388,Z1388⟩,⟨Z2277,Z6218,Z2277,Z2277⟩,⟨Z3505,(R Z7001 u104 104),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33457 ok33457)
