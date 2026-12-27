import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s39632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727329300533) (lf 828739301008474124) (lf 57349)) (node (lf 101165338640532) (lf 95668450738192) (lf 9076734923155465437220) (lf 101165338640532)) (node (lf 9076626847213796245654) (lf 918834384642424848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 9298122879135705120814) (lf 1744981) (lf 1744981))) (node (node (lf 1122313) (lf 8389402689) (lf 936826793187606542) (lf 1122313)) (node (lf 87046201075363972919787536) (lf 954848888547205148) (lf 8707800060372300988486) (lf 87046201075363972919787536)) (node (lf 12953559197) (lf 7084369463003828371480) (lf 12953559197) (lf 12953559197)) (node (lf 761931) (lf 747682759421771784) (lf 761931) (lf 761931))) (node (node (lf 96217938911371) (lf 3391789) (lf 6789149498030877360148) (lf 96217938911371)) (node (lf 1044936280432230536) (lf 918833290969448500) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630279) (lf 7527136358968959959068) (lf 1630279) (lf 1630279)) (node (lf 123709958095056) (lf 828752501791981604) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7822230220957683957892) (lf 3473751) (lf 1071947978161569824) (lf 7822230220957683957892)) (node (lf 12953460911) (lf 1135030259721961539) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082885) (lf 7896161313535881281566) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 7231763262812585050120) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1204363) (lf 65428660084791) (lf 96766419206156) (lf 1204363)) (node (lf 85835946946058649289785356) (lf 138549404860432) (lf 936849889374634040) (lf 85835946946058649289785356)) (node (lf 12416639129) (lf 1008918473160097808) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319253) (lf 8265096207105371308084) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 13490004101) (lf 3211529) (lf 1044931880103510030) (lf 13490004101)) (node (lf 11611185285) (lf 878301993499017246) (lf 9003056057440805912656) (lf 11611185285)) (node (lf 12953575607) (lf 9298077831044803428376) (lf 12953575607) (lf 12953575607)) (node (lf 1728667) (lf 936825696562053132) (lf 1728667) (lf 1728667))) (node (node (lf 44532435656717) (lf 3506487) (lf 1044916484390453268) (lf 44532435656717)) (node (lf 33538124849165) (lf 1008913531129298998) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874311) (lf 9298167905236374257692) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 11812429912) (lf 1892547) (lf 1892547))) (node (node (lf 100615582834835) (lf 3408225) (lf 891820483057057824) (lf 100615582834835)) (node (lf 29140480991253) (lf 774704900767711248) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132620) (lf 7527082324569524437036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 7305586267904576503816) (lf 8389501029) (lf 8389501029)))) (node (node (node (lf 9463472261) (lf 16577650871) (lf 8560226075896518934540) (lf 9463472261)) (node (lf 86441664234464075638292494) (lf 864774695835664408) (lf 1044949474571255888) (lf 86441664234464075638292494)) (node (lf 1007677) (lf 7895909108658213191704) (lf 1007677) (lf 1007677)) (node (lf 65426780905495) (lf 7527172407557188288576) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 15944059559941) (lf 3195157) (lf 8560226076996030562318) (lf 15944059559941)) (node (lf 11745419399) (lf 1134993975838007326) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 8264852999531353325596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16980386013) (lf 85222083526676) (lf 16980386013) (lf 16980386013))) (node (node (lf 14161207443) (lf 3473729) (lf 738672808166719510) (lf 14161207443)) (node (lf 103915460010125) (lf 1008913531800387648) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147973) (lf 7822203200455068467230) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 107762542116932) (lf 7852564549) (lf 7852564549))) (node (node (lf 7896026205551422750854) (lf 3506547) (lf 1098992666072973344) (lf 7896026205551422750854)) (node (lf 134702859460757) (lf 918821190502694928) (lf 134702859460757) (lf 134702859460757)) (node (lf 1712209) (lf 7896125292435443646508) (lf 1712209) (lf 1712209)) (node (lf 1135037413930401964) (lf 936845488643768328) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 1543626759) (lf 114852565098911132447113276) (lf 792716007318929422) (lf 1543626759)) (node (lf 35736342749209) (lf 734173611149213724) (lf 8781587028970692018232) (lf 35736342749209)) (node (lf 1466523) (lf 7527046284777389129752) (lf 1466523) (lf 1466523)) (node (lf 1108007568553853078) (lf 9298122893429356281928) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 774704907278172292) (lf 3440927) (lf 675621313871790100) (lf 774704907278172292)) (node (lf 15637880999) (lf 1135001672419213347) (lf 15637880999) (lf 15637880999)) (node (lf 97926090784102505085681668) (lf 7895990175650529263644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843423) (lf 1107970730551590934) (lf 1843423) (lf 1843423))) (node (node (lf 99516339626131) (lf 3457357) (lf 9076861016248450646038) (lf 99516339626131)) (node (lf 11142328850567594819598) (lf 1135019264605519939) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772262603) (lf 8264961087021922041886) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 127553751547992) (lf 7986815079) (lf 7986815079))) (node (node (lf 48929945329673) (lf 3506557) (lf 96768029818916) (lf 48929945329673)) (node (lf 93694038668630720082395158) (lf 864786790262095888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223377) (lf 7896026214343152943150) (lf 6510223377) (lf 6510223377)) (node (lf 893033) (lf 9076861008551869251592) (lf 893033) (lf 893033))))) (node (node (node (node (lf 286727) (lf 16443662549) (lf 1071933684510359564) (lf 286727)) (node (lf 1269787) (lf 107215269134352) (lf 936845490657034278) (lf 1269787)) (node (lf 31339772813337) (lf 1135007169977434128) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327403610181) (lf 8264961099116549947444) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 40133852274697) (lf 3187075) (lf 1071934784021987342) (lf 40133852274697)) (node (lf 1351843) (lf 1008892084880957468) (lf 1071965570348023878) (lf 1351843)) (node (lf 16980091061) (lf 8264961083723387158552) (lf 16980091061) (lf 16980091061)) (node (lf 1007711) (lf 936833943771676680) (lf 1007711) (lf 1007711))) (node (node (lf 95667109314694) (lf 3408175) (lf 96766956077076) (lf 95667109314694)) (node (lf 3020251147) (lf 1008905279020367907) (lf 3020251147) (lf 3020251147)) (node (lf 127008023044231) (lf 9298023790048298139676) (lf 127008023044231) (lf 127008023044231)) (node (lf 942181) (lf 96768164585510) (lf 942181) (lf 942181))) (node (node (lf 47830433718291) (lf 3211609) (lf 108863462883360) (lf 47830433718291)) (node (lf 3691421747) (lf 774702701744422928) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 9298122870339612098590) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908967) (lf 8781289765007005958152) (lf 1908967) (lf 1908967)))) (node (node (node (lf 1597587) (lf 1684411688424226870) (lf 7674674273965792755724) (lf 1597587)) (node (lf 85837127663780156267462668) (lf 702645109250031640) (lf 1098979475960266808) (lf 85837127663780156267462668)) (node (lf 106115288703129) (lf 1135023662652096528) (lf 106115288703129) (lf 106115288703129)) (node (lf 1098999269653364932) (lf 7527136373262611120182) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 1006739467) (lf 3326217) (lf 828740402667782158) (lf 1006739467)) (node (lf 99517413499013) (lf 900809546275553310) (lf 1108015258624950360) (lf 99517413499013)) (node (lf 12819292335) (lf 8265105198911463276568) (lf 12819292335) (lf 12819292335)) (node (lf 6510321749) (lf 698140415144149006) (lf 6510321749) (lf 6510321749))) (node (node (lf 10035389073414974177288) (lf 3277113) (lf 9076861015148939018260) (lf 10035389073414974177288)) (node (lf 11068532857727317475340) (lf 900827140743299136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259986953) (lf 7084324430306089467934) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 130853696135278) (lf 1925283) (lf 1925283))) (node (node (lf 118208171548823) (lf 3514795) (lf 1062957271447273504) (lf 118208171548823)) (node (lf 31339638464533) (lf 900805692213133328) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449747527) (lf 7084369473998944649260) (lf 7449747527) (lf 7449747527)) (node (lf 68726792429613) (lf 8781325793804024987656) (lf 68726792429613) (lf 68726792429613)))) (node (node (node (lf 10000375941) (lf 16443580601) (lf 1062926485121859596) (lf 10000375941)) (node (lf 105014031999119) (lf 918817891968114712) (lf 127555160834136) (lf 105014031999119)) (node (lf 1007679) (lf 6420178589958019465240) (lf 1007679) (lf 1007679)) (node (lf 103367511432038939215052822) (lf 9298059838636526469184) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 42334217707533) (lf 3326231) (lf 1044913185855569934) (lf 42334217707533)) (node (lf 15503515783) (lf 878307491996762156) (lf 15503515783) (lf 15503515783)) (node (lf 106115624272048) (lf 6715389547731715719196) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832803997) (lf 1062934734143586324) (lf 14832803997) (lf 14832803997))) (node (node (lf 29139004465171) (lf 3195205) (lf 1062946279149895702) (lf 29139004465171)) (node (lf 8707655931444491223180) (lf 1135014321366990912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147913) (lf 6715425577628246376478) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 936857582399258694) (lf 16443580645) (lf 16443580645))) (node (node (lf 31337759301653) (lf 3252619) (lf 1099005860212703264) (lf 31337759301653)) (node (lf 9002857885867424759956) (lf 1134993975837704208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 9298113870836938735660) (lf 6510223433) (lf 6510223433)) (node (lf 909419) (lf 828737104132898824) (lf 909419) (lf 909419)))) (node (node (node (lf 4764917767) (lf 139104597278908) (lf 7674521152677973508110) (lf 4764917767)) (node (lf 53330676293663) (lf 810737553593761820) (lf 891820484265033796) (lf 53330676293663)) (node (lf 4362575925) (lf 9297933715856727310360) (lf 4362575925) (lf 4362575925)) (node (lf 48934106603545) (lf 8265105227498765598796) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 7527046286980775231620) (lf 3244321) (lf 747678904554356756) (lf 7527046286980775231620)) (node (lf 15637815461) (lf 864786796906020910) (lf 15637815461) (lf 15637815461)) (node (lf 117111747322053) (lf 7084360458003596869660) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 11812167712) (lf 1826975) (lf 1826975))) (node (node (lf 99516339658901) (lf 3408207) (lf 936838887815544864) (lf 99516339658901)) (node (lf 131403519221927) (lf 1008922875703066708) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921869) (lf 7822284265248361283614) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798663) (lf 135250333057112) (lf 7986798663) (lf 7986798663))) (node (node (lf 48932092911641) (lf 109962102112323) (lf 7674728330355460833316) (lf 48932092911641)) (node (lf 93696104730988573316399126) (lf 1008901980485435408) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15034097864) (lf 7822284274044454305838) (lf 15034097864) (lf 15034097864)) (node (lf 1657385143260479568) (lf 7305550241306580729868) (lf 1657385143260479568) (lf 1657385143260479568))))) (node (node (node (node (lf 1138821) (lf 16980549813) (lf 8707601870102859120652) (lf 1138821)) (node (lf 221195) (lf 112163272884240) (lf 7674737338654227218470) (lf 221195)) (node (lf 1405158271937331224) (lf 963875879145439248) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 102762974726248130400632900) (lf 7896071253637961613364) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 9740205143286557491204) (lf 3293443) (lf 7674584203072756809742) (lf 9740205143286557491204)) (node (lf 1351717) (lf 1135014318951071772) (lf 9003056051943247773766) (lf 1351717)) (node (lf 9298023808193998979228) (lf 7896071238244798824472) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1827037) (lf 1071941932593037320) (lf 1827037) (lf 1827037))) (node (node (lf 9346855575561) (lf 3522863) (lf 8707691946493453205524) (lf 9346855575561)) (node (lf 11611234443) (lf 1135006073083625524) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 7896125283639350624284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843843) (lf 1062940781927301158) (lf 843843) (lf 843843))) (node (node (lf 30238650327059) (lf 3359067) (lf 129754184122400) (lf 30238650327059)) (node (lf 12148170899) (lf 864774695634010128) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301325) (lf 7084333445201925619756) (lf 121510062301325) (lf 121510062301325)) (node (lf 1925227) (lf 6789068426640514777096) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1409359877) (lf 2023655) (lf 7305793435686459179020) (lf 1409359877)) (node (lf 846763051944411276) (lf 878288798956634136) (lf 107763951403076) (lf 846763051944411276)) (node (lf 12416622745) (lf 5829873772398985314328) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 8265042165009354391606) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 11476770955) (lf 3375377) (lf 7305793436785970806798) (lf 11476770955)) (node (lf 30239724199943) (lf 954849988058832926) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564847) (lf 6420178592157042720796) (lf 1564847) (lf 1564847)) (node (lf 6241820749) (lf 891797947900542990) (lf 6241820749) (lf 6241820749))) (node (node (lf 1204243) (lf 3440955) (lf 828744798566613014) (lf 1204243)) (node (lf 97318390292621) (lf 954868685058244672) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745221) (lf 7895981169550786134046) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 101165472350264) (lf 1876069) (lf 1876069))) (node (node (lf 118208171532435) (lf 3178857) (lf 108857557303328) (lf 118208171532435)) (node (lf 93091568025198314593337364) (lf 1008892084880637968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5033746447) (lf 9297978762848117375020) (lf 5033746447) (lf 5033746447)) (node (lf 130307900154029) (lf 828737101985218568) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 13221666949) (lf 135256306679992) (lf 9076861010750892507148) (lf 13221666949)) (node (lf 999903581552459926) (lf 963859940656201752) (lf 1108015262517346412) (lf 999903581552459926)) (node (lf 1564861) (lf 7379409281792660979736) (lf 1564861) (lf 1564861)) (node (lf 135804116164759) (lf 9298077853035035983936) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 81000834017446539126980612) (lf 3375389) (lf 1107963581578280974) (lf 81000834017446539126980612)) (node (lf 11879637157) (lf 918841537910636588) (lf 11879637157) (lf 11879637157)) (node (lf 614467) (lf 7822194192156302082076) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 96767426347030) (lf 1826911) (lf 1826911))) (node (node (lf 46732801155093) (lf 3162439) (lf 7305793441184017317910) (lf 46732801155093)) (node (lf 1433647) (lf 1135017068199903304) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 7822230222052832739358) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 1062958374113345606) (lf 15906676933) (lf 15906676933))) (node (node (lf 48930482233367) (lf 3449251) (lf 1108016358136594464) (lf 48930482233367)) (node (lf 1499191) (lf 864785690750451728) (lf 1499191) (lf 1499191)) (node (lf 6510223377) (lf 7084360467899201519662) (lf 6510223377) (lf 6510223377)) (node (lf 16040911023) (lf 8560172030501967134728) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11208302727) (lf 16577847487) (lf 8781325797102559870990) (lf 11208302727)) (node (lf 35736342732817) (lf 864780749122306076) (lf 936856480538820676) (lf 35736342732817)) (node (lf 4094074925) (lf 8264925054926368129048) (lf 4094074925) (lf 4094074925)) (node (lf 53332287332377) (lf 9298167936022699835476) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1140973579) (lf 3309861) (lf 81369766297620) (lf 1140973579)) (node (lf 12416589961) (lf 1008901980485607470) (lf 12416589961) (lf 12416589961)) (node (lf 125907571875973) (lf 9297969746852769595420) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510288977) (lf 108856349032475) (lf 6510288977) (lf 6510288977))) (node (node (lf 99516339626117) (lf 3375445) (lf 96768163627040) (lf 99516339626117)) (node (lf 105015105872015) (lf 1135023662652096579) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132727140365) (lf 7822320294045380313118) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577798375) (lf 1099008061853302892) (lf 16577798375) (lf 16577798375))) (node (node (lf 84628054252200188107210772) (lf 89620666875920) (lf 891802892078989348) (lf 84628054252200188107210772)) (node (lf 135802505339063) (lf 900818886352863248) (lf 135802505339063) (lf 135802505339063)) (node (lf 7718232147) (lf 7896107279136445759534) (lf 7718232147) (lf 7718232147)) (node (lf 16443662547) (lf 7674512144379207122956) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1138823) (lf 139104664461493) (lf 828759097855115276) (lf 1138823)) (node (lf 1269899) (lf 117660831105040) (lf 8781587019075087368230) (lf 1269899)) (node (lf 12416639157) (lf 1008916274136809488) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726246480931749908) (lf 7896125296833490157620) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 110511187370119) (lf 3482023) (lf 7674593210272011567118) (lf 110511187370119)) (node (lf 10773348927599370608674) (lf 810737553727979550) (lf 1071971067906162768) (lf 10773348927599370608674)) (node (lf 4362592287) (lf 8265042148516679974936) (lf 4362592287) (lf 4362592287)) (node (lf 1827027) (lf 698140415009931276) (lf 1827027) (lf 1827027))) (node (node (lf 44531361898505) (lf 3359031) (lf 891794095985967124) (lf 44531361898505)) (node (lf 8633859947400709554314) (lf 878307492667850806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964805) (lf 8265096193911231774748) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 107763951951940) (lf 1876163) (lf 1876163))) (node (node (lf 84023517438318590189256710) (lf 3490139) (lf 891813885987192864) (lf 84023517438318590189256710)) (node (lf 8929043885775664726162) (lf 963853888912556048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 8264925065921484406828) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 6124994647185017716744) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 4630618117) (lf 16577781943) (lf 891789697939456012) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 819744752580083736) (lf 1044943977013116998) (lf 8117414155484147122316)) (node (lf 1515673) (lf 7084252369413516525592) (lf 1515673) (lf 1515673)) (node (lf 65426915254343) (lf 9298077847537477845046) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 7453250302387237781643) (lf 3522833) (lf 7674737325460087685134) (lf 7453250302387237781643)) (node (lf 10847144907794593103878) (lf 1008895937332641822) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738222010401) (lf 7379409283991684235292) (lf 35738222010401) (lf 35738222010401)) (node (lf 6241755165) (lf 85221681332238) (lf 6241755165) (lf 6241755165))) (node (node (lf 10134659219) (lf 3350935) (lf 1062931982679539734) (lf 10134659219)) (node (lf 130304007577765) (lf 963877535526600768) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852041) (lf 6715398556030482104350) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258149) (lf 1107986673805738040) (lf 7047258149) (lf 7047258149))) (node (node (lf 7895918115861830975622) (lf 3342697) (lf 1107994367903711264) (lf 7895918115861830975622)) (node (lf 134702322573461) (lf 810734797835190288) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920481182422974478) (lf 8265006130714777223212) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139104127393965) (lf 1107960283042938888) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1006706695) (lf 1007731) (lf 666610816082149390) (lf 1006706695)) (node (lf 18144022470673) (lf 1008889885857701912) (lf 8560181064089500958776) (lf 18144022470673)) (node (lf 1564851) (lf 8264852997332330070040) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951430) (lf 8265105220901695832128) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 95118293049477) (lf 3490077) (lf 6051207677487115059220) (lf 95118293049477)) (node (lf 12416589991) (lf 1008900880973791267) (lf 12416589991) (lf 12416589991)) (node (lf 1663171) (lf 6641611578635998052380) (lf 1663171) (lf 1663171)) (node (lf 778327) (lf 85222218203158) (lf 778327) (lf 778327))) (node (node (lf 83418980840614172431630340) (lf 3342663) (lf 936831191771381782) (lf 83418980840614172431630340)) (node (lf 11142112669538808283150) (lf 963882476215304259) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044949476249747592) (lf 7084369466302363254814) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15369543845) (lf 1062963871671484496) (lf 15369543845) (lf 15369543845))) (node (node (lf 18143619751945) (lf 3391869) (lf 9076545771971115532324) (lf 18143619751945)) (node (lf 65424767508519) (lf 1008900880973791248) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395921) (lf 8264952088618760306734) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449976913) (lf 936823495189987336) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 13355835527) (lf 15973728446) (lf 96766552965134) (lf 13355835527)) (node (lf 53328528744465) (lf 900827138327379996) (lf 9003074065242245660740) (lf 53328528744465)) (node (lf 8389107757) (lf 7822230218754297856024) (lf 8389107757) (lf 8389107757)) (node (lf 12691792317210438467608) (lf 698134917183275016) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 3154255887) (lf 3260711) (lf 792723704303091732) (lf 3154255887)) (node (lf 828759099600830600) (lf 864790095440904244) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7822338331541218279556) (lf 7896026204447548293148) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106389051217826615441096736) (lf 135250333057056) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 6641530511650192507012) (lf 3539285) (lf 936839987327189024) (lf 6641530511650192507012)) (node (lf 8781505959783715651726) (lf 1135024762163740739) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 7822338308443889827870) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 1108016360619688046) (lf 16040911047) (lf 16040911047))) (node (node (lf 101715094462601) (lf 86865915133968) (lf 8560226089090658467876) (lf 101715094462601)) (node (lf 135801968320663) (lf 1008905279020367888) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 9298077843139431333934) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 8559964867118130970636) (lf 16309182643) (lf 16309182643)))))) (node (node (node (node (node (lf 155653) (lf 68727329169461) (lf 936825693675978764) (lf 155653)) (node (lf 828746454143238280) (lf 107214597963792) (lf 1044925280483475492) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 954863182198259728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972369477) (lf 9298167915131978907694) (lf 48933972369477) (lf 48933972369477))) (node (node (lf 13745036271623) (lf 794689) (lf 78071231414286) (lf 13745036271623)) (node (lf 87046201075363972785569808) (lf 963856087936163868) (lf 8781587036667273412678) (lf 87046201075363972785569808)) (node (lf 16980123837) (lf 7379517368183718068248) (lf 16980123837) (lf 16980123837)) (node (lf 1007709) (lf 96767426232328) (lf 1007709) (lf 1007709))) (node (node (lf 96217938911367) (lf 3457325) (lf 747678907909849108) (lf 96217938911367)) (node (lf 1044936280432214152) (lf 954862087988478004) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5839069255) (lf 7822284264148849655836) (lf 5839069255) (lf 5839069255)) (node (lf 15101313232) (lf 882795697320525860) (lf 15101313232) (lf 15101313232))) (node (node (lf 7822230220957885309060) (lf 3490135) (lf 1107976775717404704) (lf 7822230220957885309060)) (node (lf 12953460909) (lf 1135030264486920288) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082829) (lf 8265096195010743402526) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 7674485120582419595272) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1335435) (lf 1684411689229664342) (lf 1044931879969292300) (lf 1335435)) (node (lf 85837127537679366701088780) (lf 138546787147792) (lf 101166881636408) (lf 85837127537679366701088780)) (node (lf 1515703) (lf 1135019264605519888) (lf 1515703) (lf 1515703)) (node (lf 134705007206597) (lf 9298113875234985246772) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 13490135177) (lf 3227913) (lf 1062946278613024782) (lf 13490135177)) (node (lf 15369347237) (lf 864780749256523806) (lf 8781713142954398154832) (lf 15369347237)) (node (lf 12953575599) (lf 7896161310237346398232) (lf 12953575599) (lf 12953575599)) (node (lf 1663131) (lf 85221547114508) (lf 1663131) (lf 1663131))) (node (node (lf 44532435656713) (lf 3522871) (lf 1062930883168370708) (lf 44532435656713)) (node (lf 59926403915789) (lf 1135007172595253302) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 6420241643651337650206) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 127555161251944) (lf 1892515) (lf 1892515))) (node (node (lf 118207768879251) (lf 3440993) (lf 936856480001851424) (lf 118207768879251)) (node (lf 64324987412517) (lf 783712100156669968) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854107422429315212) (lf 7822230229749414133804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 675614716802023432) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 10000343173) (lf 16577896681) (lf 8707800028486463782924) (lf 10000343173)) (node (lf 86441664369572614550798358) (lf 878307490654584856) (lf 1062963873080770640) (lf 86441664369572614550798358)) (node (lf 516147) (lf 8264843990133075312664) (lf 516147) (lf 516147)) (node (lf 103367511432038939215151174) (lf 7822320312737077985344) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 24740152582149) (lf 3277077) (lf 8707800029585975410702) (lf 24740152582149)) (node (lf 15503581351) (lf 1135014319085289502) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305118384) (lf 9297870667660967264284) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101304989) (lf 747682760227078164) (lf 15101304989) (lf 15101304989))) (node (node (lf 14161436819) (lf 3506497) (lf 828759098526203926) (lf 14161436819)) (node (lf 130303739076749) (lf 1135012667535654947) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 7895990176750040891422) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 1044942876092203076) (lf 7852564517) (lf 7852564517))) (node (node (lf 1253401) (lf 3539315) (lf 1107999865461932064) (lf 1253401)) (node (lf 134702322458773) (lf 954849988058529808) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223437) (lf 8265060173910305767468) (lf 6510223437) (lf 6510223437)) (node (lf 9298226494919463764140) (lf 1062946278210371592) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 2617368583) (lf 139104664527069) (lf 6789077437138304417806) (lf 2617368583)) (node (lf 53328528793625) (lf 711654507528044572) (lf 8707908139066776682552) (lf 53328528793625)) (node (lf 1400987) (lf 7822194189957278826520) (lf 1400987) (lf 1400987)) (node (lf 9076798001593970114710) (lf 9298167929425630068808) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 918820095354028164) (lf 3473695) (lf 8559964871516177481748) (lf 918820095354028164)) (node (lf 15637733513) (lf 1135001675037114412) (lf 15637733513) (lf 15637733513)) (node (lf 97926681079912863791333380) (lf 8264925057125391384604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321375) (lf 91269867290656) (lf 15101321375) (lf 15101321375))) (node (node (lf 117108525670547) (lf 3490125) (lf 747687700647411744) (lf 117108525670547)) (node (lf 97318524510351) (lf 1135019269370642508) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 9297978755151535980574) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 129752774836312) (lf 7047274567) (lf 7047274567))) (node (node (lf 48932092846101) (lf 3539325) (lf 1098975077108449316) (lf 48932092846101)) (node (lf 93696104730989123407855638) (lf 918829986595848208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 8264961095818015064110) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315726417) (lf 5534662810227242549260) (lf 7315726417) (lf 7315726417))))) (node (node (node (node (lf 548871) (lf 16443662517) (lf 1107962482066194444) (lf 548871)) (node (lf 237595) (lf 109964249595920) (lf 96768164036646) (lf 237595)) (node (lf 35737953558553) (lf 900825483422728208) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972254741) (lf 9297978767246163886132) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 9739988966106397196292) (lf 3195139) (lf 1107963581577822222) (lf 9739988966106397196292)) (node (lf 1368227) (lf 1008913529384468508) (lf 1098987168514900038) (lf 1368227)) (node (lf 12684992669) (lf 9297978751853001097240) (lf 12684992669) (lf 12684992669)) (node (lf 680011) (lf 85221278679048) (lf 680011) (lf 680011))) (node (node (lf 95668115988618) (lf 3440943) (lf 1098975076034707476) (lf 95668115988618)) (node (lf 3154468875) (lf 1008905283517022260) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575462789314) (lf 8265042150715703230492) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 827459) (lf 828753601303609382) (lf 827459) (lf 827459))) (node (node (lf 30238650343447) (lf 3277145) (lf 114361021104160) (lf 30238650343447)) (node (lf 3691405331) (lf 783709901133381648) (lf 3691405331) (lf 3691405331)) (node (lf 130306155323589) (lf 9298167906335885885470) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241481) (lf 5534689829625983565832) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 7158066364012550996100) (lf 2023667) (lf 8560117989505461846028) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 878287699444989976) (lf 1107986675215024184) (lf 103914386137229)) (node (lf 12953526453) (lf 1008923970718318608) (lf 12953526453) (lf 12953526453)) (node (lf 990909030104334484) (lf 7896071254737473241142) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 5033517067) (lf 3358987) (lf 8560117990604973473806) (lf 5033517067)) (node (lf 125906229502117) (lf 900827138461597726) (lf 9076861061328427384936) (lf 125906229502117)) (node (lf 12819292319) (lf 9298122867041077215256) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 85221680873486) (lf 6510321741) (lf 6510321741))) (node (node (lf 10035389081661512728588) (lf 3309881) (lf 738672804677025814) (lf 10035389081661512728588)) (node (lf 11068532865973856059404) (lf 918839888039215168) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852101) (lf 7379472335485979164702) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 134152231018612) (lf 1990851) (lf 1990851))) (node (node (lf 100615582834823) (lf 3539297) (lf 1098986069003108384) (lf 100615582834823)) (node (lf 64325255864357) (lf 918820090991050768) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436399631) (lf 7527091331768779194412) (lf 5436399631) (lf 5436399631)) (node (lf 68726792233005) (lf 9002686722688942260232) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 11074117765) (lf 16510779624) (lf 1098955282677694476) (lf 11074117765)) (node (lf 122606218043535) (lf 954852741401444376) (lf 129754184122456) (lf 122606218043535)) (node (lf 417835) (lf 6641539518842936737816) (lf 417835) (lf 417835)) (node (lf 103367511432038389123694614) (lf 7822338327135587500096) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 42334217805837) (lf 3408153) (lf 1062927584633487374) (lf 42334217805837)) (node (lf 100617059360903) (lf 900814494413422636) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115490054320) (lf 7084324429206577840156) (lf 106115490054320) (lf 106115490054320)) (node (lf 16980353229) (lf 85222217744406) (lf 16980353229) (lf 16980353229))) (node (node (lf 46731190509587) (lf 3260741) (lf 1071953478404653078) (lf 46731190509587)) (node (lf 8707709976289488486540) (lf 954873085252239432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035269) (lf 7084360459103108497438) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 108857557303323) (lf 15638241477) (lf 15638241477))) (node (node (lf 48929945346069) (lf 3277175) (lf 1108013059601661984) (lf 48929945346069)) (node (lf 9002839869819446395028) (lf 783720896249823248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 663625) (lf 8265105209906579554348) (lf 663625) (lf 663625)) (node (lf 909359) (lf 7305793433487435923464) (lf 909359) (lf 909359)))) (node (node (node (lf 4765048839) (lf 139104060407996) (lf 675618015336906766) (lf 4765048839)) (node (lf 18143888220177) (lf 810733699330375708) (lf 8560181070686570725444) (lf 18143888220177)) (node (lf 4362575917) (lf 6641611576436974796824) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348809) (lf 9298122895628379537484) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 918828892453707908) (lf 3178789) (lf 96766955618324) (lf 918828892453707908)) (node (lf 12416491657) (lf 864786790463569966) (lf 12416491657) (lf 12416491657)) (node (lf 125907840344261) (lf 7527082315773431414812) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 101158828113947) (lf 1843297) (lf 1843297))) (node (node (lf 117108525703317) (lf 3457359) (lf 90165859352608) (lf 117108525703317)) (node (lf 105015240155279) (lf 1008922871206674499) (lf 105015240155279) (lf 105015240155279)) (node (lf 42336231399437) (lf 7896071241543333707806) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798631) (lf 1062977065811017832) (lf 7986798631) (lf 7986798631))) (node (node (lf 48932092846089) (lf 89620398407696) (lf 882795692824231972) (lf 48932092846089)) (node (lf 101717107957911) (lf 1135002771930857488) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329734856) (lf 7896071250339426730030) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913395) (lf 639588118806249484) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1204357) (lf 16443547861) (lf 792724803277864972) (lf 1204357)) (node (lf 1286299) (lf 116553870237712) (lf 891803991590617126) (lf 1286299)) (node (lf 1405158271937314840) (lf 1008911876090232848) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 102762089264516544363790356) (lf 8265006135112823734324) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 9740205143287027277830) (lf 3326211) (lf 738668410120208398) (lf 9740205143287027277830)) (node (lf 29140078338053) (lf 774708756708950046) (lf 9076861042636729712710) (lf 29140078338053)) (node (lf 1564735) (lf 8265006119719660945432) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 1107970729612066824) (lf 1810643) (lf 1810643))) (node (node (lf 18143082831885) (lf 3391797) (lf 9076626827968315326484) (lf 18143082831885)) (node (lf 15772000427) (lf 1135006070465912884) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 8265060165114212745244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 106994141370981130044981282) (lf 1071947981182058534) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 47832446984211) (lf 3391835) (lf 130853695766560) (lf 47832446984211)) (node (lf 16308936883) (lf 900803493189845008) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 7379481350381815316524) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 666607517547266056) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 2483101701) (lf 2023639) (lf 8560172032700990390284) (lf 2483101701)) (node (lf 990878240020267148) (lf 774708756306296856) (lf 1044942877501489220) (lf 990878240020267148)) (node (lf 12953526425) (lf 6346382606463792283672) (lf 12953526425) (lf 12953526425)) (node (lf 1098999269653250196) (lf 7822338321638029361206) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 13624254603) (lf 3408145) (lf 7674728318260832927758) (lf 13624254603)) (node (lf 56628540203047) (lf 954870333990141982) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564831) (lf 6641539521041959993372) (lf 1564831) (lf 1564831)) (node (lf 8389369941) (lf 936826793187565582) (lf 8389369941) (lf 8389369941))) (node (node (lf 1543675923) (lf 3473723) (lf 891795194289324054) (lf 1543675923)) (node (lf 95119232770189) (lf 954868679756505152) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 8264916051025648255006) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726437) (lf 1044936279022436408) (lf 7315726437) (lf 7315726437))) (node (node (lf 118208171532423) (lf 3211625) (lf 1044943972181000224) (lf 118208171532423)) (node (lf 93091568025196665124454420) (lf 1134992876326060048) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7449665551) (lf 7527136367765052981292) (lf 7449665551) (lf 7449665551)) (node (lf 139104127590605) (lf 936823494652723208) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 13221798021) (lf 16510681272) (lf 5534689832924518449166) (lf 13221798021)) (node (lf 999903581552459918) (lf 963853888912908312) (lf 7305793459875714990136) (lf 999903581552459918)) (node (lf 1548467) (lf 7526983234382605828120) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 7896161332227578953792) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 95118293049483) (lf 3391773) (lf 9003074035555431710734) (lf 95118293049483)) (node (lf 12416508069) (lf 954857689941966892) (lf 12416508069) (lf 12416508069)) (node (lf 680003) (lf 7895981168451274506268) (lf 680003) (lf 680003)) (node (lf 6510338135) (lf 828747553654112278) (lf 6510338135) (lf 6510338135))) (node (node (lf 29139004465157) (lf 3211591) (lf 8560172038198548529174) (lf 29139004465157)) (node (lf 25841409253391) (lf 1135017070347386952) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249747652) (lf 7896017198347805163550) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676901) (lf 1071965573368102982) (lf 15906676901) (lf 15906676901))) (node (node (lf 31337759301641) (lf 3187075) (lf 1108019656671526944) (lf 31337759301641)) (node (lf 31339772796967) (lf 918828887084204048) (lf 31339772796967) (lf 31339772796967)) (node (lf 663569) (lf 7527082325669036064814) (lf 663569) (lf 663569)) (node (lf 131407344877742) (lf 7674737322161552801800) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 13355786375) (lf 16510730462) (lf 9076473702282449567758) (lf 13355786375)) (node (lf 53328528777233) (lf 864776894858919964) (lf 8560226106682844512324) (lf 53328528777233)) (node (lf 4094074909) (lf 9297942723055982067736) (lf 4094074909) (lf 4094074909)) (node (lf 48933972287513) (lf 9298167937122211463254) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 25839664226311) (lf 3326245) (lf 1062930883167911956) (lf 25839664226311)) (node (lf 15637881009) (lf 1135002774548742190) (lf 15637881009) (lf 15637881009)) (node (lf 125908377247941) (lf 7084369465202851627036) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332287299617) (lf 5905842203) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 117108525670533) (lf 3391829) (lf 828753594659684384) (lf 117108525670533)) (node (lf 131403384938639) (lf 1008923970718318659) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 7896107270340352737310) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 1108015258624950299) (lf 15638257863) (lf 15638257863))) (node (node (lf 84628054252200188107210760) (lf 85766403489808) (lf 8560181053094384680996) (lf 84628054252200188107210760)) (node (lf 101717107859607) (lf 918833285130780688) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151123) (lf 9298059828740921819182) (lf 5839151123) (lf 5839151123)) (node (lf 16443662515) (lf 8707529812508821061644) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1204359) (lf 139104664330421) (lf 882802293383659532) (lf 1204359)) (node (lf 1286173) (lf 123156241842192) (lf 9076861025044543668262) (lf 1286173)) (node (lf 12953526455) (lf 1135017065582231568) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400518164) (lf 8265060178308352278580) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 13490004103) (lf 3514795) (lf 828759097989333006) (lf 13490004103)) (node (lf 10773348923200854310916) (lf 810734798842003486) (lf 1098992666073038928) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 7822338305145354944536) (lf 4228309039) (lf 4228309039)) (node (lf 1827019) (lf 85221546655756) (lf 1827019) (lf 1827019))) (node (node (lf 44532435656719) (lf 3408183) (lf 8560181044298291658772) (lf 44532435656719)) (node (lf 1417261) (lf 954863182198366262) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 9298113862040845713436) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 108863463579718) (lf 1876131) (lf 1876131))) (node (node (lf 84023517546404981246148614) (lf 3539291) (lf 936849882931986464) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 1008889885857349648) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 9297942734051098345516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469458493610) (lf 792716006916276232) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 2483200005) (lf 16577650871) (lf 8560181039900245147660) (lf 2483200005)) (node (lf 1302559) (lf 819738699561877528) (lf 1062958375522631750) (lf 1302559)) (node (lf 516157) (lf 7379400274593406222360) (lf 516157) (lf 516157)) (node (lf 48934106488855) (lf 7896161326730020814902) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1155085) (lf 3358995) (lf 891790797451083790) (lf 1155085)) (node (lf 10847144912192639614982) (lf 1008893184392585246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362543137) (lf 7526983236581629083676) (lf 4362543137) (lf 4362543137)) (node (lf 8389369885) (lf 1062934733740933134) (lf 8389369885) (lf 8389369885))) (node (node (lf 12013707411) (lf 3375425) (lf 1107967979624333334) (lf 12013707411)) (node (lf 103915728511117) (lf 1008911876090232867) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 7084333437505344225310) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 891820488761327684) (lf 7852630117) (lf 7852630117))) (node (node (lf 7896026205551489900690) (lf 3285391) (lf 114355115524128) (lf 7896026205551489900690)) (node (lf 101716973625493) (lf 819741997224149008) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407054862) (lf 9298023798844391161900) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1135037413930598604) (lf 7674584199774221926408) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 1543577607) (lf 1007723) (lf 675618011578810382) (lf 1543577607)) (node (lf 35736342749213) (lf 1134996726496591896) (lf 936849883469054008) (lf 35736342749213)) (node (lf 1564843) (lf 9297870665461944008728) (lf 1564843) (lf 1564843)) (node (lf 999917328870719638) (lf 9298122889031309770816) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 112710479093893) (lf 3522845) (lf 6124994653782087483412) (lf 112710479093893)) (node (lf 11879637129) (lf 1008900885470511148) (lf 11879637129) (lf 11879637129)) (node (lf 1728707) (lf 7084333436405832597532) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 1044920335768289302) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321931657363) (lf 3375437) (lf 8781587010278994346006) (lf 86321931657363)) (node (lf 11142328850567594852390) (lf 1008918473160097859) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044949476249731208) (lf 7527091324072197799966) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9003074085041038983332) (lf 1071971070926241872) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 31338296188949) (lf 3416479) (lf 828759099465728036) (lf 31338296188949)) (node (lf 65424767508503) (lf 1135001672419213328) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436448785) (lf 9297969756748374245422) (lf 5436448785) (lf 5436448785)) (node (lf 909417) (lf 8560226073697495678984) (lf 909417) (lf 909417)))) (node (node (node (lf 11208417415) (lf 135255903944894) (lf 828740400520101902) (lf 11208417415)) (node (lf 53330676293657) (lf 918820090991370268) (lf 9076861041537218084932) (lf 53330676293657)) (node (lf 8389107741) (lf 7896017195049270280216) (lf 8389107741) (lf 8389107741)) (node (lf 12691792317210304249880) (lf 698136016694919176) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 25840603750411) (lf 3309863) (lf 7305649324896429572116) (lf 25840603750411)) (node (lf 1044936280432230564) (lf 864790088998453300) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412634141899923931268) (lf 8264961085922410414108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958095056) (lf 135248185573408) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 91265370996768) (lf 7822122132367603810436)) (node (lf 8781505959233624260750) (lf 1135024766928781398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 7896125284738862252062) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 792710509358055432) (lf 16040911015) (lf 16040911015))) (node (node (lf 101715094446217) (lf 107212987154448) (lf 8707800041680603316260) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 1135006070465789968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 8265096203806836424750) (lf 16309215443) (lf 16309215443)) (node (lf 1108019665060905138) (lf 8707538819708075819020) (lf 1108019665060905138) (lf 1108019665060905138)))))) (node (node (node (node (node (lf 548869) (lf 13724936101522781798484) (lf 1044912086343483404) (lf 548869)) (node (lf 101165338640520) (lf 105564055535632) (lf 8781695104366632828964) (lf 101165338640520)) (node (lf 1515577) (lf 963870381587218448) (lf 1515577) (lf 1515577)) (node (lf 64327135158293) (lf 7822239241346715402292) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 40133315338247) (lf 211114554818624) (lf 1044913185855111182) (lf 40133315338247)) (node (lf 303139) (lf 963877533110681628) (lf 1044943972181147718) (lf 303139)) (node (lf 12685058221) (lf 7527091320773662916632) (lf 12685058221) (lf 12685058221)) (node (lf 761883) (lf 882790748243132424) (lf 761883) (lf 761883))) (node (node (lf 783713206178758790) (lf 3506477) (lf 828759098391986196) (lf 783713206178758790)) (node (lf 1400875) (lf 954870335466537012) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 7896071240443822080028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101296848) (lf 936838892849070116) (lf 15101296848) (lf 15101296848))) (node (node (lf 1237015) (lf 3539287) (lf 101166881374240) (lf 1237015)) (node (lf 105564995961004) (lf 702645106632753168) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886871749) (lf 9298113863140357341214) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621353597059760200) (lf 639585919782993928) (lf 1621353597059760200) (lf 1621353597059760200)))) (node (node (node (lf 1597579) (lf 1684411689229533238) (lf 1062946278478807052) (lf 1597579)) (node (lf 85837127663781805736280084) (lf 138551552344080) (lf 1044936280431722552) (lf 85837127663781805736280084)) (node (lf 12416639129) (lf 963886874261880848) (lf 12416639129) (lf 12416639129)) (node (lf 121510330671253) (lf 9298122882434240004148) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 900803497552822404) (lf 3260681) (lf 1071953477867782158) (lf 900803497552822404)) (node (lf 12148056197) (lf 864777994370547742) (lf 9003074071839315427408) (lf 12148056197)) (node (lf 12953575583) (lf 8265096191712208519192) (lf 12953575583) (lf 12953575583)) (node (lf 999920077649821850) (lf 1044920335097200652) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 10035172900632860393480) (lf 3178809) (lf 8707908119275567382548) (lf 10035172900632860393480)) (node (lf 11068316684945203691532) (lf 1135007169977540662) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745223) (lf 6641602572536254922782) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 129754184122395) (lf 1990891) (lf 1990891))) (node (node (lf 87421443301511) (lf 3473761) (lf 107758045659168) (lf 87421443301511)) (node (lf 64324987412501) (lf 810733698323546128) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898083468) (lf 8264952087519248678956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 8559964864919107715080) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 11074084997) (lf 16577896633) (lf 9002947933666353479692) (lf 11074084997)) (node (lf 86441664369572614550798350) (lf 900809545872900120) (lf 1098992670099800144) (lf 86441664369572614550798350)) (node (lf 516139) (lf 9297861658262689251352) (lf 516139) (lf 516139)) (node (lf 103366625961301253300994070) (lf 7896107289032050409536) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 24740957921293) (lf 3162391) (lf 8781587005880947834894) (lf 24740957921293)) (node (lf 12282290311) (lf 864785697394393132) (lf 12282290311) (lf 12282290311)) (node (lf 106115624304824) (lf 6420241642551826022428) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832804045) (lf 96767426330644) (lf 14832804045) (lf 14832804045))) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 96767090294806) (lf 7748434236364146507923)) (node (lf 6936768500368374268044) (lf 1135012670153392192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 8264925058224903012382) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 1062957274601717828) (lf 6778560549) (lf 6778560549))) (node (node (lf 18143619768341) (lf 3195253) (lf 129749620555808) (lf 18143619768341)) (node (lf 6936804533563976614036) (lf 963857187447488528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 663629) (lf 9298077842039919706156) (lf 663629) (lf 663629)) (node (lf 1135037413527748780) (lf 7305739390291907379208) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 4764852231) (lf 139104597410012) (lf 7231799294908138962958) (lf 4764852231)) (node (lf 35736342749201) (lf 878288799225069596) (lf 9076861034940148318264) (lf 35736342749201)) (node (lf 855787295240175770) (lf 7895981166252251250712) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 53332287348821) (lf 8265096220299510841420) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 918828891447050372) (lf 3490079) (lf 8707538824106122330132) (lf 918828891447050372)) (node (lf 12416589989) (lf 1135001672419401772) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115941660810297348) (lf 9297942725255005323292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827031) (lf 11811422235) (lf 1827031) (lf 1827031))) (node (node (lf 117110136283283) (lf 3539277) (lf 96768029392928) (lf 117110136283283)) (node (lf 131403519221931) (lf 963886874261880899) (lf 131403519221931) (lf 131403519221931)) (node (lf 1053954476615417994) (lf 7379562407478526738462) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274535) (lf 130852286480472) (lf 7047274535) (lf 7047274535))) (node (node (lf 31338296188937) (lf 3383707) (lf 7674674287159932289060) (lf 31338296188937)) (node (lf 93696104703966975552176150) (lf 954858784151683088) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027423944) (lf 9297978763947629002798) (lf 14027423944) (lf 14027423944)) (node (lf 893009) (lf 639588115048153100) (lf 893009) (lf 893009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980549861) (lf 7305649320498383061004) (lf 77978150488493595035746308)) (node (lf 253979) (lf 112161125400592) (lf 1062946280223637542) (lf 253979)) (node (lf 35737953542169) (lf 918839882200645648) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327403610133) (lf 7527136372163099492404) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 792723703900438542) (lf 79791760533807327459983364)) (node (lf 1400995) (lf 1134996726765027356) (lf 1107994367903858758) (lf 1400995)) (node (lf 16980091053) (lf 7527136356769936703512) (lf 16980091053) (lf 16980091053)) (node (lf 1007699) (lf 1044920334828765192) (lf 1007699) (lf 1007699))) (node (node (lf 95668115988614) (lf 3457327) (lf 7674674278363839266836) (lf 95668115988614)) (node (lf 7181033515) (lf 1008905279020490804) (lf 7181033515) (lf 7181033515)) (node (lf 963880284776317062) (lf 9298059818845317169180) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827427) (lf 891803996086911014) (lf 827427) (lf 827427))) (node (node (lf 47830836387863) (lf 3293529) (lf 11811880992) (lf 47830836387863)) (node (lf 7717969971) (lf 810731499300257808) (lf 7717969971) (lf 7717969971)) (node (lf 114912724033677) (lf 6641611587432091074604) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908965) (lf 666607513789169672) (lf 1908965) (lf 1908965)))) (node (node (node (lf 1089541) (lf 16577880279) (lf 8707691942095406694412) (lf 1089541)) (node (lf 121508719730837) (lf 734173610880778264) (lf 891820490170613828) (lf 121508719730837)) (node (lf 12416622745) (lf 1135024762163740688) (lf 12416622745) (lf 12416622745)) (node (lf 1098999269653364884) (lf 8265006136212335362102) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 80396297311661228071944203) (lf 3195149) (lf 8707691943194918322190) (lf 80396297311661228071944203)) (node (lf 8412526040113556504708) (lf 918821190502998046) (lf 9076870070726705397868) (lf 8412526040113556504708)) (node (lf 1564855) (lf 9298167903037351002136) (lf 1564855) (lf 1564855)) (node (lf 8389402717) (lf 96767426281486) (lf 8389402717) (lf 8389402717))) (node (node (lf 10035389081661512728584) (lf 3359035) (lf 747680004065984534) (lf 10035389081661512728584)) (node (lf 11068532865973856010252) (lf 918839882200670272) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874309) (lf 7527046288075924013086) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 135251742646390) (lf 1990819) (lf 1990819))) (node (node (lf 118207768879239) (lf 3162467) (lf 1107993268392067104) (lf 118207768879239)) (node (lf 64325255864341) (lf 954848888546885648) (lf 64325255864341) (lf 64325255864341)) (node (lf 6376005647) (lf 7822239236948668891180) (lf 6376005647) (lf 6376005647)) (node (lf 139104127639757) (lf 9076473698983914684424) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 13221601413) (lf 135256306679992) (lf 8707908114877520871436) (lf 13221601413)) (node (lf 855771350710796430) (lf 954846689523949592) (lf 134152230699096) (lf 855771350710796430)) (node (lf 1007659) (lf 6715326495137909162008) (lf 1007659) (lf 1007659)) (node (lf 135804116164807) (lf 7896125303430559924288) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 80999653353768227677749252) (lf 3424537) (lf 1071934784022446094) (lf 80999653353768227677749252)) (node (lf 127005875364007) (lf 900827139401121836) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 7379472334386467536924) (lf 565315) (lf 565315)) (node (lf 14832738461) (lf 738675561106538518) (lf 14832738461) (lf 14832738461))) (node (node (lf 29139004497941) (lf 3293509) (lf 7674674279463350894614) (lf 29139004497941)) (node (lf 8707709974640019669132) (lf 963880284506996808) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 7379508364282998194206) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 108862053744710) (lf 15638241445) (lf 15638241445))) (node (node (lf 18143619768329) (lf 3309943) (lf 1071986461069115424) (lf 18143619768329)) (node (lf 9002857884217955877012) (lf 810742494416699408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436416017) (lf 9298122878036193493036) (lf 5436416017) (lf 5436416017)) (node (lf 7449960495) (lf 7674728314962298044424) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 9597689991) (lf 1139544861982818492) (lf 8559964868217642598414) (lf 9597689991)) (node (lf 35736342732825) (lf 819744752848519196) (lf 8707755023276515573828) (lf 35736342732825)) (node (lf 4362575901) (lf 7084333434206809341976) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348761) (lf 9298167931624653324364) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 1171471) (lf 3195173) (lf 828743699054985236) (lf 1171471)) (node (lf 15637880997) (lf 878307492130979886) (lf 15637880997) (lf 15637880997)) (node (lf 112713432342661) (lf 7896017197248293535772) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321753) (lf 101163324604448) (lf 6510321753) (lf 6510321753))) (node (node (lf 99516071190661) (lf 3490127) (lf 1044925280483049504) (lf 99516071190661)) (node (lf 131403519221903) (lf 1008922877850550356) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162629) (lf 8265006123018195828766) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 1108013062084804712) (lf 6912794663) (lf 6912794663))) (node (node (lf 84626873552489231146975240) (lf 83567380201488) (lf 8560172045895129923620) (lf 84626873552489231146975240)) (node (lf 135802102669491) (lf 819754091852234768) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728595) (lf 8265006131814288850990) (lf 1728595) (lf 1728595)) (node (lf 111830139851395719213236274) (lf 8707502790911056789516) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1335429) (lf 16443547829) (lf 7674593209172499939340) (lf 1335429)) (node (lf 1302683) (lf 116561319460880) (lf 8560181054193896308774) (lf 1302683)) (node (lf 12416639157) (lf 1135012667535654928) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400632852) (lf 9298023803242437673012) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 9740205143287027277828) (lf 3350935) (lf 8560027918612425900046) (lf 9740205143287027277828)) (node (lf 55528894341157) (lf 783715955963707422) (lf 1044949469739286608) (lf 55528894341157)) (node (lf 4362592311) (lf 9298023787849274884120) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 698136016963354636) (lf 1810635) (lf 1810635))) (node (node (lf 44531361898509) (lf 3424565) (lf 7305793440084505690132) (lf 44531361898509)) (node (lf 11745452171) (lf 864791194952532022) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 9298077833243826683932) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 1107976778201088038) (lf 1892581) (lf 1892581))) (node (node (lf 47832447049751) (lf 3440987) (lf 134152230699040) (lf 47832447049751)) (node (lf 12282388627) (lf 918817891967762448) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 7527055302971760164908) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 675614713043927048) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 4630585349) (lf 2023607) (lf 8707745985290935238668) (lf 4630585349)) (node (lf 990895282651873428) (lf 783715955561054232) (lf 936857585956028486) (lf 990895282651873428)) (node (lf 1581241) (lf 6641530511643681980440) (lf 1581241) (lf 1581241)) (node (lf 1761367) (lf 7896125297933001785398) (lf 1761367) (lf 1761367))) (node (node (lf 11476787339) (lf 3457297) (lf 882783598196326414) (lf 11476787339)) (node (lf 10846928735012479320070) (lf 963857187447791646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581121) (lf 6715326497336932417564) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 936833944174329870) (lf 6241820701) (lf 6241820701))) (node (node (lf 5570207763) (lf 3506491) (lf 936831191234117654) (lf 5570207763)) (node (lf 103915728511141) (lf 954870336271843392) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 9297933719155262193694) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 1062950677531951160) (lf 7852597349) (lf 7852597349))) (node (node (lf 118209782210711) (lf 3260777) (lf 1062958370958917664) (lf 118209782210711)) (node (lf 101716973740197) (lf 774706000279355408) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879407054918) (lf 7822284272944942678060) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104127590573) (lf 74772696530952) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 7231862348606289805445) (lf 16376463544) (lf 6051198666989325418510) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 963877532842246168) (lf 8560172056890246201400) (lf 8191210140077751713934)) (node (lf 1548459) (lf 7822131139562495524888) (lf 1548459) (lf 1548459)) (node (lf 122609976533143) (lf 8265096213702441074752) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 112710479093899) (lf 3440925) (lf 9076861011850404134926) (lf 112710479093899)) (node (lf 11208532105) (lf 963864884029186092) (lf 11208532105) (lf 11208532105)) (node (lf 1614019) (lf 8264916049926136627228) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 828744803063103510) (lf 794719) (lf 794719))) (node (node (lf 46732801187861) (lf 3260743) (lf 891795195497594902) (lf 46732801187861)) (node (lf 34637770711055) (lf 954875282128011340) (lf 34637770711055) (lf 34637770711055)) (node (lf 936859236700815496) (lf 8264952079822667284510) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443547845) (lf 1107994370387132486) (lf 16443547845) (lf 16443547845))) (node (node (lf 48929945346057) (lf 3219847) (lf 7305658340891777351716) (lf 48929945346057)) (node (lf 34638441930791) (lf 954857684640038928) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535388905489) (lf 7822230230848925761582) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449976937) (lf 891787498916200456) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 10134610055) (lf 16510730430) (lf 738668406630514702) (lf 10134610055)) (node (lf 53330676293661) (lf 878307490923020316) (lf 1044942872669519940) (lf 53330676293661)) (node (lf 8389107765) (lf 7084360455804573614104) (lf 8389107765) (lf 8389107765)) (node (lf 53332287234073) (lf 11812429947) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 25840603766799) (lf 3162407) (lf 1098959680723746836) (lf 25840603766799)) (node (lf 15637815433) (lf 1135002771931029550) (lf 15637815433) (lf 15637815433)) (node (lf 117111747289221) (lf 7527091322972686172188) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510288929) (lf 129752774836256) (lf 6510288929) (lf 6510288929))) (node (node (lf 117110136348821) (lf 3424597) (lf 882796790993436704) (lf 117110136348821)) (node (lf 7010555477762724118670) (lf 1008923977362178134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 8265042151815214858270) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 1108015261108060268) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122774184073) (lf 107212852920336) (lf 8707755005684329529380) (lf 84122774184073)) (node (lf 135802102669463) (lf 954862082686615568) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 7896125293534955274286) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 792716007184711692) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1335431) (lf 9298262528114529304756) (lf 891809492638416908) (lf 1335431)) (node (lf 18143888187405) (lf 123151745310736) (lf 882806693846089784) (lf 18143888187405)) (node (lf 106115288719513) (lf 954875276826345488) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470319301) (lf 9298077846437966217268) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 10268778629) (lf 3547567) (lf 936845489046421518) (lf 10268778629)) (node (lf 10773348927598900822020) (lf 878300893987373086) (lf 8707908152260916215888) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 7896125281440327368728) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 96767426265100) (lf 1826971) (lf 1826971))) (node (node (lf 18143082815497) (lf 3424567) (lf 8560226080294565445652) (lf 18143082815497)) (node (lf 24741897609229) (lf 963877534855512118) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 8265105201110486532124) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 114361021718608) (lf 1925351) (lf 1925351))) (node (node (lf 84023517546408279848181766) (lf 3318163) (lf 101160975794208) (lf 84023517546408279848181766)) (node (lf 31339638579237) (lf 1134990677302771728) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117504253868195217548) (lf 6715425585324827770924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 6789077433839769534472) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4630683653) (lf 16577880279) (lf 8707754992490189996044) (lf 4630683653)) (node (lf 18144022421519) (lf 878301993096364056) (lf 1071965574777389126) (lf 18144022421519)) (node (lf 499763) (lf 7526974227183351070744) (lf 499763) (lf 499763)) (node (lf 65426915254295) (lf 9298122883533751631926) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 24740152582155) (lf 3424531) (lf 9076689875064563744782) (lf 24740152582155)) (node (lf 88859811120685952352403462) (lf 1008913529518686238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568160) (lf 7822131141761518780444) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101305045) (lf 1071941932995690510) (lf 15101305045) (lf 15101305045))) (node (node (lf 14161191059) (lf 3408193) (lf 7305649325995941199894) (lf 14161191059)) (node (lf 130304812916909) (lf 1008911880586788928) (lf 130304812916909) (lf 130304812916909)) (node (lf 57730333745161) (lf 7379481342685233922078) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 936856485035114564) (lf 7315693637) (lf 7315693637))) (node (node (lf 7896026202252887867526) (lf 3457393) (lf 1044949469739221024) (lf 7896026202252887867526)) (node (lf 134702591025301) (lf 864777994168942608) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322920488879407022094) (lf 8265042159511796252716) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1135037413930598572) (lf 792724803009429512) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 2617319431) (lf 2072701) (lf 6051207674188580175886) (lf 2617319431)) (node (lf 53328528793629) (lf 1134990677303123992) (lf 8560226100085774745656) (lf 53328528793629)) (node (lf 1564827) (lf 6641602569237720039448) (lf 1564827) (lf 1564827)) (node (lf 1108007568553951382) (lf 9298167925027583557696) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 112711552835717) (lf 3359007) (lf 792716007721582612) (lf 112711552835717)) (node (lf 15637815463) (lf 1008900880973979692) (lf 15637815463) (lf 15637815463)) (node (lf 1613893) (lf 7527055294175667142684) (lf 1613893) (lf 1613893)) (node (lf 778271) (lf 1062934734277804054) (lf 778271) (lf 778271))) (node (node (lf 99516071190675) (lf 3391821) (lf 1044917583902081046) (lf 99516071190675)) (node (lf 11142328842320922066958) (lf 1008918479804039244) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1663051) (lf 7822239229252087496734) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1098992668690514000) (lf 1892455) (lf 1892455))) (node (node (lf 48930482233365) (lf 3441021) (lf 891809494249029668) (lf 48930482233365)) (node (lf 30239992635415) (lf 810743593928343568) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223433) (lf 7084369475098456277038) (lf 6510223433) (lf 6510223433)) (node (lf 7449944145) (lf 9002947931467330224136) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 13355901063) (lf 1024097) (lf 882783596853854222) (lf 13355901063)) (node (lf 53330676293649) (lf 918841536836894748) (lf 936857580050448454) (lf 53330676293649)) (node (lf 12953559221) (lf 8264952076524132401176) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 698140414741495816) (lf 778333) (lf 778333))) (node (node (lf 3154370575) (lf 3326247) (lf 7674584206371291693076) (lf 3154370575)) (node (lf 1044931881714614408) (lf 878307492533633076) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670170696942895236) (lf 9297978754052024352796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709958095056) (lf 747687708499165220) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7822230220957885309074) (lf 3408215) (lf 1044926379994693664) (lf 7822230220957885309074)) (node (lf 11879702701) (lf 1135030259721961507) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947084) (lf 8265060166213724373022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 8707493781512778776584) (lf 16577781959) (lf 16577781959))) (node (node (lf 828746454143238280) (lf 94562496643088) (lf 8781587017975575740452) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 864791188308672528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 9298113871936450363438) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 738667307118886924) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 155655) (lf 16980549875) (lf 1062926485121400844) (lf 155655)) (node (lf 101165338624136) (lf 105557613084688) (lf 9076861023945032040484) (lf 101165338624136)) (node (lf 35737953558581) (lf 1008906378532012048) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133264076869) (lf 7896026217641687826484) (lf 51133264076869) (lf 51133264076869))) (node (node (lf 13745036271621) (lf 3162371) (lf 1062927584633028622) (lf 13745036271621)) (node (lf 319523) (lf 1008895937198424092) (lf 1062958370959065158) (lf 319523)) (node (lf 12685058205) (lf 7896026202248525037592) (lf 12685058205) (lf 12685058205)) (node (lf 778315) (lf 891797947497889800) (lf 778315) (lf 778315))) (node (node (lf 86871016292486) (lf 3359023) (lf 936845489449074708) (lf 86871016292486)) (node (lf 3154485291) (lf 963869282075697204) (lf 3154485291) (lf 3154485291)) (node (lf 118210990497927) (lf 8265006121918684200988) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 1062939682415673380) (lf 843877) (lf 843877))) (node (node (lf 17044108140563) (lf 3178841) (lf 107763951239200) (lf 17044108140563)) (node (lf 1466419) (lf 711652306021711888) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 8265105202209998159902) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257865) (lf 8707502788712033533960) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 1335443) (lf 13798700558169410289718) (lf 1098975075497836556) (lf 1335443)) (node (lf 85837127663781805736280076) (lf 734172511369134104) (lf 1062950678941237304) (lf 85837127663781805736280076)) (node (lf 12953526453) (lf 1008922871206674448) (lf 12953526453) (lf 12953526453)) (node (lf 134704470204565) (lf 9298167918430513791028) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1138699) (lf 3293449) (lf 7674674275065304383502) (lf 1138699)) (node (lf 15369412773) (lf 878307491057238046) (lf 9076861048134287851600) (lf 15369412773)) (node (lf 1581247) (lf 9298113859841822457880) (lf 1581247) (lf 1581247)) (node (lf 1810525) (lf 1062934733606715404) (lf 1810525) (lf 1810525))) (node (node (lf 82209907356971112272592904) (lf 3211577) (lf 9003074038853966594068) (lf 82209907356971112272592904)) (node (lf 11068532865973856059428) (lf 900825483422752832) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166964745) (lf 6715389548831227346974) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 129754184507500) (lf 1925315) (lf 1925315))) (node (node (lf 100615985504407) (lf 3490145) (lf 1044942872669356064) (lf 100615985504407)) (node (lf 33538930286629) (lf 864776894657298448) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449747531) (lf 9297969755648862617644) (lf 7449747531) (lf 7449747531)) (node (lf 7315497005) (lf 8707538817509052563464) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 13221568645) (lf 16577798329) (lf 1044912086343942156) (lf 13221568645)) (node (lf 86441664369572064459407374) (lf 918823944382414872) (lf 1107999869354557520) (lf 86441664369572064459407374)) (node (lf 516123) (lf 6346391613663047041048) (lf 516123) (lf 516123)) (node (lf 103367511432038939215151126) (lf 8265042170506912530496) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 42333143965709) (lf 3277079) (lf 9076734911060837531662) (lf 42333143965709)) (node (lf 15503646887) (lf 864785690951942188) (lf 15503646887) (lf 15503646887)) (node (lf 106115624304816) (lf 6641602571436743295004) (lf 106115624304816) (lf 106115624304816)) (node (lf 16980353237) (lf 828747553519894548) (lf 16980353237) (lf 16980353237))) (node (node (lf 1220629) (lf 3178821) (lf 1044931880640380950) (lf 1220629)) (node (lf 8707709976289488486564) (lf 1135012667535679552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 9297942726354516951070) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 936857584546742342) (lf 15906709733) (lf 15906709733))) (node (node (lf 13745439023113) (lf 3162487) (lf 135247849783328) (lf 13745439023113)) (node (lf 9002857885867424759972) (lf 1008893184392282128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448785) (lf 8265096202707324796972) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 7674674271766769500168) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2617434119) (lf 139104597409980) (lf 7305586271203111387150) (lf 2617434119)) (node (lf 53328528793617) (lf 783715955829489692) (lf 7674737355146901635140) (lf 53328528793617)) (node (lf 1548349) (lf 8264916047727113371672) (lf 1548349) (lf 1548349)) (node (lf 48934106603593) (lf 9298113888429124780108) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 918828892453707914) (lf 3522847) (lf 9002686729286012026900) (lf 918828892453707914)) (node (lf 11879620745) (lf 810743601377476654) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115943859833552900) (lf 6715425576528734748700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14967038111) (lf 11812429856) (lf 14967038111) (lf 14967038111))) (node (node (lf 86321931657349) (lf 3359055) (lf 891802890870751264) (lf 86321931657349)) (node (lf 97318524477583) (lf 963886881576763476) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 7527136360068471586846) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 134148203937819) (lf 7449927719) (lf 7449927719))) (node (node (lf 48930482233353) (lf 3342721) (lf 7305793448880598712356) (lf 48930482233353)) (node (lf 93696104730989123407757334) (lf 963865983540641808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15034097868) (lf 7527136368864564609070) (lf 15034097868) (lf 15034097868)) (node (lf 860241) (lf 6051171644292049518604) (lf 860241) (lf 860241))))) (node (node (node (node (lf 1106053) (lf 16980549845) (lf 7674584201973245181964) (lf 1106053)) (node (lf 221203) (lf 112155286855696) (lf 7305793449980110340134) (lf 221203)) (node (lf 1405154423445291032) (lf 954868679756480528) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 64327135043605) (lf 7822284277342989189172) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 9740205138888510980100) (lf 3285391) (lf 7305649321597894688782) (lf 9740205138888510980100)) (node (lf 1466531) (lf 1134992876326379548) (lf 8707908146763358076998) (lf 1466531)) (node (lf 16980091037) (lf 7822284261949826400280) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608356753915930) (lf 1062934733338279944) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 783713206178758790) (lf 3506479) (lf 828743701202665492) (lf 783713206178758790)) (node (lf 11745468587) (lf 1008913530995081268) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 7822338307344378200092) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 942183) (lf 1044926383417786406) (lf 942183) (lf 942183))) (node (node (lf 47832447000599) (lf 3342681) (lf 127555160834080) (lf 47832447000599)) (node (lf 12282405043) (lf 819738698689216528) (lf 12282405043) (lf 12282405043)) (node (lf 130306960662733) (lf 6715398563727063498796) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908937) (lf 6124985639985762959368) (lf 1908937) (lf 1908937)))) (node (node (node (lf 872488965) (lf 16577880247) (lf 9002839847275296391180) (lf 872488965)) (node (lf 121508719730829) (lf 711652308504789016) (lf 936856486444400708) (lf 121508719730829)) (node (lf 1515701) (lf 1135030259721961488) (lf 1515701) (lf 1515701)) (node (lf 1098995421161226388) (lf 9298023804341949300790) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 9597722763) (lf 3162383) (lf 8781478919489890746382) (lf 9597722763)) (node (lf 1368103) (lf 918841536971112478) (lf 9076897092324469669996) (lf 1368103)) (node (lf 12819226783) (lf 6346391615862070296604) (lf 12819226783) (lf 12819226783)) (node (lf 6510321693) (lf 882790748645785614) (lf 6510321693) (lf 6510321693))) (node (node (lf 10035389081661512712200) (lf 3391803) (lf 96767089836054) (lf 10035389081661512712200)) (node (lf 97318390292645) (lf 918841539252813888) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 7822194193255813709854) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 882806692436803640) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118209782161559) (lf 3309923) (lf 936857579513495584) (lf 118209782161559)) (node (lf 64324987297813) (lf 963856087935844368) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747471) (lf 8264961094718503436332) (lf 7449747471) (lf 7449747471)) (node (lf 139104127639725) (lf 96766150311944) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 11074183301) (lf 16510779576) (lf 9003074034455920082956) (lf 11074183301)) (node (lf 999886538786652302) (lf 954870333587488792) (lf 135251742343256) (lf 999886538786652302)) (node (lf 94905178124558540946620442) (lf 7084261376612771282968) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 118211661586583) (lf 8265060184905422045248) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 81000833945388945089052676) (lf 3522841) (lf 1098956382189322254) (lf 81000833945388945089052676)) (node (lf 8486322024707295297670) (lf 918828892922937388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 7527046286976412385308) (lf 581699) (lf 581699)) (node (lf 16980353181) (lf 747682760361295894) (lf 16980353181) (lf 16980353181))) (node (node (lf 46731190542357) (lf 3342661) (lf 828744800714293270) (lf 46731190542357)) (node (lf 8707709976289488437388) (lf 1008916280780783688) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 7527082316872943042590) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 1044943975603830854) (lf 16443613413) (lf 16443613413))) (node (node (lf 31338296188951) (lf 3342711) (lf 1108015258624950304) (lf 31338296188951)) (node (lf 9002857885867424645268) (lf 819749693805658128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794705) (lf 9298167914032467279916) (lf 794705) (lf 794705)) (node (lf 16040943791) (lf 882780299661443080) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10134560903) (lf 16577847519) (lf 8707538820807587446798) (lf 10134560903)) (node (lf 53328528777241) (lf 819740898585133084) (lf 8781541999571487998020) (lf 53328528777241)) (node (lf 8389140541) (lf 7895990173451506008088) (lf 8389140541) (lf 8389140541)) (node (lf 48934106505241) (lf 9298122900026426048596) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 25839664226315) (lf 3260709) (lf 882786895388737556) (lf 25839664226315)) (node (lf 15637717129) (lf 918829992434565166) (lf 15637717129) (lf 15637717129)) (node (lf 125908377215173) (lf 8264952078723155656732) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510321697) (lf 107760394469408) (lf 6510321697) (lf 6510321697))) (node (node (lf 117110136316053) (lf 3539279) (lf 1107975676205760544) (lf 117110136316053)) (node (lf 131403384971407) (lf 1135023665269669972) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 9298023791147809767454) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 1071986464089030764) (lf 16040927463) (lf 16040927463))) (node (node (lf 84628054144109948558278664) (lf 107212584452112) (lf 7674737337554715590692) (lf 84628054144109948558278664)) (node (lf 105015777091751) (lf 864790088797028368) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 9298023799943902789678) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 666609712812425228) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1597573) (lf 16443416757) (lf 8707610877302113878028) (lf 1597573)) (node (lf 1269907) (lf 117653516083216) (lf 936839987864404006) (lf 1269907)) (node (lf 101717107974297) (lf 963880277192015888) (lf 101717107974297) (lf 101717107974297)) (node (lf 102762974708232082422267924) (lf 8265042163909842763828) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 10268778631) (lf 3449251) (lf 792724803412082702) (lf 10268778631)) (node (lf 10773132750418740527108) (lf 783713201077731358) (lf 1062963868517204048) (lf 10773132750418740527108)) (node (lf 4362592303) (lf 7896107267041817853976) (lf 4362592303) (lf 4362592303)) (node (lf 1810587) (lf 698139315498287116) (lf 1810587) (lf 1810587))) (node (node (lf 18143082831881) (lf 3522869) (lf 8560172037099036901396) (lf 18143082831881)) (node (lf 15772016811) (lf 864791188510081078) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 7896161312436369653788) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925349) (lf 101166882185272) (lf 1925349) (lf 1925349))) (node (node (lf 84022336846697872777953286) (lf 3473755) (lf 135251742343200) (lf 84022336846697872777953286)) (node (lf 16308953267) (lf 954846689523597328) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 7822203208151649861676) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 6051207670890045292552) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 2483134469) (lf 16577781975) (lf 7674737324360576057356) (lf 2483134469)) (node (lf 990895282651873420) (lf 810737553325326360) (lf 108863463030854) (lf 990895282651873420)) (node (lf 12953526425) (lf 6715317487938654404632) (lf 12953526425) (lf 12953526425)) (node (lf 48934106587207) (lf 8265060179407863906358) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 13624270987) (lf 3490065) (lf 8560172033800502018062) (lf 13624270987)) (node (lf 10847144912193109418018) (lf 963877533244899358) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592313) (lf 7084261378811794538524) (lf 4362592313) (lf 4362592313)) (node (lf 8389369933) (lf 936826796073680910) (lf 8389369933) (lf 8389369933))) (node (node (lf 82814444134824463330082835) (lf 3522875) (lf 82469277925398) (lf 82814444134824463330082835)) (node (lf 97318390243469) (lf 963875879145463872) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333810761) (lf 6641611579735509680158) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258181) (lf 1098979474550980664) (lf 7047258181) (lf 7047258181))) (node (node (lf 6715326495144419672198) (lf 3309929) (lf 1071965570347876384) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 783713199668314128) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322848423588385046542) (lf 7896071249239915102252) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 130307497500845) (lf 1062924286098145288) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1105927) (lf 1024123) (lf 6789068429939049660430) (lf 1105927)) (node (lf 18144022470681) (lf 1008895936929988632) (lf 891813887195267128) (lf 18144022470681)) (node (lf 1548443) (lf 7895918115857467949080) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 9298113881832055013440) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 112711552835723) (lf 3473693) (lf 675621310113693716) (lf 112711552835723)) (node (lf 15637733541) (lf 963877534184423468) (lf 15637733541) (lf 15637733541)) (node (lf 1630403) (lf 9297933718055750565916) (lf 1630403) (lf 1630403)) (node (lf 6510338079) (lf 891797948437413910) (lf 6510338079) (lf 6510338079))) (node (node (lf 83418980732527781374738436) (lf 3293511) (lf 8560181045397803286550) (lf 83418980732527781374738436)) (node (lf 61026049777679) (lf 954875276826345539) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 9297969747952281223198) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547813) (lf 114355115524123) (lf 16443547813) (lf 16443547813))) (node (node (lf 48932092846103) (lf 3375485) (lf 7674593222366639472676) (lf 48932092846103)) (node (lf 31339772698647) (lf 963864884028997648) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 7896017207143898185774) (lf 6510223437) (lf 6510223437)) (node (lf 909421) (lf 8560181037701221892104) (lf 909421) (lf 909421)))) (node (node (node (lf 11208351879) (lf 16510599358) (lf 747675606019473422) (lf 11208351879)) (node (lf 35736342700049) (lf 900809546141335580) (lf 8707908145663846449220) (lf 35736342700049)) (node (lf 4094009373) (lf 7527082313574408159256) (lf 4094009373) (lf 4094009373)) (node (lf 12691760790363645214744) (lf 129752774959212) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 2080514063) (lf 3211559) (lf 1107966880112705556) (lf 2080514063)) (node (lf 15637880969) (lf 819754099167117364) (lf 15637880969) (lf 15637880969)) (node (lf 8412670172896167502018) (lf 7822239228152575868956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510223393) (lf 135247849324571) (lf 6510223393) (lf 6510223393))) (node (node (lf 117110136283269) (lf 3473749) (lf 891803990382395424) (lf 117110136283269)) (node (lf 8781505959783715651750) (lf 1135024764781297750) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 9298059819944828796958) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 1108015258960576620) (lf 16577847527) (lf 16577847527))) (node (node (lf 101715094462613) (lf 89620801110032) (lf 936838888352776228) (lf 101715094462613)) (node (lf 135801968418967) (lf 963869282075574288) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309199059) (lf 8265060175009817395246) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 7674521151578461880332) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1597575) (lf 2023543) (lf 936845488912203788) (lf 1597575)) (node (lf 33537050976269) (lf 123158389325840) (lf 891813893100847160) (lf 33537050976269)) (node (lf 12953526455) (lf 963882476215304208) (lf 12953526455) (lf 12953526455)) (node (lf 117112149942421) (lf 7896161325630509187124) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 110511187370117) (lf 3178761) (lf 96766553423886) (lf 110511187370117)) (node (lf 12148121765) (lf 819744752982736926) (lf 8781695128555888640080) (lf 12148121765)) (node (lf 4228243487) (lf 8265060162915189489688) (lf 4228243487) (lf 4228243487)) (node (lf 1728715) (lf 891797947766325260) (lf 1728715) (lf 1728715))) (node (node (lf 44531361882121) (lf 3473719) (lf 9002947938064399990804) (lf 44531361882121)) (node (lf 59926403964965) (lf 1008906383028650038) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852103) (lf 9298122869240100470812) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 114361021456464) (lf 1990887) (lf 1990887))) (node (node (lf 87421443301523) (lf 3375457) (lf 1107986671322202144) (lf 87421443301523)) (node (lf 31339638579221) (lf 711654505045000208) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707800064226900869260) (lf 7084360466799689891884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 7231799291609604079624) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 4630814725) (lf 16577781975) (lf 936825694213242892) (lf 4630814725)) (node (lf 86440483642843358226989070) (lf 864780748853870616) (lf 114361021169744) (lf 86440483642843358226989070)) (node (lf 499755) (lf 7822122132363240767512) (lf 499755) (lf 499755)) (node (lf 65426781003847) (lf 9298167919530025418806) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 24740957888523) (lf 3522835) (lf 936826793724870670) (lf 24740957888523)) (node (lf 12282355879) (lf 1134996726899245086) (lf 12282355879) (lf 12282355879)) (node (lf 106115557171377) (lf 7895918118056491204636) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305037) (lf 698140415546802196) (lf 15101305037) (lf 15101305037))) (node (node (lf 12013723795) (lf 3440961) (lf 7674584207470803320854) (lf 12013723795)) (node (lf 130304007577741) (lf 1008911876090257472) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614661) (lf 7527055295275178770462) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 107758045659163) (lf 7315693605) (lf 7315693605))) (node (node (lf 7896026205551489900678) (lf 3482023) (lf 1062963868517138464) (lf 7896026205551489900678)) (node (lf 134702859460773) (lf 900806791724777488) (lf 134702859460773) (lf 134702859460773)) (node (lf 12322920488879004368910) (lf 7822338316140471222316) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1067481769849749676) (lf 882802293115224072) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4764803079) (lf 8389566573) (lf 6124994650483552600078) (lf 4764803079)) (node (lf 18144022437905) (lf 1135014318682636312) (lf 8707800052675719594040) (lf 18144022437905)) (node (lf 1466539) (lf 7084324427007554584600) (lf 1466539) (lf 1466539)) (node (lf 1108003719927611542) (lf 8265105225299742343240) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 112711552966797) (lf 3408159) (lf 6789077440436839301140) (lf 112711552966797)) (node (lf 12416508041) (lf 1008913530458210348) (lf 12416508041) (lf 12416508041)) (node (lf 46734412161093) (lf 7822203199355556839452) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 1071941933532561430) (lf 15101321431) (lf 15101321431))) (node (node (lf 117108257235091) (lf 3440973) (lf 8707908120375079010326) (lf 117108257235091)) (node (lf 11142328850567594852366) (lf 1135019267223158860) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 630859) (lf 7896026205547059920926) (lf 630859) (lf 630859)) (node (lf 7449944167) (lf 1107999867945271376) (lf 7449944167) (lf 7449944167))) (node (node (lf 31337759285257) (lf 3473789) (lf 936845490522816548) (lf 31337759285257)) (node (lf 65424633159703) (lf 819750793317302288) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436416017) (lf 7527091332868290822190) (lf 5436416017) (lf 5436416017)) (node (lf 909393) (lf 1044909887320686600) (lf 909393) (lf 909393)))) (node (node (node (lf 13356032135) (lf 1024065) (lf 891790796242812942) (lf 13356032135)) (node (lf 87046200935750735069642768) (lf 954852741669879836) (lf 8560226107782356140102) (lf 87046200935750735069642768)) (node (lf 12953559213) (lf 9297969744653746339864) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 738675560167014408) (lf 761939) (lf 761939))) (node (node (lf 81604190059559036492267526) (lf 3375405) (lf 8707601874500905631764) (lf 81604190059559036492267526)) (node (lf 1044936279761125512) (lf 900827139937992756) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8412670172895966150788) (lf 7379562406379015110684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101313244) (lf 96768030367780) (lf 15101313244) (lf 15101313244))) (node (node (lf 7822230218758660702340) (lf 3424599) (lf 1062940778772611104) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 1135030262339436640) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 9298077834343338311710) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 792711608869699592) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122707067016) (lf 107213926793232) (lf 9002947946860493013028) (lf 84122707067016)) (node (lf 9076653869361651925142) (lf 900819985864507408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 8265105211006091182126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329415221) (lf 96766418747404) (lf 68727329415221) (lf 68727329415221)))))))
set_option maxRecDepth 524288 in
private def p39632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45d283ec0570f020b7499e939907f24214844908b0ec24db43e9853f0f2641f49929086a37b46f483b836d230146f61b48367211145fe83c9171232645f61b9939889c3230408e811f0106021402e805900ae002400084e1231642048bc836705ba4cf48de83f305a21d7c8cd916919071ce4447c785136626d4446888f11da24a414d8411063612d41c244e1823a017402c805709c2320c8be917f05ba4e64842517da6fa45f28bfc36705ba4212641c4e109ae230408e8083010a017402c805722fe4cdc83b917b021a45d429f850d036a06a4641533780ae1e0499b9399a67a1e0426b934b821a06d4289517f89c20474041808500ba01649a5917b22fd4d2e1b3878100ae4cde9b6853f20fa4cdc168907489c3135c08e8083010a017402f805722e21e049be851326da463c8c686350a7e1d7c8c3933726ea13848b286010c1243ac8ca8139009e0f0c0bf9399035e4d2a9d1c42510a54e8625688748c3b187431186a4938f180427e4889924a24a4444888f138e26d49cfc8270e121e129bac00b00024dd29cec39708c94e6e26b85450ee614429c7c0510c4e05fa1dfc75500a60cd41df82aca6ff4e0c493536789121234156536593a626c20acc88f131619da003c00700020564207535d86360e128dbc13903793b8e4dd89289183047402d805d00b2015c1e888c11dc6416c896912f06ce4cf2460c3d1023a047c042805d00be016402b8009000246bc83f918922ee0d9c14582cf0e2a1c743ae877b0eea0b448db91b322ce1ce499b878526ba26cc44688ed05360c6c19188c123693b8e08e811f0106021402e805900ae135c9cd91791dc641dc8b89365021a04241258011016e45ec8ba853f26da143438a864f09f61624352517b80ae45ec9be917d09ae4d9c8c087790a26195c9bf876123054d969cd805d023a015c08f917900b241dc8bd937d22fa45c4041808506da46049b3917fa6ca14fc9c787d522fd4d9e02b937d22fa1d7c26b937f0a261c5438e877d23064d9c2b38575266e45fc8b183390f7d4dfe02b937d22fa1cdc31a865726fe460a9cdc3d1023a047c02c8057267a4e6c8c5836721014e6e02b83d1267a1e0408e805d00b24e6c9b2853f26d94e6e1e88057267a0474042805927320da41b382dd05a24224842933720e94e663c084d7023a020c042805900ae41e41b9937d0a26464c8c786350cae1cdc3af918d232e4dfe9b3856726fe1e129cbc6790dd6179a9cac4d50512014c01548c18b161efa0acc1591182249a9c9c6010ced4e462a0937a8b2b1d442ca84fea71f162c2f2538da7121e12460c9d511814e2e32786a49d7b3af43525389a70626ca9c3c75900a613ea9c2c99d129913863058007000213829c1c9d511d94e0631a8676a6ff26d444785e713161bac33c537d8a8a4dee3b9936ca6f3013c1e1817ea66f1d7c39b800900024cdc3c280c911e726e414d8895912a23ca9bbc21901714dd639b878526421392270c67709c226244ea80c71182055a996c677265a1392992c57526494dce4dd898aa6e302dc083536f89ae14329b6c4d70a1d4d7e3bc878106ed4d4626b935e91bb4d4446e536b8b6e4da644c88e2a6cf1d849925365a0fa461c1b39174a6c7245c4eb5361859e1dec3bf887aa6bf1e04287535da3424cf48ba535b85160b3a9acc139036d4d5e2f186fca5771b0c95d5355861e0df41bc5353891608d24b3c96726a327944cf534f82e6058c015534d861e0de29a5d189267a45c211ac6c904694d26362862aa68f04fc23253458efa4d0e26b8512a683135c3c08512a67f084c999533d85161e04167533b8902131a99cc5f50c614cde3af9324a663084c998491793ca259a461c9bb1185227644e8916a66b27544a44983933e25ee4f2897a92d722dc4d04899913225aa480c9db120125fe4d48982912f225c4bf531d84264c72999c6cd2663120411b532f929a267447844e1801600042708677265b25244ea8988a57b1b3495e532b922a274446a531d8d9e4c72994c435264f1e3c42953258016000439b84e326471e14990c94913aa26ca98fc2150432041a98ec48f046d4c6e3c987bca63324544e889dca62f0c3c1bb5315861e1edc1518346a6274ae44f049bd913226f2988c47f09814c3e21984c0a61b036c11b530b851a0a3c23253098d0222e42dd889d12dd4c1e187834aa60b12343dc886ca607125496d5301913222d409548d3927a22de4ed88d29137226c45b52ff890a0c3c1be829f25fa164c1a352fd853e12141a252fb8206094a97cc14104a1244e1d8893d13b6244a97bc4d909b61a9297ac4790d764ada979c5ef0c8d4bc603e850ea5df1e9419552ed871e4bae187848508c94ba610586bb04494b9e0a381f0a58719f496152e5890e4b8e0b492b2a5c3121414f834ca5bf08dc119848702fd4b761af844b07c54b6e1c483e2a5b308540d38250a5af1d5427e52d591d64b4e4e988f4a5a303d483c410b821600640864911913a24424d6c889135a1c4a486c9bf1219241e4f28906a59f04e401552cd842a094a4ecc9db13b14b2e0368106a59324ec963c9e511b923964d488e4a58b114c1fe52c38d0216ea960c42708fa130295fc485068d4af610980df2577122c11b52b99136236295bc20b018a089c95ac12b11a6276c4594235842605ac11a52b3842608d2958c0a3040d) (ReplayFast.packedGroup 6 0x27544dd88ed12520a6414d91e518c647fa14dc285006e0c8c14d4c6383d2318c0648c9f1942408c64d4c6398ce318c634902384fa200c2094299a536496c90b91f707560a1c191829891e7150c2a7854d09aa028405185152826408c10a9333285a08dc36486cd0b2a13fc398875911e54cce999942da68e44b2999c215046e1b340908215046208dca0b86910d921b3c8139333194a10bc42a5333842a12949608251027205fa811c4d5282245dc1099333046e1b242ca84ff0e621d644798121204a1f8c81148f3a03e490c920923523be1d8c3c28285064600dc47954138146504ca0684b3282150ae0578108a85302bc0825413a65a153c04d80a10146504aa13c0af01c9509610a824d04a61b9c98584d5256604e401581bd01aa02c4211941708ca0fdc428541389aa131c896941114ae084ca099423849a094c34886e7256604e401581bd01aa108ca0b8854a8271354263941114ae02bc072802b0b0e165c37492f8a81f4c2c23287f707315026633825f1a654cb6a04838308fe4cb49a3c4a528094be610a92f90d494cb6a0e940908fe0e0c05080a322ee4cb495e821309aa08c411b86250b2a13fc3ac834ea65b0284a04847f014650748bb92bd282e4d1c2a7809b2826034c996838301364ecca078104a65b11fc1c1932d086a214426082fb09425086145941f8efe0b3aa0ec54d0e05503e25188cd05be0dda996c4a3265950262a687032811502e0848311015e0d32a04c4d501360284051912d2822084c95e848b283a1a44a04859509fe1d64a07834d2816116c129540f81421354051912d257a026ca0e940909fe1d642ca86910916084ca0880d3283e0d1c22d830f281d507e051809b014244b4069941d0d22084ca08837d021212cc129541da25a122c1098a572822135411b92b301a600ac09c941b09660942a0dc6e92821505626a86bd0d7e13faa09c0d328254d1e2a6809b0142028ca0a934728330e0ca06c43509914d1e38184d5225a504452b8213257a122ca0b934708be116c18893f52836504c34894090d9e094c1288595281604e419883cd283a503413b9174a81b324c7098e55281a5062a0ec27d04f24fde43e8c94a68f122c95e821309aa4fdc34894090b2a13fc3ac834d01a600ac438934704a14fde26a887127ed295e52b827d04f228fa52bcb3d04ee295aa0dc45b08aa118c18893f5061e506c8969411256604e4084824ca82b1534381854f0142028c994912d257a122ca0b884aa7ef084c245823727ee11928bbd1772829506e22a845b0e0b0e0c26347038e0a1a443814937889e251449b491d93a22472a0cc1512215505e26a875509fe1b2431392b2a82b5054621825918b1505612f826b1981504e3ac84d5257a13fca0986c92565504e26a8759272a058c27f5411a822504c13e8267189d504ea088c5904ca324aa08c25f04f209dc6b6540f8212094a652d40d281e09f46568c7d10063292a07cc8d0bb2324aa06c27904ee395470988031cb9502e34b8691069a116c9fa93b304a204e411854098d921af48965407842608daa02c435098144b6896827d04f209cc61c54038dc61bf2a00d40104ee09941388c30a803500461c8259189d500612f826b196d4ffe05780e2a7fb086410980e2a7f717dc3fd53f9815e041a9fbc0d3256604ec01553f5851a0c4401553f387b20aea9f8c4a309814fbe1a887d2a7db007439753eb86d21f4a9f4c4cf00d614129f3c28b0ef61cba9f2c2bb27c74b4c44f53e1811e4f7e47693dd93aa22829edd2d313614f6604793d792a2274c44f53d58036008408353d3861e0dd29e8c9dd12eb27444ba53cf808e13f29e6c05109f94f2e26684e2a793274c4a853c78d2e1a8c2ce53c5850a0a6a091c11d0246407a9e1c1d9039a079486f53c1970e096c5c853bf86ea1f4a5c7cb99171e06545c353bd899a1cdc29684e2a7771fc435253b987521ce401d829ca76f1cdc2988784a76b23d44e98924a7670c3c05a81049037206c43453b1827205ea9d7c55f0d5615e2075c6e9096621e2073c0e7002203aa9d6c5d904ce04aa96cc4ab25b14eae372884110ed4ea6106849d0316090a9d3c20d093e03f412253a5894e4e664158876a697085412853378dc24c42996c30f06fe0de22bdc57b0d0215fa992c6c7101e21b2988c4a710f146f636d820d04be063412091998c8e460644b88e0a2ff09e4139917b90fa31128bbc27904e6099c6185175995a21fc649512da25a310c1388c92a25b09ac13b8d0689971b2c435418390d221ac3f7874f0e5d05f60be801303051326265845109912236450888b801a2234445507d8f2e15922c1c0b30b060392086c07d0219320e41588770d321fea466c37f262123064d184e193a22332005c00b00024cb2086c4d70cae1df42894085896221ea041c74b09ed002602d805d00be01640428083023a2304086907f226646248bb836709c21d74004488f8e720a6a004c2dd2366002400082d105b2459c641919889c3015c16e91b30516002400082d9059e466416883f922ce46e439c8761111d043608e805b00ba016402b84d709c23b2c82d912d225e0d9c3c0810d0a264cf437384ab04a1138626b811d023e017402c805709c241f48c5908122f246f43c0934b267941f6270811d0106021402e805900ae45fc8de907d23021de48bd936d0a7e)) (q (ReplayFast.packedGroup 6 0x24c04781d503c200b401a929f227e43f48f485410e9613f427d85110bea18942c386550d491c3e02e91f70ee6135c0f580931142229c4ea899d1292271447d892b0e1e0f5c1ec913f2402195ca24470f850e135c15d840f0e1e1dac900884323fe217c1d6880521fa180430491e9279b15043a593cca8a7195c89f545185c24792a27c6090c1a47a49e690fca89b22dc46f544b862e11929eed1e90a82143a414d3dd12912096414870f10495126421851123fe15048f49447806a5022a22d091288708f48b44885910a47e2a20d1fd0b664242a1fc2870eda0aea9f2c28703a60f5c9f28092a87b07948b44885910a211c4f3541786a2043a4f3d1ef23ee017c900943312a2274c44f9416910b47bc8fd91f700be47940f58093115224e44ac89e728662214900543b8dea45a2442d16923ca47dc42191ff0dea12ec42f8884a87347dc8b487030dea12ec723543785ba477aa1ac6f50cf150ce26787690c721412a18c4b30dd24d2a624c287189140fe4db878486630cec1988464839f0ef40bf4197850e073c1eb8197207e0aeaa17c99d11f550b63f091fa89c70cfc07285670b3247a401a84e2a847003c00c87332845507619f941ca84b506c3c29423a3f61cdc19f91e9283b1664072541b8e661e121b1cf0506c5505e049836b83ce45a2115c03121fa04e401a91e909aa4a7c0168f05022e477c84880af00560a3c146822b08ca09241b5942884570cec1158c9ea8270a1c3b28712a81313343a093cf8c121392330c4d70a864f3a32fc65f0d3219829dcc07f26a14e862fa865ca6671fbc3aa872ea65b182c27252d789aa4b5a952c05b0336000c04852a187be485a94fc033005e403a94dc4cf0a0a066481b8954992f075431d8c96a5331da43208504a52f409c02f9283936e4a060489261933a229a201c77d00e61442200c40108b2100a92dc061047a066290cc2852771485e143915aa4230a1c15c93e30121456e3b280670575447626b850aa0970a1c09981c907ae0aec0cd903f91f240de4dd88c6a05f01e428743cf906620d40dd43cb879e114c1e5502b8dbe1bf27fbc1a90dce19726d1c691194b12b443b4a57837e43b40f0919c837f077c0f590f0837706fc00d81ba920720d49d048ed91da43c48ce81c9226d23b647690ed03ae435a476c1e3039644c23e2c13902f11f0635e86fc8c47008406a92de85331f1438b87c084a3114443c422f93be08b64df8902825308cc09c92de8173026c05080a30a9a153c2a1932d0252368c17882e705b61c0c22b84510172120c240847d22ee08b4117887701d61ddc26a8855274a20cc41a8755103a06f4311802725f21e5c397422f8dd245da116c22d22ed02e622b8451282202e4116c6e904a102e68968487091e295ca08845708aa114426a8515045e0a6409c802b045a02e434d8252845b092c1164299a25a135411986c90d9a165427f87310eaa0a640908ca5209640bc7fb904e853340fc8159037053244744768784a23b47e492e929d223a0ea41918c5ca07f40fc94a927d0532409e3b18784845f44b452b941108ae114426a822f2836409c129510d860e0d7a6d1c0a1265a5074051809b0a9a04a4a0694110dd2368a883c7590559368e8968487091e295ca08845708a213549a58253045a368c1179027815e00ac072858725f1368e89684d504661b24366859509fe1d543ac8da3024232948134da3a03e441c91f92452486477c30683af0646368a116c4d5027208b405b802a845b121c22b822d02fe42b630f86a4993f02bc07048f3895612bc16741298a9a1c0c094457f8afe28fc1328a2c8aff097c13b8aa2846f04e40dc4129a65a150c2a7854d01360284051808111e60bc417382db046e04a4070912d22ee086405784a506c71ba41294129846e135428a8213025215fc1c084af14ae508c10984d5015e0d8c072802b08ca165c09d92b28aff08dca15857e989323d407c82b8988f25744ed89688aff084c1c284a504a61a44a124129a8220e0409484a7282104a6a1484dd0252165c85692b28253312405d915b0ba615fc13380f52812327c09487a7117215ec4a289648aff456c6298c59188e1aac3d3910d0afd456e12f82791afa50242ed87a70af644364ae89db116603e40944c499892097c13c8d44989331c41338c48a15b084c26a859901aa42b4886915b0ba64a6494a87d5252d456e0f485d32422456c90b87d50b6649fa90bc5b32501456e90c9283253e47f43b2806b0e724c2c3c2802b136204c409c89d322b6231431d83d703354436985910ca423430c86087d526164314886d10d005542b6908811b21561f8c8565211a4ba497c98587d500564984886c13b08ca1e6418c42378a2a44348bb8213046d443628a8215046e44b4820c4a5098940de0f481dd221940ae807904120523fc4142873911da4e349dc50238192344a80ac9391371318e3a8931a846f135411882370d921b3c3668595282e13fc3988c630242405481187e32059408e09087e320921bcc0f485c7193d40568159047209a3fde0f486f318ce32b43d58c9e98c73fdc9509041252a47e492e929d05364dfc6314ff791da1e144d889d311ea254414c900f206e40a480a8285099e01ac15d850507a20f5c31a91b71fed0a664da89bb12520a6494b92a518c6497a476c7630eca484214cc9b3136a) (q (ReplayFast.packedGroup 6 0x78404849cb8c761412413c07926851fae39a90268c674c84813450ba02a22a20cec633033a14548fc877309ae4bc428591f9109247fc42392010fd6279c3b591f7050e019c31e83df104e272c4dd88f90575066e09981cb03354ed628a936ca5e34bc489f49e7a3f218cc3b984d7033a14544f391d6a4b71b143164925a76a1042402c7730c9b135c326450b8c6647e43b9819d0a2a135c285864d80e6143a285c80523ae47943198fbb24b601f489f83d703a6142c32692008ca7189c27e464d80ba025447a89d3124a5152285d25b003a003c7dd91f90c661dcc26b819d0a2a3c148fb853323d21d2c27e84fb0d8a142c3268653105a1a942b0872e8a1718cc26b91f9033a1454285525b8c66067428a937b23f146de26b89e780fe143a319c63323de067429391f6915f274c457492d8042043a463c6e10e011c364f2892d089d0af646389bb114906768fc870d00ae279c03f807d00e601e48eb913f1f76424414391b7108e21248fb920123fe07541ef876b0c7a1fac41389cb139e26ec49c88f9114a232415e819b033a000c07a808ca36f01f4039807f23ae3eec8f2805700f2424489f801f236e1dac90088330f1e142e3b9850aa36f46dc9f249e78e1a015c8fc91ef24b6279c0378071227e475c3b68847109247dc90091ff0c7650cc3f583df2799279e8fc870d24b647bc7dd884723ee4804a2d863912a2274c4c389e722d151961b28464a88707843068676a877063c282525ba3de133c02b91e524b601bc038806d227e475c84883d70eda47dc0eb863b0a0a25544dd88c72886067292dd1e523de015c7dd947123ee07ac92d91d7279e44fc03a9091236e01d48f7876d1f76133c02b80011152229c49c899d12b223ec282943f0c6a0f440dd836389660d8a9e7c63b279d496e8f28fbb00ae01ec03b913f212246dc8f791f70c763eec0f5943b000645a492d86f51192519433c543b8c7607ac04688a91272263ca1d54738e8e024aa38cfbb23ca47bc02b81c3040a01ec03a91d721220a1c3b691f722d2045c37a84bb0002229c451899d139223ec47482b901fa0a02a37c7250fa54f3e267876d279e51b61eb943ea8d71e3c0525435899e50d4282546989ae1dcc2a4850e939b20ec200470d8e1a18ce7dd946923f118be31786930c652636305803d0cee26244c689d5133a25244e684e50e12209aa34c2f523bd51860359460a86b25444e9898728694e069c08504a8cb24e44c75457a1fa07748b4545383a245a2a1ec87110de094aa17c4d509f94fce8fb93dd83d245a29e7d42f0a091da636482328e771c5c3e9470fa8524242386d1f90e1e1da439d84d70ee61c34a1e91e5109247fc3a093dc8e1b1c3417991de8e1b479439d94650ee6135c3b4870d0e0e477ca2982dd23ae0244453899d11f6025415d92012872210c28891ff0a821d048f44c4987ae0aea39dd3cf23de017c8fb873b108e4fcc900473ba3de1cec94f8c488e7747948fb91ef00be1da439d913f22d208ac624473b8e621c2c383863b28ae141490089511086274c8ff89870e761d0433b91fb23d2180426a804d28cf166427f4c499892477a2cbc4d5009a165aa2bc70b0e121c1c320929907b64f364ab9457104d31263b4870718924f32a30d433285e0252624c05f0122227c4e98c49212251840579466a7e750cc31c938192a2274c4c3943a8ed3477ca2993f323ca211c42491f7240247fc3f5876923de0daca328091114222a44ea89391292263c9c04769a86618e43b48957133a2734411545380ba4f3616e91d6812b0a1c04a5381a70250249e6543987b20f5ca299200a7e7477c9f994670f1e50ac1c0943887e30fb41f88330a8cf403c08e9168a8cb1dcc26b803527b9518e39087230055518614388a7133a23ec15c945186a20422a1bc4cf07be4a64a1f942fa85e255a9f9d091236f045c8b4492b89ae1d1c02685410b2f166427d45878b2e161c352470fa3f224ac38749e783ce50d2495c70d0e121c1c8db920127e6475c02e945123ca21248fb89e723fe135c3b9892b0e8222a48f489390a82273ca1b545180ba0f6415d88f513a6227ca1e8000a7e751448db93f323de47dc0f58001115224e44e7920109ae1dd438487070f1e50de2888635104516162c286a4a7e746dc90091f703d6516c9eb8000a36f47dc42391e503d60004453899d11f61c1c9f991fb286e475c02e870d05721dc48db545f8f265176415872ea7e71c34383873b23fe210c42491f7240247940f58001114e267447d943723ae01749f9545b80be50caa2cc6350a25515e4ce89cca89f20a404653cf86d647da9e6c74b23d11c3e8fc870f0e8e4f348fb945723ca21248ff82e123ae017449588a11152275449c8949131e0dac9c0c773270215048f484cd006a4f3a9c0c4d70a22513c9c05457a3ee07ac00088a91272263c3b984d70f1e144431a943ba87619e2a27c601289d515620884bb22d102563b593f281271e4c3df40018126000404a5449899a00d427253cd8e1e47e48f7805f100a475c143876d23ee279c3b8884723ca07ac04988a7133a23ec15c91b786a227143e591fc938b1e4c3e9488583ee46da402d43723f11c3e8fc91fb110a135c8fb943723ae017438791e5125622844ea89c5108e212490091ff0fd6217c40286010c1218348f493cd21f924ae3b984d71e0a) (ReplayFast.packedGroup 6 0x4ac427e91ff07961fac1d6860d136a2fc44dd89291316104c13e867a89fb45a4002819d0ec643f48fb8525025247a402384d50eaa13f430087090b2e47ec32b941a8e1345a48fb90fd1e0a403c3b4821d0e061bd46854657833a14944da89bb13161c2205cd1f723ca43f40ce876309c6475c05c913f0c76412a05cd1f7033a1d8c87e852523ca138c8eb812923d2518490091690cae274c4c389b10f0a1cc405c86010e131bd433d40b9800a011c26a80b909f9195e002806f050e06743b184cf11ea254415d82b90a0a0f441a88635037606f401086570212424232bcf0501da16cca1e91fc8ca71ddc311c7930e5d161626a87cf266504a601e93b726420b3a05cd169000a011c26a819d0ec63c1405c92f12836403c8fd821d0b2a04a45c244e386c600121b5d3db0f090d8e16d91de857b24e44e7882484571b3431140059f760674002853d23ed066e4d0819993b625ca002cfbb09c6475c02e819d09c6475c3b282bd09ae0d8c8fb8fbb0cae43f4002913f0c9e19540cc91e90b0a26dc4ce88a706d608aa0ccc19d06d64a0a002cfbb23ee066c27191d7033a1d948ef81d5250647a4002878528361cc439a91fb23fe4e3c94f86530121001632b90fd033a3eec8fb836309c6475c3b281d5250647a402882870c6a26cc4d889b713aa274c4ce8949118a23d445382b9012200041a8800500064a7c38781988caf3eec8fb8363057a138c8eb819d0eca18d44f388a9127226e44e787850e122d3489f8657104648025a6cfbb23ee0d8c0cd84e323ae06744f388a9127218d44c7944323fe194e453899d11f64a84422920089c751d40cd42cf899a1cdc99642bd86c618d48fb8fbb033a1e0c8f78559099e1d8c02f850512ae25444ce89d3136e227c3f589e723fe43f481393b70e6247a426a80510ca5066e1b1863523ee477c7dd819d23ca07ac271819b00ae017402d805923ae44fc848828b0f02195c1b39201059e0f440da88c9127222a400080092852403a0cdd1e509c6135c8fb8fbb03d606741b1819b057a193c32b865524021d8494191e90b0a26dc4ce88a704551616028819d1e0a1e14a0d87310e6a47ec8ff862709fe16542c242bda3ca138c0ce8783057a01fc17f42bd86c606748fb91e509c63eec89f82bd24022d343be84d703d6477c80a91f90ebe1d948fe91d706d2210416751f9833a4a0c9cf91e8a02b06747dd91f7227e07ac4d889b713a6267447a88a718920244000944123ad2d360ce8783138f0a2c17f419ba3ca138c8fb8fbb033a0d8c31a90fd13ce22a449c89b9139e066c32b92010ec21e14384882283370d8c31a91f71f7647940f5819d21fa279c44f89d3118a229c4ce88fb09c6477c89f82bd1892066c099920123ae0f440cc828b00fe507c1b3944489c747dc7dd81eb033a0d8c31a878323de1564267876300be1414941895712a247a44ce89d3136e227c3c2941b01221cc48fd8597253d0d8e8fb91df1f7606744e384e306c648043b091f903ee04e45a6807d05b222148eb83d1050e017415d88fd127226e480a4b4da3f206741b192010ec2138c4e391f71f761e0c8f7855900be50cc31c8957169a267421189b7110a4edc3c287eb001e47a4398865323fd47e62718fbb23ee0d8c90090fd23f247bc03e84d7284b0674a388512a71f067419f8599271e1efa8fcc05f28664f5c4f3436389c6271c1fa91f921fa07dc44281bb00ea0d8a8fcc9c723ee477c7dd819d108a0b648ff91d70e6a1d94285c05d0f0a142c4f344e3a3ee3eec0ce913f00b651dc8eb84e3240218f41ef91f889c744fca3d8fbb23ee07544e3805b28ee475ca3c8091253e00b4002819d0eca4a0c8f491df0efa50944d989d51292138c0ce913f28f61df4a3b91d70eca3eec8fb805b03aa4a0c8f484d50a25234e46984bca84b13540ce942500464e7aa3dc9c723ee3eec0ce878323de156421c8c96a8f306743b288a9114e24e44ce89b911f61e149508735240221148ff5477938e51d616c91de9397133c4e55283806a4a0c9db40079e0a180400383ad0c3a47faa2ad3bb0d4a05042ff49c7833a1e0c4e382fe857b18f415e5441a53e477c7dd9169022e42449e6c3672855271e4e3934180fe4d02856c62521594e7e0ce878528361cd48fd91ff26664e3e3c9939e938f47dc7dd91e503d606743c191ef0ab2017c9c7913f138e48049e691d7288208ae048800122d208ac08b80752121271e02f819d0ec607aca19863912ae25445a6899d13a626dc44f89870f0a4edc04886770e6247a401689c6a79b47bc9e691dea71f3eec8f7805f033a1e0c2ac91f703d6477c9e7863b23ae51549c78df0857b0f6c0e988c912720af2464c7611191139626684e4a8e31de49cf5467850e0aea624c2870eca3122a2ac351033a1d8c2678fbb00be14144a889d3113e254c4ea8949000202440168003253e4a6c387c4e3047603d438752f1809a4bc2a20c287033a1d8c45488a7127226744dc88fb05720d44a0d91fb0f9647f4a16c7771389508e088808ea79b4e3c1fc539f8fb647f21fcc07b05160fe4a0f538f86ce0da4a2044e3a3be3eec0ce80192846138ca1652f189aa06743b1902728361cc4a3391faa3f31d9414382bb11fa24e4464c9b9139e4e7a15ec8a911924a920cdc05b13ce0af40cd5015a76e1e148f4873523fe0ef49c749e78062)))) (q (q (ReplayFast.packedGroup 6 0x96468549e58a6e147c8f949db823642324eac7730a1d274e07d888a93a34bdca2a45858eee16124e4c0692535065e3b281969387017490849c18a524a5a4dfc21325bd26ee23b92b69373149c64b49b580d64f3a4d7c28b26c126a623c92ee833b13540ce49a78a4a1faa4cec4d52665266e0359436932f133c94c499580d651b2447c285111d06fe0f281be9327170c9d742258416089211fc20d047d0916106824493231b34986486190ae218214bc285052d0a76142829c844f082c1134229841608a2110c20b0441088e105822289cf1334273498d880e4c0a123c20d048d090e10682428483083412042b5850e0ad2282c4cf0a090ae614382b8856f0a1c15b498b895e4bea4c4c37d262925162989014915725144554923928a248a473c94511cd236e4a288da919f251446748b9928a22e24b6c9a9134d258e4d4896c927326a44b148939272224a454c939115122464ce889092af26744ab4961937e258245ac9bf1169221e4e88886922b274448a492f93b624ba45dc9db117525764ed895c92632794498413793ca04da056c9e5015924664f2891891d3272447448ad93aa22b2006c9d300191fb64e187ec929327043f64713935e1c4a347c99b0d1d24d64ca868e9267265c347493193221a3a497c9930d1d113e49a844e917f24c422748bd9266113a45dc92f089d04de45d8136915722fc09b4887917a04da056c8ab01590036443800c912322440064893912600323b4c2130ed124a6361940291fb01aca1f48f38a4e516a466c4d7205d229e14588f291130a24883429b8e7e0a6a128c6e104a11c3e26c907c8cc31b749d345ff894623321dfc289077d1596144936681071354041451384264aea0a2c21702890c6614683188a2313642b24231842608c2119c213046508e61098238855b0a2415644f989aa13e227fc4d509fd143e26b851087330a3c1cc450d89b617fa127c215049d095610a8254849b085412644fb89aa13ea27bc4d509ed100e25693aa86c701fc99e434f89aa4e1a15ec6cb2609094e8ea91e70eca04a20cec58d09f502e622f845b07f9001600291ef017201ac453400b833e00aa003c39b0f89001600291f727ba0672002c00b000a0d3c0379351000e067638791e4800f0d3c005800500de47dc0ce91d70eca0d8c15e91d70016135c002834f00de1434a1c819d23ee094c1a7800503ea43f400584d700de14340d1850f0e2a1c8c32a80470cc213ec0158563000d0af68eb800b09ae00141a7806f0a1a50e431a810d2402025415e88fc86c70294023804323d243f4094c5310251094e8f4853106c5002e002834f23ee002c8eb82df23ca100c0fa813900861e04129819d0a8647a439b851509ae01bc0868513240218d43b08785111226d420789bb0736262c9c9817e880700148fb800b23ae1e040ce854323d2145426b834f00de43f43059015129227544c4904a801706743b28253000a150c8f4873723ee14541a78363021a4804201804302722634494863500161804304817f23fe0e6c1de91e51112103a494c34f027200140218253033a150c8f487370a2a01bc0de878526ea26d430089bb02fe24a41cd8415081e47924c6c19d129b1cdc15d4403869e0434900819d0eca094c002854323d213348fb851509ae01bc87e898d0c6a509215dc765050e0dac15d4253833a00142a191e923ee145426b834f00de3c141e8840323ae0a2c3c0933d014602840868513240219543b0812921fa04e49ac802b11e6040412947c9877211920e7c139039d100e28a800523ee150c8f4819d069e0434900836307b247943b283d10e6e01bc20190fd008604e444286350f0a26d44dd898b0cee180430489b888070d3c08692010a2a00148fb854323d2067439b84cd09ae01bc3059015129a25244ce89d5135e262433b86351042144ca0987790f9247f21b1c19d0eca0d3c00281f5025243f21a7c00506c6100a1a4c34908aa0d3a201c70f080526e60e791fe933301cc9a144e38d1e113c5f88998859f14c41674403a27e475c03384030a2a475c0028067017201cc848895123f9100e8fb913f0172135c002819d23ca075c27191d7050e1d941eb915b11fa24e44c789b9276e1e148f487310a86198430086770c6a18f42019200a1231f6c0ce504ba8b219da80ac03d059d403e0bc802101c12d3603989518ef24db22cac7930f7502e605c91f728ae00144a8913f033a02e40e18f05008604e45a687310e6a1ccc39b91ff23f647a431384d502f613fc2ca859925bd2d364a8913f02720014037819d23de47dc2928b4d0172070c462c763118a4d948134951a3ee514c05c45978ea2165a47ac2870ec6133c81389b113a623d44a8943b05753eee25492ec91b323642278bf1935224d25a6d1d728ea02e49f991e4930f0e6c0bf4973927223f205cc005017225cc8b491f723de07d489f863b033a14943b1943492e706748f791f70a4a1d8c2678973227e18ec9c04973a3de47dc0ce8525114e001405c80430ec63c14037813923be23144e989b1276e409c3f5941b23d21cc48ff91fb09aa4e3c313859525be4ec2462c287099e23d44a882bb0a0a0f4431a81bc914f138c8eb482390164f9a05cc0b90e1f001417891de8e1306f401081088caf1b9404240b9817247ba27ec4b5082502e605c9169033a47948fb852521fa) (q (ReplayFast.packedGroup 6 0x4cf631d92a8a6672124957532d823a473a990c54511994c560f592a8a61b000c7f0852725514c160f092a8a607150427d52ed822e473a0acc0031fc21454291851d02b14b160018fe1039a473a01ec03d07520a7294fc06707ae519a8b4c97512692ffe01f851b17fe0a7208dc11b1365441e1c784a907fd37c6348865c9ae7068c0a24bffa70626cc81349c98d321bf2461c03f0e8a15241d4894f112a0a72001c00324a1152630584e483f70ea490c937f08250566953927b0e9606720abc63b0a3e1412001c00302ad01860ac895480070184001912905ea0bc417392ab24ca481c3b2921927124b120c9c1932525065e14e920682631d94032d2190e724e32030c51502624354031800322524aa417a92ab0a4a1d94949807305e20b9c9329207243223ac96982b906ae25449564003a552010c09890d50006458403781f5027201849498065014a145417a82db05ce4aac90d92070e7223120c9c5ab254d0186037806082374e0c14e40618262029428a85430a920b6c955929f2435000e8e788c300c24a4c31d81850cbe046c953813121aa08f40e885250ec6272c4e4895312aa000c99a93730326153493d87372796159c9cb4193982e35cc12684af01f237c2030c11b254e04c486a823d00c2010c2a382f505b60bc417392ab243649949038c4907ae065c39c88f700060aec9c18531053a49ec1d59091255d046e08d92ab026243542d5929300e651a208dc5370de604c486a811b047a07440c2910703f6499416d80a317fe486a098c2f52556064c93d81310a624aa2098d169032649ec173920705ea4aac9769051006e1ce4178926502621f9c02192a722524864478938527964bee2b385e4a2d3064c93d8515014204c20c9c2e7240e0bd4955873903260bc493282db243601b48b485150146150c94992c500d60aec4d883d72532458401088c4a2d3011c173920705ea4aac9769051006e1ce4178926505b6486c03680a522d244a484881f5255e45841d58067053a4b54624516985e2499417a92ab00da0b6c90d92a9008e02940e182e7240e064c7ba83a9243223bc9c18ee31366103c96283d70a6e14948b092a7252617942f4936f0b12160436f938a92971f9c95341318262230e17a92aa826304c495441938eca055e16d921a8263064c9769051007245a40e1813125f644a44a2860b1296230c0ab821d239d4bee8b481fb24ca0b6c97d921aa2d301b405282f505b64aac90d92ed03261d948288021258a26cc4d89335253241549498547254d064e976905105b6486c3b28193254e415499a89b32589064e976905105b60bc41739207006e1ce490d926500da4c0c2a380a3252601ac8b48193118a4582981c7390eca029497d9129271a486297dc1f522c2019c1eb894c97ff10045ff52f182d2121c977c6cd256545a639b9168a5db01b405792df0fb64ab296fc36d02114b16173920725771ce43c252b786da50aa94fc0a124f64aa486a925100c61cdc3b282f124ca2534094878507ae44a44d9916103ea4cd49c1813905ce481c4c3c03f09ca0a743008986a537228444f938325a60a749e282b928ce11c41d08307093622ec48d83e28b4b01744f3459f8b3e1a542d2512ba5a64a6447e80212255064e3b6806b050e133c96993c9253223f428280a70326003294cc76d00d64b4ca2882b8a52f0dcc941c77b26b548464d993350b8e4ef24e5c06913954816403872ea407128426148bd845a22f2900c38f078947fe1cb93faa3fb0c5c39751fb8c4e13fa8fcc76f138947d68fa8504a3ef12b423251f5a6e6255287dd4330c7243ea8f7c6c110c9441e5cd9107170d0fae1f581bca3d7019c62451e9877a18a28f2c93111a1477e25184c4a11f1de49a1425384a61e3c84750958d7a18aa847c005211e1f9c84a51d78966475637492cca2b71cdc3c2508fa11e094c04d80050fce456a8b4c9b1204d456e2d793430ef2481289fc9b30f0944f699a89b3276d44ae1e881bca1fb1cd43c25055807241523a0c74109c9423e00285ab0fce47ca82ec4af0499405611e8c4ca01b12049594e5f894a0932129d08d201a423c129905d212618ec80a800520ea1bcc3818e5ea1f725549b98678a01b423480a8253000a44ac806811b047a43ec8838bbf1ae6046c87e9166a25716ac89e4bff87ae2ffa883c6e3049d43f68b5863b225543ee60c85ab23e21bcc8b350918c4e4b5a846c07326dd40be2b193769fcf519c685c89111f5276e2b793ca84a7342c03789db13aa094c02180411fce0012685c06f13b6275412980471a1600124edd08d000a094c023804113b6010c7f3cfe7205d276e03789daa11b01bc9b749dba6de276c8f9852d23cd41f63b282b8a0974b142614253800a094c82550558ade4ef2825c06f26de40be83a900d8b56459a4edc5210a2e47b2129c06f000a094c16d936f23ba16ac8464253a02a094c00289db00de4dbc80691dca02b172c00249e58dc64b32129c2f513ca01bc9b78005014a07d42e980051fce094c806c5ab21261bcc3818c1884a700148f891f321f6094c2cb87e323e93f9e80a900d0b56424c82a902f1fcd40368f8900d21f640be379821d18322ea43618232a02b046c0908fe693cb0bd4037936f000a27948f8852124053c1634c862c9a17342c8f8851723d5342e295851f23cd325e39b902697e3) (ReplayFast.packedGroup 6 0x227c93092d3136e087c95587650a7a0344a33925128aa052c932421f914a4dcc0679051019a014486a88cd00063f843b7874b286a4a9c9ee85ab25261504a17860126f6447403e863522c2075433b40d1a4c226dc8db921b00063f843b2853d0f09033e0668051236e486c86a80031fc2033c955876501a242449578735255214f4a1e4197a7de0ae2068d1b72436000c7f080cf25561d9486a85152846227c969805928ce49844db814b01a249920c9c71f28dd052e8db921b0eca033402883d722c21e1409c87310e721cd490392af0786189c156941f257a0602068d1b72436000c7f090d5019e4aac3b2942324a249844db9456819f43540c980cd2552000c7f0814b2526149c8db921b0eda133c3a590d5022202a40178051028e0a1c02c8f731eee13ec2b394231142227c456888b25a64f2406880cf057223f44e5850508ee0d4c1aa838b0c6e221c45f414b8e960334466876f00a21504a17861f02961a6c9bd911d00fa19720a5c0cd0e9601442a0942f0c4a4c0c466876f01763dd42d090ad223a1b7c2f44135806214cc2a440cd80063f8486a92ed24a244a409a80cd096a000c7f0828124ca077c8db921b0062435402c808b114a498477189b7032e481c0a5927b05d24aac3b2853522b5052e029814b1111065e4528ee300063f840ef83a90825052e1cd8412826b49441c180cda252000c7f0828124ca077c8db921b0062435402c81970e0e1c2c0a592a70232022c450889f27064b4c15c946724a20d441a9835507a60e1418d80cd26ba481a066c0031fc244a401891b724360a0493290d500b2077c08c808b114222b41438f731eee0c6c19b905101520344066888b0ad215c410f8135126e16b4347414b832e1c2c383912900063f84140926503be46dc90d8031050e435402c9251189202444e188a1114a0d44456938326e60e1418d935d240e0cdc14f905101520444066888b0292052c5f792a9110619ea9aec3a9052d3126928912900063f8414092650062435462492ab2716228444f82e927064b4c90389d307520d449ae4c4980063f8429e92a8832f44a40018fe1050249940ef803121aa01640cb92ed0115065e8db921b032e4aac3b2912900063f84140926503be00c486a8059113e498496989b7189245849cb89c125254e5e466877900fa4ed43c24197832e4a9c928912900063f841409265006243549c588a1113e4e0c969945306a2274a9c5c0031fc20164976938a93a746dc90d80031fc2435402c82b9056a1db41eb929322c215149d34197a4a2000c7f09397050249948db921b00063f84894803121aa01640ef81190116227c96988a12706274c955945306a20ad499a85ab25264aa42a4927b0a82302c1748407032d514e1c282e906364f1490349d380063f848948031236e486c140926521aa01640ef8119011649844db87650a761e12140c0031fc244a40189453255649448db921b255214f42d288a12706435402c889f25a641f41a891cf28b2000c7f0803128a64aac8db921b255214f42d288a121aa016444f92d320fa514493089b7114a4dcc45188e903c21d9414384b50dea1e1433d828305021c2c0a589d2a8b30e14172831b111e481aa28d45121a9515e3c294558e720b9490342858eb20a12a29c2f324a1514600192ed1fc14f7e9ef829c930f1d144c341938a82152c0c9535180063f8401a860126a213923f9c7f30731510e4be8642a36f46dc92846558caa4d0aa0fc75900a613fa059c0b30e1d0c663cc8318a36f46dc16e92aaa36f23343bd90d500063f84a21941f0a2a14a48db9292a83f000c7f0805905a2481c019941ea88b00d40485443a8860b449035443919a0da43bd8739287e4a4c1b1807f288104f609e850ca883100c9a1543fa4c226dc0018fe10a52409aa1ed03f284700bc02c9422a87704e41dd817ea65b4cb4047428580a650ba0c4c4cf050a016c01789b3136226dc9c193c924c2223c2828091011e062405e888aa07f498481f541fa5da023a0cec53f03394c169828090a55b1cdca0f48cda55a23343ed92aaa873189c95489a7255d50de172936f24c923364669250a86b1d2c2a5819ca84b0144848419d809a0672a0fc4e527961ac4a09c5ef27f715f44b08932a7e7272c95453dd80064e5c7f053cf8e964c0a9d7d35124f54eae0018fe100660bb4903539f80fe4e429c6c3ab27194e2e0018fe1262a022a466d2ad00063f849c088cd20a200bc17982dd24ca486c3b3938b0a2a4e7c86a811106ae0ae447d9261011616cc0e9929322c24e9e03e937aa73f000c7f0930d25264c8495393978a724aa29c5c2dd2436000c7f088cd20a200bc9c0932d27154e4e3a293caa7174ab43b380031fc2023c44f92d327154c863b99320a6cb1d9c017811126c94e3e25d91cea71b1d0c14e49db8e8a276a9c5c7cb05714e1e2b0879aa6ff01d4a05440fa6fe103a9c0c0031fc2017416e921aa6eb1d9c15c529f83ce473a466c2f324ca4dbc95682dd24361d9c0018fe100ba0ba490382f324ca233415c929f06a20d5c8b0937521a923360018fe1006623ec9308091011614540ac88cd252505660018fe102b21474026927a919b000c7f08773119a4bb486a537580ea50aa9aed35d052d4dbe00193151fc14cce3a19332a6cf1d9c02e811926cb0d5c0479361a7c60ae29a8c5332551))) (q (ReplayFast.packedGroup 6 0x4adc92842498f0a1d9490d837328820d8a07dc321240e4aac0018fe10a0209240168035006200bc93d912920a21d6407d9439285e507c2c6855881f74aac3b180031fc214a4124802f20a219dc1a880cd015e26dc084807501f6458233bc0cd00063f84124802f20a202bc01a927b09aa00c4894802d255614a43b18321240e0a2446686770a0a25544ac903712e622a483e921b00ee0b4c451802b24ca0f4409c916103a64a9233bc0cd00063f84124802f20a202bc1909207006a49ec26a8031225200b414488e9005604e433b48e9819a01d433bd33d22c109260018fe1255614a43b18321240e19dc44f93c927e6092245fc31908c9228e03b929684934aac3b180031fc214a419092070cee227c9e485050c6a45844518248915b01d449681c084934b4c90d88fd07a2033403a88ad038209241258876915b033403a80212531228e190920705a2494233bc0031fc20fbe048943724a10c8695580cd01da23343e380031fc23dcc7bb803307de4a4c02f8529064201dc90d86370cee024231bc7390066228444f938325a6223c14e907d08e20c1c31b4677819a01d496291608643000c7f092ab07de4a4c294876300be00cc066867720a2228c90d832111d623c496993c924c223f4282870b0c6a070c0c7912b22c1228e0018fe10a52494401982d924ca228c98a870a91471ce4a1f467780060a4406688cd015e4adc17e837302110fbe14880cd119a000c3bc8079268619dc82880af256e0c0c17e929706e61d041f7810f0dce4d2a3a0d29706e606d40874677919a1de40668079276a000c7f0803324a219dc47892610e164dbc93282d9243601749964677919a03343bc8079276a0c8433b921a8e17024400480008cef03344668079252e1de4a204321a556000c7f08033111e0c741908739053a233406680ed0f8e3dcc7bb805d0c6e23ec930932c8c6f1d9402e907d28ce0e2424d85708c4b0124072460f89661ba443b460788e20e242d6c49b060e15c645d856992120d7a25cc76d0066017404788a1113e4cd49c192d327924f2c27293c5053a23f415c85050abe17bc30384710712126c18386d909c50b3e3708876850701e44a842818062279c41482ce83cb071c0f2427f8c1e1d0211ec5bb043f226449941e58122227c9e493f281f7255c9f940cf8eca1e12066c21f00063f8486a8059019e49ec01a9451011e49844db81e5019a456c95540cd80063f8486a8059043e033c93d803528a2023c06688a1266a03ea0f2c0cd043e000c7f090d500b2033c93d803528a2023c4509335236e486c3b292ab01f7000c7f0803510924aa4a0492ae819b087c0018fe121aa0164067927b006a5144047889f25a622849c191b724360a0406683d128ce0ad438387650ced03360f2823d019a16b496686e90b590336066823d02720614932821f00063f8486a8059019e49ec01a9451011e228499a91b72436070c8e792a928124abc312856926a218dc38583d507a603eca28821f00063f8486a8059019e49ec01a808f114623a4450933528124abc31280cd02724d442b48637236e486c93089b7110e4aac4529373113e4b4c3b682b32526274c03e92a70de609fc33c823b0c6a070207dd1b72436033c93d821f00063f8486a8059006a514404788a1266a18942728603114623a444f92d3099a03340a382871ee63ddc15c83530dea09fc14180fb097215c2443c765276d1c2e10f80031fc2435402c80cf24f600d4a28808f11421894140889f25a64e0c8db921b056a253433bc35124a2514c955423d8006081493291b7243645841eb80031fc2074c0f290d5239e093480a41e5a4ca000c7f090d5236e486c33b91cf03ca12b4385916107ae08f42598c4c8e1712b433b84b30b5919de00182050386499410f80031fc2435402c80cf24f600d4a28808f114623a44509335019a04e48e792a928124abc312856926a21bd431b84bb050518de066821b0c6e0602140c4a7050116b60668139043e000c7f090d500b2033c93d803528a2023c44f93c9236e486c0db81bb00fa18d4949876d0a0915a6312821f00063f8486a8059019e49ec01a9451011e22849c1856901990a060018fe124ca473c0f284b5043e435402c80cf24f600d4a28808f114623a44509383266a033414085ad02721bac141821b25525024957862526a218dc0c08569873615a231bc0031fc2033c93d8035043e435402c9451011e228499a93cb270603340278049240e414406593c48b5b0334a288281027206140018fe124ca473c0f284b5043e435402c80cf24f600d404788a51dc6228c47488a1266a4aa431284e5279610442b385ad04360a0c37985e7254d1896067927b0e8a1cdc90392ab0c3f0ba492845ada36e486c1e983d5019e49ec3018601043e000c7f090d500b200d4a28808f114a3b8c4509383099a03340a382871ee63ddc209839b0302013c024920720a24f1418e8321015215c645f8887111515a614e83c3240d0a068e79265236e486c86a9161080209341eb823d1775087e0018fe1275e033e06792a882971ce4019876500b2228444f938325a6223c14e907d28ce0e24238835306aa034638688ff0655033e067905121aa000c7f0814b255650d4953811927ba03420a5c0031fc2435429e92ed01a303440018fe1253e0002068d1b72436000c7f090d500b2) (q (ReplayFast.packedGroup 6 0x52fe3578273296152f625581a7049952ee37381a9049d52e62db94b7913226024d5c6e703524d2a45cc8b9135552d63aa9425285e52ce06d8238865b1a7c34d865c86530cb421f8328a96311dc0628226a95f52a4a56cba704ba2ef2a54c27304ce32da9e8ca7104e628129d5c6c9101e52a298ac6b3100621849e88ba898171b0c37f4ba98bde19a430a494b8d6e252ca1b43b797520edc60593ab26294fce36793f2a91f1b3ca4754ab8d9e52a62478868a94f05a41e554a588d650e2a51c757055952463679490a94312c4a37c8330dca21da3b4c16b0ed14eb6243946e98172ea41db8c0b2759527e2f78930a93b0afc20053ad97524e2c9d65471908251c2a4dc16b0c5552663618f728c07180c49853ada72e4eb467f54978dc252562588878a9271b0c972549182d2523a463c6c1118d523e24792b2a91b123c98e85930995302e12c825b1815522e2538428a9131b044354bf190060ec25d4cba9076e52145f8948789024b3aa42d3330e061afc2f252ed89061b049768868a907120c18e5481a8720d7c48388fea8ff120c95b547d890621aaa3dc4a328f3120495b5477890250fa214c47d08521312a3ac3070f4e032c1955471835e0ffaa37c169046151b61af89110b75518623b8c491006236c4f19436a8af0c1c068535987e601ec9ac545388fa131294fc70d11fe0c9a93dcd3d06bd35d62518d71885613125d4cba91acb1204a294ba997520eda6a6c83510ed2ea694f825f04ae2ea269ec8e5121d34ae240921a99734c4c1144bbf8d7a3dca1dbd27b1aca10d493d8d65099249ec6b283811a7a2efca308d4d28ae35dc1db8d2b0f4a11e493d8d65094e21f42628d7509021b8465c89950d7603146b8943902aa51a648292b90451518693d8d6508fa49ec6b2945b894e1312a2cc7570ea621b2a2bd27b1aca51562419453894e514621a84c4a883120ca1fc4a30702131aa1ec6c7090640daa1cc307065550de3d586b710c14fce247886aa7df123c11a527ba4f6220c6ba53dd828e184a9ebc55f0af94dbe3a7809292f3224438943b792f20edc9b78d7504fa2efa9b7c3b712f249ee37086ff0d8221fc6bb4c518f261d3c3dd4979876e25e465c8d6508fe129c2628bbf04d610dc6284979876e35941db92a718a22efc13c927b1ae90ede1db8979262a4e2c9b753b58abe24c29d7c29f07894eb643f8d0ca71f16842ce8751285d25e612d8265271e4eaa44ec89d12f14eae132826918314e5e3609332a71f2ea49c5c6c326654e0624693738d8221a29b7ccff04b2302a9a8c87d1c914cf60b7862ca6671b8437f532d8f4615da98ace4704ce302a986c91d11c14c162fc8144a5371b7494d52ed894e1b84262884510ed4b3e25392b6a58b11fc95bc43709894abe253847f2556131a5f8cbf104ce09745d44bf197e23062955d31d0d9e0cfc43552a9853e0f1a80ac47f06fe40521dbc3b7254f10dc952c38309914a4e3608f729933157c2dd4c3b80ee00aa30fc43709910fc62f28702876f11fc949940d172609641338c3b1932084c30f86c3256611fc25386e1066221dc26287f702760edc1f88398a53f30ec12c8b92a53703f4123529780fa4d62949c25f04ae2ea41318c1924f71b0c95e86e10bca1c0293cd3690b754996250841f0981494637192d8a437128420f84c4a40f1df488e51cf829a08928dbc45f068d45f6260845b068d458625384c68d0f1a1c2be51298dc2265286ac175256542464088868a0a325d43085037901e21a280ac4a3098d3f860c783e29eef0e243864f738dbe1bfa626c9550af1312623886b10196274e0aa8228932b1af437f4911922225ba465c8cb03d925564b088d6929b24e44f0494b93be25842be48cb916e232a496c2bf06e9233644c85b68c3f1b0c99843218d86501a18ec4a1083a1312124c0c901ea09149d68237916a238a0f2c05d0a4e1db404893d70a0903ee0fa8236819b1d243a592788007233406680fb07de0a0c94980030eda486c16e92508007000c8b0925102b3233406683ef05064a4c07d82dd05e6079490d9265113e4b4c4ca40038006187c0ac88cd019a0fbc1419293049203ec07687c71ee63ddc03a83211142227c9c192d3278a0a74238925105ba0bcc95b921b24ca414447e82b9073a0c741ea85708007000c894861f07de1d143a1927b284a4aba190d25103cb252c0ac80fb05e60c8493240038c3e056446680cd07de0a0c949824901f6000c7f08f731eee252c496926505c2486c3b681e5129a4a6c982494d925a499430f933301f5079646680cd07de0a0c94980fb125a4994170921b0eda252c0ac8249000607947f0492d9296187c0ac824900063f841d481df012224b4452494b919a03341f78283261a4a4a496cee3271e104a30fc0fb0c3e481a0acc8cd019a0fbc141929301f6000c7f0802d006600d4018802f2756481c93d912920a2499414482d709aa02bc0ac921b255226d48b088e980ea4b3a33bc76d05710fbe3c780fa864309240018fe126de0242124c0fb2702494207dc0cd119a000c7f080fb00ae016c02e805f22c2486c8be929281f703ec94988cd0ef2033403c93b50642481c0018fe10cee4144017824924c20fba124d2ab11d249ec39b80fb252623343bc80cd00f24ed44db824891d303ec94992ab119a0334141853f129519de46680cd00f2) (ReplayFast.packedGroup 6 0x26e60658bca92b349844db915a91931d4446448f580a21f12464c58b01252126424877b0eee3c52424cf790efe3c4a3c0c05f0a09188e10b8213009e05ea16fc3c30301016e3c993e680ab087474e80551e463c8402d8f1705be3a0c017853d03d61c2c4509261266a4e0c4db862309aa135c78c8f1b0ec64eda311c7811e321cdca048887276e1d847958f090eba1d7c796874f0fde0a2c3118f288f03085c10c939510923bfc015873905161e143b28f0885bf015402d82df07e70a2414582fa85bf3c8402d82df1e2e115c22e8ee709820fca16fc0551e463c8410e94dd0a620b7c4ac43f383d2085c10c80a307e6028401543f3842608545158a3104b6290a05fc4d509ae155a02dc4391e420154791821d042e085402d81b9036e0f441f983f51e123cb405f878129c60aec3b0805d13663a0c99a94ea817f1a8434e865909ae3cb43b28635042e086410a895900560a2477f87390576232403189731d5a505c15b405b9e42085c10c8ed100b623d426a80bf00560a2c78448f5842e1a5c35082191e32061c762862b0c16072c5278a4b0055061e10b82130d2e1a840bd91e902f102fe768806700aa3c8c3b2821d1e42016c4ac8e9d08c6085c22b8213043213549ca802b068a3bfc01b8739017e061c0ea8e830a8623d478d41879466289c06289ea817f019c1438213042a29144f48a7715962aa405f818703163f9a4acc5150a6214dc4a9cf191e3a01a63a8857280b73b4479080551e463a7402d8f0900d21e0629e85311d060b7e0238f1880d31d94a718e9d0f0a00b44d989b7266a4984a758e8303aa1c2a02dc2df00d23c6c3c08f23005a3b4434e86a11d0614f40ea805b1e32254c32e934292a71c2c450933528122114795405b80b614f4a71802d00a6014477f8ec513ce22849309383136e0a741d78f2b0ec2211479644ed8f2621e2034c02d1da23c8c109869d0d4214043b185250c76272c034865b12a6256499a88a929d63a0c0ea89b9188202342ab84ed018e3272a75c04700863c644a28ec4a9d31c743df54e38e6e1ce478c80531dfd1d863b087849093014c0288eff24323b122b9c58b09f5015674e86a3042e1a5c10c8055109200ac26a8f190ae63c742ce856f1e423c7434e86970df61bc45ae45739d3a086410b8055109200ac26a8f190072135c78d8727043a1d1c23184571e421464a7183451dfe1efc3a285672796251c4a793c9115215cc74188f329ca3cb44238f168ae708542a88572a9cb017ca3154e389ae3c6c26a8f191e4200e428c82d705da0bbc7848f171d0601ac9e3946383d60242424c055043a0a2c78482891dfe115c23183450e521d1c10b821308ba1a5c23087bd10d22124421880f10223c5c1fe8f2d03020f6476283a915ed50ce10b821928c54f1e29988a1113e4cd49e4944711e63cac4218f2ca6b33ab42d98f28854316cc7564055a9c63c64016821d0e8e118c22b8f2129ce1e4c02a8e83008a010c1a28eff1d8a1efc3a2860b0ace139c4a7889505ee00f478b4055a9ce1dbc10e8747002a005c3c9872f1e42538c78c802d1d3a14cc02a937d1e36539402f85331142227c99a93c9288e50cc79587ef1e5901560408f211e323a7478e93c726b21efc1508054a6b3047c299802d042a013c77f89db129e22a4385808f038607ac0ea805d1e2e3b449ac8f08a9cf1a7422e8878a9cb3c8438581e71dcd538e10e846308ae014c1a294e30e8e13b42a585411e3a3c6c2d480931e51538e0238e8300a21a5c35094e30b16020c14c880f0c59538e7908f1d0a72537610a8573876e3b9a10ec5731e4e3a7410e8f19008e3a0c79094e30a2a149c29e94dca9c7011c74180511d8a3c840f080531dfe00b4781cf030535087674e8f270ae600b439e821d06463bfc022804f1d063b14790853303c204d44a788a90e155376a718f22843b1a5c35184dd0b463a7479385750ae6115c231834b043a013c76284dd0d2e1a84a6e8f20a89f14cc790421d8d2e1a8c26e85a31d3a3c9c2ba8573005a115c231834b1dfe0874741805529ca513c1de886d1e56217c6e254e59d063bfc2ba873d053623c418193852796145428e94e3a6f63c6aa27c5750e7a538c0e181f71e423b44773853300b60474a2793caa9c715d439e821302fa1804273894f112a0a6a10ec213199e010c762821d1dcd538698f8ebaa9bf0edc77a54dd8c56182c6df4f0391e249843854acf959e014c0238e7e959f3a140228f029527086410a810e8ae7115c231834b0d46085c34b8219042a3c9c74e94e11dfe0c8c2b985a309aa00ac145872315263c24a6e829b1e3623ac3b6806b25a60ae41a8810f01fa3ab22b9ceff0646085c10c8acf0ae615d478e8f1909aa00ac145871b29be13eaa70ce9d1e4e115c231834b0d46085c109869704320a249ca802b0b463c642ba8ad114fa031450853bf88c611749df4acf842e08645678ad10055537e2a5854d05f953769b685430a820bf2a6dc18d0481206e36384891035018631c8061286552a613e94a8a9b30b041619342a9af032c11354d589b6135c32d49558b861aac065822712aa5302a69c91d127d53463cb86a4a99f0a341458374a99b1b2405b86a4a9971abc8e754c9a63a0124a4754c784ea09ec5c241b3836206cc01554c58bea18aaa61c3c32945530635593d6836b12ac37381b52695))))) (q (q (q (ReplayFast.packedGroup 6 0x334046406183220ad40228501000e155c7a2804f1d92182c74781e100be00b428a88a1266a09fc0308f70832308740c88f6a80c3210c0308002843b0a240038f45056a02a47ac82170d3a1a5c3508219043a3a3c2a38f631ea20b7c7b886290c122aa4311809903ea00ac76e94d523d12aa60548f59056a08747478f63000e3d142a38f510ec62aa216fc2b501523d6410e8e8f0a8e3d443b18f63000e3d1416f8aa982523b2216fc21704260f0c0518178843b001c7a2873705120ad428a82170426086401a821d1ea2135c0158f6300ae01f41408edd1d92075404888a1266a1394a23860105be3dc210ec00701021e0c15a81898a02155a09ac3510439001e0548f59000e04d4753400781523d6415a854d1d1e3d8c0c48ec903c2001c7838219042e4e54017853f1ea2017c2a58f6b0ec6145410a8091113e4b4c9e48781139618d476e807b1e2223f479383d105ca081c0dd4189800e3c1c02980a91eb20ad42a68e8f005e14fc7a8805f1ec6152c7b58515042e084c0c4809124c226dc4d38f7107df189c16f418980a602a47ac82b50a9a3a3c7b182170426070c0f5817907763cd2003c0a91eb20ad42a68e8f005e0fbc764805101523d6415a854d1d1e00bc1f78ec90a963dac39c853f1ea21d8c7b1851504262aa47b889a7136606244e093831dba070c003829c95530fbc76480a91eb20ad42a68e8f0a963dac39c853f1ea2085c109862702f6070c4e043ef81523d6415a854d1d1e152c7b587390a7e3d447b181e113810ad60548aa91eb1087696982b882b32f340658bf282974b549e24135809a16349fe413388c6115c109821901c6039c025834681ff02a47ac94351e8a1d14109821901c2012409a8ec8819b047477a40a981fe3aec06683ef01523a9c02681330a8601cca7c413381523a9c1f7804d09aa03fc75d821d1e0e39dc1048e8f0066046402c8133141a3c4415a8f3502b2023c450889f02964e0c9698f6b271a02542b7cf7110863dd215ace8f056a0fbc26a80a91d4e01340998a0d1e223a3c2b780ff1d76016408c821d1e0e00cc73b8209011e052c1798f6a826703fc099456f843a02a475385c108c6115c2b74a0d842e0864145807f00550fbe2e086970d46166c7a280ff1d76087478380a91d4e0fbc9fe831b00823a3c08c852f00b222be3a2803f0b5f4f849e240ff8b5e3c9c10a80ff0e230db408540ff81fe3d422d7c0a91d4e170479383ef0432085403c837d020915be1a383ee826b04d47b143ef8d46084c34b821901ce0384026859a843b02a4753804b04260864793833701c106461748f268267033475d40ff8b523dba054c0bb01523aec0c880ff07de3c4207fc13301fe3a3c08f80a91d76170405d856f1ed616bc174821c8b5f0174157807900ea0bb49f2456f81fe3a3c08f802f00ba023c4509335026602a475d85c10d461a5c05d85a1042e08643c190551e8a4e541a780790ab104ce07f8e8f005e047c0548e7704123c1c0998f6b0a7615bc788805d0fba18dc047456f81523aec05d83ef80ee08740abc36729dd04ce0548ebb017604cc78882dd00ee0152099cf0702663d140ab819181fe056615a8e8e82af03fc747805d005e047c0548ebb042a023c44f92d32792537c10a85411ea23d8c3b688fd02ae141415c83d11dba18d41a888ac826703fc747802f023e14bc4ed8f27129e0b744548f11022b017404740ff81523aec10c8215259502a62e086a30d2e02ec2d08217043204540548e8f0b5e16ac7b78f5109ae1de403980ff26da3d142b780a1141a00aa07fc073008e3de42a1871b09f502a605d80a901fe015403f80cc81ff03fc79a80a9005e085c10982b505a20b74a118f071ed6228439c933527060a744ed938d24320e6c7a28f711d920144313818081ff0b6405440cd8b563d42054c2b528464f8c054811500b23c440c88edd050e00bca1188a1113e498499a938301fe26dc2d58f511e4e0fbca3392170e221dac7b5888b02b204cc4238ec91e6a03341748f06819b17043518697017616844ed938d1e8a0334028930287df0f5c15983df1e6a05644238f6b05ca4aec783419183223c4215ac5391ec506460c881150b821a7434b821501fa3d8c77a86fd0de62f1a0c8c0590b5e3dbc2d58f5100fa04343bc936d07de14543b59361284503fe14388af25a60ae415a80ff0e22064400654f9a8664db2a77c219042a01dc087531584260854a778213042a4c52789cbc704ae2ec276fcf531dbe3c4ca0b8f64a9ef3c8c2948f1aa9eb14d429e8f40a9e353c475854f3845a2502a78c5af0b563d4a758c6a30d3a1a5c3508eb51d7a16a475854efa9de2e7c1348bb0a9df09d412d8bc6a7cb3c4476e8f511e6a3d643b6852327c953b674394eb8a4a3a2aa61c779138915ae2b58930a95f20cc32c541783aa18ec0f253d99dce015474e811d02263a0c0368eaca76f084c10a89f513f6096c5045315a95e304a8add31522b6146c2988f4ca62b3cec7a185251e81456e8ad8f4e8ae71d44023854d0ae547a631d8b66a2b714647b04fe782a24c527bcc21704321354023802a9527118c22e8a929e5716ac7574f15900e1fea565c80710d12a4e1bb8a9295531a7434b86ff0bd129de02794c2948b017c9ec88f294571a7422e887693d327a428e85331e9927a679d85271e81279e743851b1d09) (ReplayFast.packedGroup 6 0x254a09ac02d000e04d479085390a663c745548f18826b3c840c380791d5a117426b802d141a118c1ba8f0900ba015c3b98007026a3a749b2819c826b061c03e8ed103aa117426b802d141a118c03c83751e12017402b8773000e04d4048889f25a623cc0cec9c51e51061e26b802d141a3c2402e8057000e085c109821900aa00ac09a892b05123c6477f8745289e22a479081871da2075404888a1266a4e0c9c993c50ace0b220c3c28901020be47908f1d0d3a1a5c350818703ee18ac15a8ee70dfa1bcc5b441879e42085c34b82150372061ca628ec5056a0784525402d801e01540268f19289e003c02a80491d8a012c77f804d1e32015c01682e11e2e230c790402d8ade3c6c007802d00ae0204003819d1e123c7444a8f2926ce4c7c75648958ee6003c44a80548adf003c02a80491d8a012c77f804d1e3200b400380570e8e017c4a28f1705c215bc7948a930541251601e81df250223c2457c27504d230c23f5c25d187115be3c9876f0fd61e4c00a801708ae1a5c2b74895802a005c3a384570d2e1e4c2b787eb8f7603743de403d8e8a00f2282c505171a053c5d2450582aa05445c2419d801e015402582170d3a1a8410a939b05f210e44238423036e197202bc00700ae067428a859729ea067402b80070a2a165c457419d833a3c8a104c59927f9067602b82090a0a1fac0038f191e3a1d440ce47eb8fd6141402b8f091e3a01744548049112a3b12454c191000d1fae10487eb00fe4c7c75681171dcd22561408f208fd7015c10484d7141a012476287eb11424cd44a28f208fd700040ec8ee68a0b141402b804d0b82020410a8ee70ab60eda282c057112a22a4003821304320384282932f0fd522a69fe8056912b015c09a80068413082402b4849a7b6269a104c0070426086478d805f041204d404788a124c24cd49c189b70a0a1fac07494e3204d1fae2b385930b323c749de8f188a0b001c18d8343111e3bfa09ac213043204d2104c05f000e084c10c8135000e084c10c820901c6064407085670b323c7418d83431e324ef477f894f112a223a104c7631cea02ec1048213009a012ca718f191dfe1fac073831b111e23ac47893c9270a14149e5855f0db2171c95647eb800e164c2e98f1c85930c6c0744135805a00d40198f191dfe16641a180e880af015416480771e120b2409a88a929ee3c8c753805500ae4f64047889f25a641f43e5805500ee01d476f4135915253dc16480070f26015403a80771152015c9ec81350fd63a7c7868ed7005e023c44f92d320fa4a841a880611ea91fae9ec805500ae22a4164807700ea001c3c981351d3a001c3c9802f011e227c96993c90fd63b3c83e835100c23b845228ed88fd71d8c0038793132e272c784907d06a201847b441359e9e3a947878edb005e1db44cd808f1eda227c09a8060859322a41648f1a8adf060c51542c98592015402b93d91e4614a4747807b0ade00bc047889f24c24f244db8ead00aa01ec2d585b31da21d8c02b82af000e1d4c00e801f08ae1a5c4cb89cb1092325c3f58f651e823da43c9858b17fd1fae1578849000e3cf47ad8f5f0f2626743f58f5c8adf1d8c2948e951d3215bc44f93c913963a8a747ce8f1d4f00bc74e4e8f9d5a14a49ec845d08c60dd400385b31e521e4c0308f2d148a3c8273bc73727952ffe0c187ba85930154231845d05920b041ba42c980aa020417e82c911522ffc4e2800697ff4d6478d48a980aa020403f88a905f92aa629f806891e71d9c15c83571d5922a622e805500f2118c03f837500ae001c45494c3069e3ca478c8f091d5a3c8c74e853526c90d3e29f834e915f3d0c2998f608adf0004a11856e91533c8c3f38f1c869f162c1a747618ef21f4a319c419086206ea311c77b06d227122b7ce9b039a3a622a4c117023a3a522a2c77128bd09fe13f93b6897312e412d8269151512e653a825d168109fe109821504fd0b7e5538a6504ea2af215acec50c163c6213fc27f154e09c4532427f84b2099453a421d84260854a5493148323164c9fe40ff8426085450d80cd950e096455c40a9a8024f045c2408d88ae1a5c14c87bf0e9e21a2030c7770fa5001e15a80a91eb2023474785471ea215447b580071e8a018478387450a2a18cc15a80a91eb2023474785471ea215447b58f63000e3d140308f070e8a00fc28a8217042613942a486011d92010c0c0839b17fd02367b1808d1ea2017c0038f4500c23c1c01f82b50a2a033476e81d501220ad4040808d000e155c7a88f450a2a228444f93352792511c479856e819b0ad4040808d000e155c7a8805f1e8a01847838745007e145473b8209019a12e404788af1e22228418d807b266a0b7407f8054819b033475d8075263d033608b8ef4811b001c7a280611e0e00fc15a85151ec60234066809103ce3bd2066c0cd1d92018478380a91eb20ad42a28f6b1ec602040038f450e8a00fc28a82131142498499a9383136e511c272829d0ec23dc4300839b1eea05f40868845040903360548f59056a15147b58f63000e3d1428a8281011b015c02c94e080c3001c7a282b50a2a02a47ac8191008a013c7478ec900c23d442a28f631ed607844a2808d129e22a4000406180c23d8a046c191008a3a3c007804b1d4e0444a70406183220114747805f009e3b240258ea7005a0ad428a81e100c2)) (q (ReplayFast.packedGroup 6 0x1e2c2a44f199e06389a78bc6db04893c4649e88b70aa93c3e3e785489e1b03b49664f0981ea062c11f4f078f9e4e1a781c87f1c253bfe07b82449deb1f1c0754ee181f20d7a76fc4871ce93b760ca86db04853b6e0b7862e9db30a9c1814ed781c2327c18a892c9da31aeca584ecf89d61d6a764c4e90c5d0b363978839059a0ff2762c45f069920e641788390e5d3af6064832a9d7724e44824eb1920e24ea756c4872565092624f82489d4f084ca66495588ee2552752c05d28c53a8e29394e49d3f00dc78142818a620a023a0c07b0e8108ae008822a941b1d5450649878da6261a087c25f021d3a7625694709d3711d47f34e998b865302749c26f29953a4613e94c69d1f1b6ca6d4e8d891a4aaa744c473239d1c2e017870a9d07121495445a58a7a16924edc03b26b9252601b89da87d704fc1f548ab809a5072107c20f115504de10781368fdb21644a4421190b21fb2056c211015930ee1be8c3a9d0311dc60b49478912251a44ac47b112939fe03b93cc843b1bac10e4e7d807e4e4a33bc06b0ced39ee241945a8cab1de432a40fb80de03ea73cc479286d39d636490d499ff12944f24991842626424c5c21513150f9e240823487731d4c1f3413b877204ea129c75504a5329624194889113014c4444653894e4c443298876992f12944d54c3b89621f441619316982f1ae4a6b4bff8d72234ca6b4b698dc61bfa567d40729920392554d2b3280e02bc9a74a938d66053c23d8224948b1b846524a2b88d612f2506c4f70d9a52d24f3c6b52961155635c8554895712ac1c781a7082e20d41ff499da332090a4cdc245046e04b24cbc6db031a090a4c3c66525e524b6254892c92a71a4434c88172679253e0d384ab07f5251e40888669257120c479c4a5256d22a61bb8379015e30ea453c485085e0a7c8db92a8912b1aec113480581ea234446b88b7258e241c45a893d047e04ac25e87df07ae0d823b9c63920d51bf667f80c71c811bce2ed812a8d4720cc427464d825622c445992c712ba1a1c122456f8f72132a2aac0c7044d153e36e887710e6124c3e3927904891526418945c89cb12cc12644438896125422184bc889f125418384bd089e110e1e9835887cf012c1a182ac87cb0f9c22183e48987229c9a542c98db217bca5c8644857700cc39c89c0827704ec3f942a180ba41f213fd3352706261a129c05123f506462a78804830f00fc3a284e4826b01bc09c81f50379043e12b8263176102362a48e9b02223aaa02bc0571d1a023409a8e87021e53b40c89027136626c40c392d31d121f742d58e911cf61dec3bb80751d023a4c9508e7c8323015c7468007011a1c7438a802d0e6e1ce47428e7f067206443df410f826a3a1c02b8e8d29d6015c746808d2866094c087875d030e44fa129c7370e722b3a0c3c08d0e3a1c5402b8e8d000e4cd49c1818704a61efa087ce89026a3a1c0168219042a16a42d58e911cf60db40874135811a1de422e869d0efa21ea046c08d026a3a420c3c58b04fd04d602b87db1d19023651580571d1a04d404682a10a7e061a150c0571d1a3a1439b808d026a145402b8e8d005a001ca61835106d20db47408e7b0eca018c1b582b8811b04d428a80070f26015c746802d1d0e188c4e28e8106da065c73d85ab11d6251c74482531192023413fce850ace164c73b80391cf1094e02b8e8d005a001c18d833f067239e473f8037111d04d609a8833240d08261eb82ba826b001c10487510269082674380070f26015c746802d1d0a279c39b90271362065c3118e80826b001c3c980571d1a04d40c8c58b030f1f9c744413588ae1a5c27b90370f75015e003802d29ce1dbc4e2837d29ce001c51587930e8e115c34b80570f7903fe03a81c080af210c434402d805a3a0c07f80550ade001c2aa80570a2a4ff42cc813481ff026c02bc0070d3a1a8402b805527b201cc037865b01fe3c8c78d8ed11e42061c31d8c16830f456c2b98f1d0a4214dc7a640ff80ae0154003818700e60a8202bc56f000e1a7435081910aaa165c07f943300e601c4036806f0cb6094c02b915b0ede0b2202bc2190426038418d93fd0ace015c10440ff800e15bc2cb855501fe09fc05284c309ae283421c82fa8987001c2aa915b0269015e3a2805684ff15bc9fe80070432084c07087b1032201cc038806d0d4503fe2b7800703220b8c32680ff030e01b416440ff800e15bc0c8821905ee085c07f802b08ae1174261827f1dcd03fe22b869d08ba1a5c37d84c301fe3b9a351d3bf059103fe10e80fe8adf003c02080548aab084c10c834301c108261048f3a80af00fc02b41359dfe3c6401f8134832f1db403592d3032d0b2616486a30d3a1a5c3508f5b1ea616ac75e42c988c611741bb82c88a8b00fc3a293c485433c6c794806d05410b2610a810b29e23ac42d98f46856b01dc9fc42099e563cf20cec01f27d9061e00e801f0e8e1e4c3b7872f0d3a11749cc402d800e00b40ce4135800e084c10c80e301c2159c18d83431dfe1d1402bd3cb265e4f12016c2b51e3a001c01681351e36061c02b874701023c842aa84d5041201549ec8e9d003a00bc2d48a451e5215147964209800e00b410442b5800e00b409a8f1b030e015c0348f1903223c8401a8f1b00be4f649e3808e833b00b409a8f1b030e5372034c54b00d1061e28a851d0a46) (q (ReplayFast.packedGroup 6 0xa7c97e83cb078a202c22c872f10ee21d43bc86e510461c4483f8e631ce55306242845f078a0cbc1bd54b981d6183c2a483130f264b82a5ac14702de089435a8e70840303d411f8185040152ce2e994b29cd3176c7344f759b961b6c7ba54b39e8203dc915464d8bb61ac432654a58fb204aa776ca2b29e652920d2d2c701ea069434482449dd73bb477588baa91303dc4dd5471a89a1552a31d2f70305517e0628ffea8bb174c4dd544f854a0f12a23c14702de089411086b5018a371a770c6cb0d8e3b82a1bc5db2867031c95a541da57604aa9f6c5d302553f9607b8fe49dff042c7a98eff018e3f92731c5031cc54f9e7a08d8aa7cb12f4515846d19a93b862368d190aaa279c6e14eb19b9e3b847588a2aa7c711b42aa4ee19c063b846e753e18d26196a9edc4b30dd24d829e6c06d00ea07fa9e3c2bf07f94f163c78854a783205442a53bf8f524752283c1ad0a0e197a9dec93b276f4b1c7a053159a661b7498a53b389323d0234fc6930d3e168a9cdc29107954b8e24284af275a4b8c06980d90d22262c9bf802aa733174c8c553958d4e4b929c9c31308c90f7624282ab102a0f1a0d2c20d258e241c1ee870c80170694005535d8f4a0c1c1934fe781be3f9a982ccc101ea338a980c3d709794bfe25992bb81da4752940c2ab102a0f2a915d30111c53c8e3ce88608b4f169c281868b0c953ad62e689ba931336647688ce2929f4d746d7486f833e4c122d3c5cd0a0616da1bdc10b20f1021643f8b4121aa3c640428db90f4a0dec1c784ad0b4e37b443787cf106a47a41fe88530f164f9a437c87f1e324354481837a8b4f0e3c74e8e59060e169c46f89091e2e35b4075894f034e1f1c15784e501da0d723e6c49f04890dee59e8b411c5a21bc258837b0fa21f3c8f487cc86f738b443784b110ea38b443784b1010a36e43d2881f01d635b424e86571cb21b6c0ca824311be238445b85a7123a3b44182844b1a0e0fa4109848702d20abc232837b0722028c07f820290df02146dc87a51bda0e14183849b0b4e237c484886f1312183c6b64989893603d411f835907be0f5c915486f810a36e43d28ded060e169c48489890f8e21c4437835f01da03d49668d6c93131e946f683070b4e237c07588331ada3c8c72c45a788f222dc4808ed106563af468380bb1c9e121c0b48fe6810b169c6b68989071e12b475a8fbb0d3a20d404283fd06e603dc7554eb5871e3a7472c86db095a37b407a849f048a238c486883507fa0abc3e583609313169c6b68485168238b424e928109624aec3e387d10f9e174c07b86dd048a238c44c85bb0abe393c051837d053e262497f82f9227e228c75a52bba502169c95d537f842e0e4497552bb861e12c49aa837d262e4bf416093f8a50338b42d38d6d12f237b2411c0a30f1e214417f881510453c6e1ac844b07d125e607a849d090a174c36e87cb0cc2266c83e88e301020c1445a890d137a04ac1b080bb055e0a7c1a682ff0f3a25363c187e88b4f1ba496c85a701d61f4459e8b41042a12cc97583930f9e1f3639788151e351ea608192808ecf0aa40b683ca8b4f12cc37480eb25761e3c051829f05fd0e364a68f2a871705c4a5940ad81f2126c183847910ae082c35d80c513763b4446888d7120e1c3445a822d06b20d7c1c5838d024a0cac192876705621f342d387a9006602b44bc4f1781ea127c78b536d845a235a227c8e5121a24ec227536582163d4c83d536192c64eb29aeced119f54d6667185551bed258e96680af1e9d250e4b18942a69f1ba496c534da59a02d47a74eff9afa1b7477f533d9ac21b746b08f6d04894cbe46b80c720a93bfe77f8d7ca62b3bfc6994f2b8d6e1eac7955303804a041a97cc497093235124d7c9af00ee475296ac7cb1a894b2e38a873aa577228c4d7807b04a93b861838ee0a55b12141c784ad08ca0c4c3e952ab8c1e20d43844f759b5e372c7ba8d3288c7117c22a84631ee14aa62e9812c995332a40ca8c5889d7155c2758558a543117c22a83c6a5030404015527ba6964be40de521787261fea8fec37323a947ee3d28dc2a3d30e4c4058c82a39f1214258913f0a92118414483c68ab7179c2ad46579066195a8dbc391005546d607b907aa3332054426513f890a4bac98583930e5d43562178f18a0fb198424f927a92730c1c23c86b70f56032475e890512723ca21eec35907ba08fa82ac9611e513f9e36682389ef305bc7644e758d9a121c73a89912566262c115816182c200aa7bac195048518969598625280d3dc698591fd08c93dbe157837a9edb03dc6b04f6b893212546b04f61892e3d8277fc4991dfd3da6a0392b30092509a7b2d3a11cb13d8e9d9942925f93d8624a8de29ebf047c7ff4f5d89624d327adc0af25f939961c984649a3334642aa8e64879b3b141e64f59a6964dfc9664f55821641e47a9c0f901ee35127a8c31102113d3e9a592cd00ea04222d9c5b323693d3696484bc809b013427f47098dd212cc307934b259a20cc03a87089e8f00840de4f458b26179a4ccc06d09c9156e2ad89990aa53d0e0c283e289d713ac2f34f4181ee1b741224f3d8c1e01840754f3b8dd212cc43d4f35810a3cb63e8872e876b0ed41a64aa98d922aa2795c0c91e53171c9eb4f2790fe389a75ec7ab1d793c8e07a8f169e4303240954f1d86264e1a78dc855109e) (ReplayFast.packedGroup 6 0x13069a5807525990f7634c934a858b45c483c835723250aa67de90970222404a0d9c77110f5055e24283cb07920aa48db407b856e055c242807b114e0b142608ded167a2d040d98d6d1ec603d475583dc8367121415b84c1167a2d0410a83dc80f70a7c4538485098237b40d983030eea4d6c03b807b049a4b446b641b3890a1304716829f114e37b459e8b4100e241fc64981b31ada3d8c07a818b20b641540db41b383660934a158f5125f906ce3bd829f090a415497586e703664b323bdc29f090a010c020877a836706cc9fa8f5aa0ff229c03882e306c612142608ded0146391c4d78d6d1ec603d483f90850a4a420a453c48509822cf45a0829f05f20bec4538e2d071e0ff41fd8e83078a1dc482a806f0fde1d24021802b0e5e08649c948a7890a130414f82fb0f1e391c2ef918522e2462c1ec85eb232e210c45392a10b264bf20abc42f02ad50de28686a4919711ec46592e8a81724644684f59938a502a0abc383056e37b4a1b8d6d1eb203d459e8b41288e0f740ab8eaaa88f25e46f654379eb250763078835135d3d6615b83831bda3d646b693e712f325e47164f59853e121430780eb0dd220c44e28f58a7cf0e3c9e3c83507f94efe3e38878a75f1e3c17f53018f46393a979c50d29a14bae03781bca55b0adc72e842b25594b8e7dd937f043200b49ec802b0f3a037409952e1802606f296ed30d07d14ab615b92a51cb9473e28a878487bb0e3c741848507ba202c8e7528386060bec8f2c071284147560389282a39f4e4c3978839058e0ff215bc4b5056d1cee258873aa27f20d4307507b895e4baa7b6c66925e5273e0c583e2904b06149a5477ba5fa117c1e247418b9a04b215bc42f04021dec258937f056e3eec41a869d10ed0ade8ba84b112e60adc8c2874110ee21d48cf86e506da0da40dd907b22e644c41ef8f6c8ef720941c784ad106a240c43b83fd0d3a1dec9564825840245d44128973881621fc71f482584021c249b24741a2ea0f3c43f91311c7e062c6c542b789620d44374898b26964b340de81010c6a195c419874106da465c8b8918507b220943b589cf12e60ada4d7c6e9096626ba784ccad1c06362c7848e3ea0ab0e4409c83c49e6b102c71f4eff8dd203ac307934b259a1f1c40f818501da4b72762c0eb23aa1f1c076835e9083210443d4e9d891242425b6cd3313ce360a21fc43f09792d7640b816f079520162428ec507890d0e82a88d68403080474e8489102210c44a388690d221b2ca4a88051022122443486cb0d2252542f384b110ee20cc3e787d10d4e1a4c4a394ab103610c43b387b50686473c77f8b6d16ea2d74105846d0ba617bc06385550abe1b6475091e49d3b080421884b11d3a3c1e1c78835278d3a7643f8e9d1e0e174c6e792f11cda0a642f387a7237d3c1e74e8169090e21fc71f849517062dfc1008fe725c639b46c58f4101ee157c2e386dd11c622d444c812b0b7602ec3e382390d22525274ec87f1c7e125410084b11a4211b474e8dcf018a3c1c45988df1e82362c2e9941c9e0f373c0628b8316fe10c445b8901288e15544f394b11cda39c4353881712a618bc31683cb0eb217dc1488329064a1e741828f070a923cd274ec87f1a4211b471f849504022e0c5bf84310ba63a746c58f410dba03dc46f899b116e0204a5a82069d3b12c49bf84311d3a20543b393be9d3b12c410a80eb0e771f443e7913e840310c443f8201071e1cec411c81109121f7e41a8da310d11cee70184ad1d3a20d424b8e7307fe0ff40d382af1b1603d478b88e3121a0d84326c7c7120508061008169291e08040b484871ec221fc71f8e030c9a373c23583070e764f6c6c580f5034a22c447f812b0fca50e239dc0bb019208e43668e6c8c9b21fc7018169090e3d842188fe7250239b49ed8d8b01ea1cec3ce87bb0f261f7c40b8e710c9a02ec11c869110f211649d7473b90fe05a42438fe71cda380c9ed8d8b01ea176c71f8f6108621f7c40b8e710e7602ec095864d116222d43eb92c7120e25041af823f06c210fc980473b890e1cec97047df853e529a39dc45f275d08061008489102210c44a388690d961cec1c287df100b51cc42a47df9022122443486cb23261f6c3ef918f23161e3c2f544ed87960f243a9845909da1efa39dc2011022122443486cb0d4e1a5c3488693128e10c43b387b50f5e1cec0a388050686208c77fca8b150e1524439884d242e1dbc397482388da089446892c71dfd0d0e1a180e3078e008c01284590a9221da402c14701d6183c25991d50eee20ac98580ed0e5e2a2c5ae846d286e089239dc811089f0a7c1e542019ec221fc71f8d211c0611b439d8dcf018a0c1c1c2820102de511c73888d7100a1ad41168d8b065612cc8ea87e501da26ea100c87f1ec23484701873b1b9e0c1c062846d041638fc21888231b163ba407a8201034a113c47148239c0611b44114e63902a0a9c1e5473b90fe380c690846d1c7e3d8439d80bb1cc652d440288231b15398e69084311046362c07a820111c622d40928081040d208e075860f0f8e20cc73980f90ba61b6409588b11166245c45b85bb0d02089a39dcf6110fe34842368b8316fe208ca5a88d1258e4f9c075860f29721ddc39d4823890a21fc7018d2108da2e0c5bf8431250252e46c580f529824b8410088df116e155473687b10a92)))) (q (q (ReplayFast.packedGroup 6 0x1e9405d91351c9e44e42c79406aa1354348ef80852a12543aa83d5071a0d543e43f8d6caa1b477c03d950b90fe36e2a84c49d2542237c96388b712763b446218d07081628aa042d1df00f60e6c10080851b7238b46b68e470f4a177ca838d0725e20a642f591beaa0f0314a2751df826a11f48ef5465842a519407555058ba604ba18ac31501aa40baa81c495097954060728238a9ff1d343a483ca9b0f063c0c58d86a9fb08dc11f52c3916226ec48b92c2a9f713a49a44e798bd2490a1c6c74f0f790e2e1c8828f1b722d043d4838b1c9e0e3473c54f9851a0a2c1bb54cf820e533aa7bc7530f790b361c7881510160b32a27c0f70ba648ac950541da58e4a8624e8f40a41b012402583caa0471b2c74e4f35801e042209ac42f02690c664c88cd5018e370a05ac0b506313c96367821327e63ef43c980ea9d631b2c26587ad1f79264606290228ef71dec052438b8d9a121c1c543d38bfa1a920b8c48702e2513a153c8e1045713840f841619dbe121c10986cd25e2264411581611d5904d615394f300f64a841c28f55227e04d475892a1040201ec1c28f5501d61f1c1e94eb190fe04d26a6c4ad1a990f4e7b08cad1e6a3ac209ac07b25420a9c72e8db9070a1e94a7b94f901d6183c3bb83851b72121c36689c5096639743d284791bda0c1c42b8f25244e5074906913f28de38b424d83d707a6452494f80d1052202ec17c8135047153e614c9190a9ef4a8403d8db91bda0c1c6b680f5298953d624381710796012c118422f88f20cac1178860a9e72044a5554b9860e5312790c5c71e414d6e1e3846505220c1419349998db619a44cc52a1854e121ca2d4eb58d6e1e8c430407185f60c0c038935a854f01ec75a92a109120a9ca5c8cd510d21b2c0738d13019213b2a5cce7b254137ee021817a854f37ec15392a109123ad403d881b10ce21a43ce86cb01ce52e46e180c709db0e147ff42a780f637ec95084891d6a206c43388690f3a1a4435386cb2972370c2ed80c7262213b43c99473028e1efc4bc82a711ae0f1c45a838f025604bc07a80811a6626bc17f54f181ce401a6fdc07b1b32031495084891d6a206c43388691bf61e7435386cb13ce0d0c6fb54b988ee031418394b929db4db419552a1a5423484a6394dd90fe341aa31c2af07f94e6e3c682fea5433ad403d820b29da12d4100846d29e2125ca798dcf20aa32b4183939b120e0e1477491850e1a102c1c38e3f25421144a6e9462a9e721fca7654f190fe380aa76c07b298e53b2a77c075036d4e6e23b88d111fe08849cd8324a54311dc1e383c90522051c9508220a737051c9cd54ed9cba37b4a238db8a9d71b6448b897b29cb16eca71c68b0c8d3ad640894c71d6a5386683887f1a413ad640894c70ffa01ec75a838513124614a6e907929be03147ff8c9f009201048758faf03be45d2a6fcdb910fe373aa6ec0ed01ea475ca6dcd6d29af21fc6c55429a852003c64f4eb580f60e6c1008e5d1bda36e435d80851c8e03e475a4ff1818e3fc22b6c56d1cf953562ef812ea99b235427081eea9970d7c48394a69d7b11e473c822f1d79531e23e945aa98b1f2c83e53bf893e4b1c483824506be1b449df54c18b8e26eaa5cc47713ce3462a5acf5327d9529e45893eca8c74f9c1578358911b22340485447860e031476892e391ae08b44d452ad855e0be2950d36d064926267018ce31b32262435d847b0f4a1dd646d8774a0ab373c0628d209ec7082c46c432991ae08b4194486d830a07c203dc07b10da4154a554f518dd24bda0d9c76f03653a0e2e391fc90db01ec40d807b10da1ebc3da90551ea210bc14f8e8307960a3c1c983911ec605ec39780430f120bfc3bf884c90db01ec82a8f51090a21b4363842f053e121474183cb25420e441a6804902f5267636d899ca553235c45a91fd81f204aa8c9c30f06fa0d1a7a8cf510402341c216829f00f6204415e83cb1c9e051c35c80c712f2235c4b091930f3a3ca284bc6b5212d464e4a3807aa1ab1ad42369097829e0892842c5db20ff179c8c55055902201ea7dec60f01d61ba43bb94629ea310ac7a84f63802e00a40bd4819890a20643da88669ea3132403d8485098a11642428811128e0ce41e34979818e088a15bc69b01a64dda03dc07b09620ada453c47b0aa90ade21782b700f6129c6f684b31ada12b44bc482d906639622fdc47b25d1055e2fd882d1016485a03dc39b114e43547b18157056e229c59e8b4100f63d4416592e29ea3229c15b92ad00f6055c7a88d6d168238b424e8fbd0f8e0dcc07b86dd0ba63d0446f88e3116e22642dd855f1c9e4af4683847b25d23aac0a392810e753ef603d81571ec63d44187837900ee4fe497e4f51a3fa03aa4ccc5ef1339055e217815690f712747de8f4082af0adc4538b4100f60c3c9568f63262e0dd43e380ed02ae35b44cc80750dba174c43d8e2d093a3d0446f88e3116e22642dd855f1c9e4af46838f51112a1cec05d93d882af01ec1878f6306ea4c5c15b88a7167a2d0424282150206040439d937f05561ea41a3834500921d3c0ab4fbd91c622d47ad4f6386fa01ea7adc0f72551229e21588a69ea3003c00c848505560d1c1a287b701c526661878485020e4c7c9fc8025068a0aac39d48a78bfe01ea43dc38f07f501ee217807a8ef701bc4cc477593c621823b8c0f92115) (q (ReplayFast.packedGroup 6 0x8ac70147eda89e38fa3d0c06b1a1619da0d2c477060e03d424f94a7258e241c0d28f17048a0d7c71f8e730da21f1c250884086130c2466a80ad19821e843f68cfb0ffe21fca8347ff815a0c24a9487a08fdb08aca6e47a199aa106e6608ce3260a52e2184c3092a1654a4056830908363664a8584a71a6603d403d8da51b5e0e2424e8add15b211ec35d820b10ae1f2ca378f751b96237c47188e5116e276445d890d112a4ba4185830d06ba03040a482b3056222442f888010ffe1c4a2f8c8610f421c4c41085f10fd9106e43f83091b72106c1158db888370c246cc80ad1a66127c07a84a107a22b7456c807b1b4a11ec41a946f0f9621dc6e586d11e2e174c46f88e3298a266c45b890d11320c2c44a92e906ba16f406080090292342c47e4309815a0c2425a8ed111a24b1c9d9950e861302b4184841b1ada541c716441b91260e0476888d7045a234496380c5086a106c950933d088a26a220dced111ae2584062807b1aaa1e9420d85d31e56489c80c92210b2635f2449c4a71da22344963946f129e511c6ff8edd1a89106e062952a861302b476888d7045a234496380c50612249c6b64309883612b435d883506120afc1c0904a86133d4ca2e422b8836549a0a9c22b11a902b64498dcf015a3974690905508ee082c5c08b7d00f6389c89f8e3f0712101c24a898f127624f44a08919116e22d4a5882210d06051c0a6814902a61c346568307061210e42e9812f0256020402c82031122061447d83e1131a1dac15c4dbd9b5e101c6dc4b0988121034716494da00243b4024900e912702b444994dc92370db41c2489380f6124489f889308721d02449c893123517de2fc85f70731246e03d8f02912744fc449807b0922085425980eb0c1e20ac4a6891b2a12101c6dc94f52a55246e985891b13125424a85838908f60314768901911aa22dc1008915127a3c1c3c68bf1131e3954a918854931f1254515498990fe37b24a6d4650709246ea23950a912701ec2488741842a12cc37491d701d651bc9a584c1037a04fc232867b86de02d2056c0ad0cf50ca619490ea8cf7415489f8e3f086a19eca938e028cf7373c183849b01d6475c3e380ed2995112e46888d70e1a08b422540ada27e02b2022c0452945112e225839d06490ca60248c9e815b10d4a9480ad1b5e366424d807b1b4a335423986bb094a0ca426486e9135e03ac30787cb23ae4d2c40f80ed030a19ec3a0847325d2051c1d492b1040e36f414182e705ea459c8b5852522d91d068eb80ed0c1e235c46d88b5137a278c3a088610fc21f94096808111261e3c42185e92381224e17f91c914ee081a3a0c7fd10be4f146de85df129a215233dc1c3093601ec6d2838908e6082c56e8ad910ae45cc1f182b11236247c45b88bb116a4ba4a8e830b028e224c4c7919d040e19ec0408740865301ec6d2838919aa319ca8c840911a22464307946f103e3f846e540adaa5201ec05684792a5210d442b84a5129e0e241948ce3060e126c3d280eb23ae1f1c076835f121224044ec88bb1dd64d7434283ab10c10ca61c480c51da22c2446888d71312246411686e90c1e26a4194934b103e11147a1494f9bc633ec4a78307018a4b8aa95c7a506521dd2a94c3812819549e1c084c8912705240a9889286530eac1944927935211147a0488b82a6052435d8475075a21843eb87e508220d74096892700ba222a465c83512060dcc1fe4361829a232a1aec361088a0d72a92c34b060a22eaa69d4d313192fc60aa8bf0aa47204c4048f06aa43489c3f09224aa331aeca8c54d3a9a612f2a8fc81310a902b60568e08aa3b11cc35a81550449546e2f49220aa333a247688c66aa2f010c0bc551585221e741a34edd893a3b72a32c4af28ca03ac307836d0fee1394986c19f07310ca60628ed110be0ca27b1c1950db60f8c9868242961b24544704b09860e11e4768849b10ae3d8a056c07b1c4e2c245868cef1bb202b46d2551380da0422a88c8130e5d1dd635d847b0eea2252961c023002a038a042c04b00920f1203dc08525864c7403d8e9d0d960c64a86c5e70ba6400aa7acdb9018a341a9decd6d1926062c71652f59ada513c71652c3810a53cc042807b2046039a8efc4a31e5b12246b84b6da89e2db46604f078f9e3cb24c5c00f02f51056083802b213603dc55e42b586f20ad41bb438b8032003c0724201804a005c0704171a58604aa042c42f010904d68eb84af277a131a042c135010a12bc0b882011e0e38fa100c08502e201ec6e791df1cba04d48eb80ed0dd2262c2e98201195a2e0c5bf8495081628ac8cd89410bce22d40b09055025505c643f8085042a04d425792f5090e4c2ca86807b23be1ba48eb810113162d0420a838b02c21e9406481710532039480352f5aa1a477c04291d701da21fc97a53bd86da03aa97acd070ba64bd2235c8db130910565a08b3d02c2393a1c5cb3d16820e441c587a90ffa53d2042c085082a39746c5849900f6373c2359511080a4ef2a88c1352a2654429ded3bd0979544604284151cba08046568d8b093201ec6e7846b1c7e102ca884415884e477a042c085082a04d4042951389523c1a042c42f0109544625e941da83a24ea042d1df010a542643f8e2c810b477ca879509090e54348ef8085026a12c4a3781bb2542237c4ae887f1926062ca2785d31e56) (ReplayFast.packedGroup 6 0x12cc03d88571312542424d838915b60c1445d89091d89372e20384bc95b7183c41584b3042a1ba42328adb0731370e27485e88e0b11fc3824daf88120f8a6ccc7af1f7935f624d8f769a3311cca8e932b17e1342e3fc85fd07310dc66c58edd1ce50b0e1be830f260e4f641a287af0f6a0a241b8846505a60b0a62cc37d057e12a498b4c1785460bf41a480a51d9e4ffa5beccef018e386a585d46b05f10b4e395802907310b0e16182d705a61cbc4038b0a96db008400980e2963f00840714b0b8fee213256dc13f26952b661be94049457506402049e78f8e21024d4c4732a3a34624c8c8612a2a0eca1cfc9d908e61aec974839f075a3c8a4a7c42308fe0e0c901494d891a15ba482c46d1209249e03d8d071c26393c2398905818e23ee47d855491ff031c727439f841611d445b889525d202ec1cf952491f7176c954489b8d8e40da420c55f0b8e16ea410c4a5261d1ece1c184a5015904961ca83fe815b11fc2634041815a0494020807b288236e46d28cd508e61ecc699931511be4b1c45b893b2a3a371c6dc849900f6369425e8405104236f23d9c07b288236e46d28cd508e62b6c56f892701d6183c3e7913f1b5e125425e893d116e15542258dc28f43207c4c64789899e1e8222ac0812a090c260c681f080830c2409280ad0082341c22a8cc100f633bc3c48cfb080e50744c7478989322a1c54582bf095252cc211883512060ff43e8899108a60ca225bc42307f91156683807b19de2a1c545913f19f612542038a2b1276250448c88b501d6183c3e7881f131a061427280ed1e42344c225c3a10a91010602084548443149c3b689c2808301041848221089603143d98f6b096e1ffc203894f0f111ece06292f48897088405680410612049410a86cb018a01ec1d0844b0f6610e437480eb0c1e4bdc3e887cf10561cbc011801516162c7c070840720311ece25780c51ffe475c374946f193e040c970934a88970e845a08b3d01d63c3c3074221815a0104184844b018a11dc97a8f6b096e1ffc2038a2b127a22dc110814716da1e2421c87b28fff01eca278d548f13031423b8407145624ec49e92c7116e4a84110814d18b112dea598d6087431b2c1d040418082115607380c52a190dee2f390028083049405684b70952031403d84231ffe0804020878906f62c2c194845308aa232c496437b818a108c03d91851ffe1ffc87583ad075246541bd9164808b0bec0228300896f0314184807b089612dc70987ed1aa912de2258125061212dc056483981ee35b23ecc0f71d1d12de062847708461f6441c84b711be22dc48089e70442051c1d487b3064a360c22294b2896f108c25482bf120620d43e883fd051e114c1948b41157a12dc7a04839884612a415f8403120620d43e8949d07fa04fc0dc828f08a6007c19447d9884601ec80087d90ffe43b40aa87b31b061fb472a4821906a203c42747ff8402108c365804901c200840118181101e2104432878d109e1eb441c47d980f62534481814d06da46d462c47b39082132e17a82068897049420dc0eb06da475a1bdc75700960ab2184c0ad288204920b8c149026d049605681711b32049469980f508363354184838506f5106e03d8da519aa11cc18c8dc30aaa176c95a4309890601ec6d286cb10d2198446f88b72a3a203c6e341a5890621a20b8c1a502e204946a28ded09320c2467143a18f66203443241a582e204941c281a5260a0dea194c6cb099621a43d687b3240906967748ee5060e01ec0628fff285241e407a8d551ada4be40d2893d1456112c4104171824a106c0628477015a120c092807b02e235546ec80f5060e129c9df83a111fe50e20b8c171024a031423b80ad09060ca422287ff0656241444d94b486533514184c0c5296505c60928f53018a0c2424f92d50ba605c2184cf53060e1f6419488df0f8e4b5498886d1048904960928d99061201ec6d2838511f6249c4a7c4392309249e89f8dbc91f736e424b807b1b4a3354633840d27ca24ec49e8917116e3a24340867d0ba603e43e585ba9083203c42a4569901e2192194c3070fb215a2092c30900f604946778ce31a0e0c1c24b8291145624ec8eb890701da3bd41af4291880e44fc67d412586120e14056807b018a0a447098dd9092e0c1c092840523ae3bb451580ed1276250448388b5294a0d7a092c07b1bb2384c07587c725fe0c1c24b80c508ee01ec092835f13ce3b844848e211202203c195879d10c90a460628309070a0a446f6884123ae03b447d8f6108420ca463848fb818a11dc45e8941116a4fb2420cded1082461245ec4bd1083101c89f8de286533ffc0a683288fb3031445b81a50d0652c2148c3091081049618380c508ee234446b8907116a08b40958125064a0cac3ec808105224ab41ae4821818a11dc10594b104421a0c41048419082125c24d913f1c59210607587c7060e031442094b10d06069448492ff06bd224e25e92db1c59210618384b311a2241c762482187520e7c45e8324889711c42254309886a0c22400d43926da305a184c4a5061202b23ffc79d0f4e132c6fb43a18f3a1e9c2658e1a8613120c26241a588ee082c45b8901034a22ea020c2bf08460c040208ed6834b08841d08324815b0c240568d8b20aa069472e87ed893252ca0d2c309015a362c82a87ed20aa34846e78d8b034a))) (q (ReplayFast.packedGroup 6 0xdf4187807b1eba525498b869d0582041c01081c1073211942468d8b1ce610840ca912e86e30df4258830f057e24b462c8835084612dc200828f00ea4c0c1b8445580f6384c6838e5d1ada20e4239848d0dba15bc727855511a24b1c48b92a1108238b43e38c58856321fc683807b1c2611cc41c8d6d167a2d0425882b110ee21d434c869106e238b495088df116e54749748e55028e548c316437186fa12c418782bf125a108c25b840108a60e5c03a8f0727f20bf615183448563207c6b686dd0d7601ec709847328de20d472c8e2d05623b740ca843911be238c47088b71132225c97485a7028e4ac472342a98182010403d82a9096208541b880eb0f9e183c3748c3b06fa0c3c89f946f0682475c260934b0a920dcc151878d05f60bf421c884525d6004c3bd8c170f6e1d442ad4371a61612345bf434197060b4c19dc48d08c90aa643f80c101d6183c515804100f6384c6838b41167a21743e786e906fa12c42a482a30f1a475c9a58373030a0bec17e8405087202041b091748523462c8c785e70fc21edc8c840c194560104148848d29c201041488a2b00f60304709807b091a3c9a060c04114560a4415480c108a2119c24684cb25f2108443f840728de12f49648370818328ac15480410522123419d8e5d01823d5219dca2b05520104148848d11163972154c04105221234515807b1e320cec148804114561ba4228887726960fe40c291d701da207c2468467227e1c242b184510dd221e43e3820b091a119c6f68e5d08aa38b442b8e4f0712126c2b884670aaa235c45a80c7091a39746f685db0de604bc076835301020d041544455935e1144374887910ee123472e877700f60d044e284391056397459e8b4106920a8c2a485610ba60c3472a881d10064f142f49244868310e405d8341112a0be446b88b508a90cee1488041091a28ac03d8f1905220104246846708a228ac4168ded0676249a416c6e92696061443b881f227e158e7b085a308410cee1488041067a0cec228848d145601ec89f87090dd221dc4158e5d269621e40cf8f4f00c200442b18717061a395440e81811006055487a45a3880e534a186c6c50b46370c2d04291861a0104416856f1a260a44842482d94565384186c30d05223d52265c87f1bfd0c36186846d1456010403d84cb105a23ec6ec482d88da20b49ac88b7127a11b445e482d892e20b42368d990d8e26a446b88b7116a24f425e8407227e239471b482d88da20b49ac88b7127a22f689f8f61117920b689f849708da1084203887f097a3c4473644cb861a0104265856f00f63c9a265ca2b008215bc26585f79312380a265c041061a44fc515807b0ade3d8423684211b9624ec49e8907123222dca8e85f710fe39c2210d5091c7d0c36515807b1bda384c239830d1c9e155446892c7084235b424f8f40884328ac186807b1c2612cc2398e4f0aaa235c45a80c725761bca1cfc3450f261d4c3dd430d80f628ac7098ded052201044f18d6d01ea10842b78e5d0d760ac4265807b1c26127c7168389132239541cf88df1e2e20b4186439f90ae22dc1cf4421884215bc72e44218d76215c6f68d6d093e01ec70984031cb23c5c46f88b71d120e7c2108c9293c728ac020856f25fe2b6a4c8c6bb10ae11cc10588032a3a055446888d511b61c3448a89e3060a264256dd13f01d61f1c72e88571bda38b424d807b1c260e24239820b0ae20c1456d4291852238847a9810b1283174c2f39080884310849b245f1804600740824291945601ec2f88cef19c6341c148913f19f611a424b8893897a24ec48c890709663bfa2f8c5f1008228ac03d88931bb2384c236856f11f72df447d8e1a912717c44a0913f1c423d84239889b1352235c45b88b5127a12f42038e37018e224a710c0410ade17c26ccc4b3042a4c2c6cc886a9bef1fcc6f1c021003604224a0c041145617c423989410aaa15bc72749418be201045158ded11ae22d42b78e4f11cb031c7414893a5fe1bca2f8ca2b0be2538233ec833274117c65158de300f637dc2f88e271c06397471f8d8b08e64be420380f5097a24ec49e8941258e22dc45a8f09047e09140c2867d044a3d6c0a3808103fd17c6515807b1e0637dc5158de310fe0302265c43926c903060608dec861b03d411f82451e2e06143688f64856335b4716849d277a0ac464940c19ada03d4716849d0d7611ec060830d087217c446f88b725d2051c26588528be310e407a823f030a214c17a8204861b35b4716849d277a45d4158c23f289a3a22060c0f51c5a12741c48b3f16761aec23d88570416207c4198e591e2e065446f88e311c24b1c47288b713b222ec486891d12762254974830b061a3c6c44980c102920eb415982b1112217c26fbca2b1bc637dc6ffce031b1603d472e92f900f6389c2018423106a240c73987c70db63c5c471810b26ca22d444c908b0ba652cc2068f5b0b7a002428190fb210537de515807b1e06378c43f888b945637b46b680f5167e2cec35d847b07a2100c21189031cb21f1c78b88df11c64d9445b89d9116a243483e92e91d120c2c4454de394565384515807b1e3244fc5158de28bef1b1424d86e909660854075860f0f8e207c4c6818509ca03b41af830508ca17dca6880609bc711cc2598de31c06397471f8497080e12f449d890712323bfa6f1c4730416) (q (ReplayFast.packedGroup 6 0x119433d8331046251bc4424041867a010465c8a87151632b489686e925b203ac8eb88a30966183c05a843910560c6417c830105461e3c78385e90ba6258c1a5c1231f810c660208cb9195a12cc374934b0c1e02d48968a8b150e04344158439067a067c4d580eb0eee13048eb80a3013a002c3d4831927ea02bc05b8c67138a1c5c1a4834b0aca0bbc42a881d061a23fc13894e091ff396472388ff0a06407219eccb9008232b420d8a8b225a12cc374934b033e4b6407591d71146183c05a8c6707da0cf4246832e98cf183c07587770dd212cc26091d7090a0a7c7ac433d99720104656912d08722a2c25986e92696067c96c80eb23ae228c3078215016a319c1f68331065e0cd419e82ff0f1e210c2f485d3000a33041d59045023a3f7247fc8ff1a0d3306814811d1f8d0cf60208cb9195a03ac307841b225a2a2c05a91d70dd24b6445184b32696067c1f6832f066a01843cb8717067a08541988c67105610e405182f503ea17a42e98855000a20741868cc109760ea46838ff11c9d330692f87e124b92a1e543827116790cbe21c84b3042a4c2c9c9846506321524197809d27352a2e5458271168132e6a0c80b4818325340604c939ffe3ebc08890789913004479a40ad894e02b263ec02100360412621c19d004a04125c1cb8310fe2d02485c6f30fff21fc41c46f380f6389c3798e5c8e9b108497a87ff10fe1bca216c7b5101a219a1d6cf530bce174c85343198f52018205ac0b5008232b445e91d701d644b437492d9114612cc9a5860f06320eb44a3842d28590eb689684391216319c1d68ba905de1d34156804f040d2ea621c804510a90eb621c82fb05f2210c04e81f5193e2ea48ed90f9075a478a5d4cc431751319e67782711c25310e1d583a922152ea6914910520320ebc0628cee917b106c1c24685842a4c2c75840b58632129c05a804128fe45da225c7ad089502d625383190906085430780eb0dd239ec8eb934b016a19ec2328c7107db04fc3fb40b587da02d218cc3191752010465682150c1e03ac37484b323ae4b649a5819f0cf622f4216890b0d0a34841388e5c921736e41388cd4885b010465684b30dd24d2c0cf92d901d6475c451841b054a10b41388a8b150e1ea2216cb41167a1ea2152c42d054a027417c46858f4a11e465680eb23ae03b43e394dd04e2031471686851bd922f6248940e8fef1fdc1cc43199752129c0208429063236947138c8919de1e9423c80eb0dd2475c06287c725b203b42198e0909920e046ec8685860e126ca404319894e2ea402083191a42373c82a82591b16183c07586e923ae207c3e392d9269603b471f818506b2380c341c41b0c3d0d661c4847304160c1c24d835f0ae224244858683116e240448e8229064a0ea41f1431980820d64699860f175210cc26483810dd2475c0758777094e36f4214882b1e9e258c03085d3002202dc38b8685138a0c3415483190bce410a342ccd5103a06046e393c502aa200c2f4911e86b301045d48685086613241c08c7d060e355425384c508a611d442b946f18864c1468e8cc10db6127c1ac8c930712065445e88df048d0d6624f883506b20ffc0c28246988710cc264838118fa0c1c6aa87a510ae096435d80c525aa08bc62187fd192620d44274685975201043d2843309920e0425384290c1e03ac37491d7103e1f1c96c934b01da0614342877718cd1a163d2847510ae338c67d830709360e24621835f0d0a2424485890113b224749ae886107560f8a633c6e908ea1aec0628f4f0fa627144b180110e2e40b41568c59a0220eac1d48cb90ac5310e24d8d6098770e2460bc49d1ec52ea65d4912d00812ea65d4917700812ea60208c3b18b2129c374934b030a475c0768c7118ce2ea460b841b28192ea623c885701d61f1c307881f060e44fc5d48389093615c41af820b1216310c48e8dae87db0fb41fa846506de139205ac3ed07ea119405a84e49b9710dca934dc391360e8a4e9c4730d6a274a6dec0210036067c084824c9ac30c1c1c484710ae2044c0684d55841608346604d3399aa09646994d458d8e18a2493c6cd02ce249a656ccad04e209946604cad9a0e09646b642918f4a0a446de92f11b49324e67d82591ac132266aa825919dd31f66a2825919c531c6213945298cf31f41358cee98b3319c1358cd4987732b41358d20982f338c1358c70975333ec1358c8896fb1294a3c4adb89163f9a565ce8d111528ae07a899a93c74da442049cf81764c724d4c83b037126462419264931311a41d8492781b608ca47dc33f070917562ea812e91cb05445d4482d91c2247441648bd860e11c445d488b89024d1a416c3890812273a2b1c47510c1132e1dc931c88ab528c17f43a3a91e53240bf4327920222ec1d1832686b3237c47188bb121a0e1ca31835886831204252945085530a4473687a71b9d0a463d191fa8183179c9cc40418182010451582a905210ac6a388f4085230ac422a83711ed612c41be855b18760c3c03d83410522355471394b3091a0ca45be429189620ac422a837d0ab60dc4265856310ee1a44187834105221bcc3bdc48d15951bce2348f6b1b1610847a0856f880e3d322b1c30f09620df41a0882b0521132e25888751056132a2adc023003a533a1a0c07b1dce0d02148c37d1e0e1e348c787e70521132e1b884b128de) (ReplayFast.packedGroup 6 0x4f1405188bd25620c0c978816b0eae2072154c2a90bd2174c41c84bb24410ad6258855b0f1e1e342f485d31e0e118c15a837705c60d2a04bc2910082020c07d82d3282210e403884b128de0b0417d8301012e028c84693f9076e17a42e98769246a4904142851b245d0b061488041010603ec1699411087220ac03884b128de0b04a6c837327f2041c9b88879275a1da40088691280e122c19e8331278a028c275881c866317a49c742d380f620d440f8071096251bc1a88041010603ec148821308420fdc3a686f309160c3c43f84651ada20e41f687f7032a008400d810720c103fe14880ff084101c6020808305a653cca5593f300e20cc2169c2d306630a44020808301f60cc4a08843902163d4c993830485a70a440208083066220c4419883501f6504421c813f0bee195421083f70936042c84d84bb1ada065436d824711c62434169878f05510b4e85082d30fb64434a6f4071906a20c44228843099601c2198c08305223d52182c5e90ba64272169c831106a0fcc85080710fb61f8415190a521461e4c2a440ff83760dbc89740fb89024582041c29100821c2407d80830962168ca0880ff10ea21dc1b2836906da1a4497282d30522504421c842110a61e3c17a85e90ba61d0408b883909763f1a07fc291027e0df402080ff046720c441584b129e622b207fc2912822108407f823310720994a6b4233896251bc1fb8b83106220ac40f8291282210e402082a9278a028c3c7837d117e08ca154c3b7223a17a42e98503217108ce258887906621a4436884bb25ca36e46b68e5d1c26083424e819510ae11e41c4824711be238445d891d060a3dbc1f440ff887212c4a37837d05220104388836710f21a4434d823305ea081c102815b01fd08ce148804104660aa42e985e705324a8c3ed929c84674b9421c892704664f1405184548467249c97284390bd2166c17f809727f2215411994250b39166e44482ad0ea6166a2d1c083096203ec020807b0b4621d41b287ff05a712c4109848f29562034403930b08ca0b4c78347ff810612c42d1887506da0da4a3780fb0e120a4421086f30ffe0a444a08439264e1d062f485d30e8125060dd836f20b5168e03d8083096251bc1be835101f61c241488041103e20ac41885a3115a1d3245fc36905fe1d5c1448f06915b084c24786cf2956203498583291ee21fdc09d8021002654022d1cabd15be2d045908b75161e12640ca84710b451896a55880f0d9e123c1d1802100520ca4312474d80f61084379874d07ee21fc59d8b3f1b7235b441c8e13017a030c24e86db032a3b741c4887b11c6238460b80091132247444b840907d2169c4e1888d0eda0eb62f9864a810703ec3848291075a3d4c0418291282210e41c28041257a3a3421088ad0f1e0b741db85eb0bbe042c3a0d0c70e82429a456c08305225044424c43910a5020e1488f5310660a44a08838500824d4c95e884908721e3c17a8083076e17ac10285df115a42fc7c18533216521261c280411d1a20cc148941108724d4c95e88bd076e17ac2ef88490216429c86084bb0fc2395472790c309be1e4c3dd8751216521260858848917b10e49e280a3256208140ad8253038201f42ab4849876e17ac2ef90c50fb643023f2c3ed08c91d061ec9098875b1c241c28291075a010232ac5f701ea536a25bcc7d29dd0eb60858f530e8103ee3848291095a20d44818423075a0da425b828f072e03ec429878d1e0e04fe55e8265168103ee41a8423075a52744818d4d00820a442018da3095a0da49f384b7027e0a3c22983970fca06ac32a92b3046a03ec429884f0f1e1e3450685e90ba63c1c8d191af1f6614745a747e58fa21f3c0dc92b3003e003c0ce817f0f1a548c42643ad8522240c38888351b46108c3848041070a3d4c24587e51d1a501c95e833f075a174c2f390c309764c0472e47e580821c241c282911ea6240c3888741a57a2502384cd6500810dbe6c38ca8866342ac3ed90ae865f00841ca88be863321fc5bf42a5885e398a148c0410dd203ac1fa831911162e0c8eb913f114612cc9a58213065e0a449d68487054a02bc985800a85230cbc21c80410632222c1fa913f08421ba407591d7114612cc9a5860f04260fb4198848b17521e3c3c6931b06de0a4443f84071c4d0a46075804107ea4c6c18c888b1cba391c14885df1cf10dbe18c92270fca546a198d1d709661ba4075846506de4d32197c4b328de0104374913f2696130410981bd027e0cbc2458465061e4d32197c4b30dd24d2ca37913f098206f409c8141004e010418c888b07ea45d41fb860f105603ac5c191d711461d04243832f0e120d443e78f07021a1e3442482771b72384c72e8331067a1e9474d884524b63952424d18522e246248c788450cee4634424919487eb12cc109848f26163c9219ec2990552179c2e9924286630beca7b9520865f0cf48ba4319863212cc374804107ea4b6445e934b08363a344d7848b06622e0c19748ff81b2059c118432f883612cc374934b23ae03ac307832f18ce0fb21fac4b30dd201041fa84c126960cc42b2c4b3227e51bc0de43318916084c09f8139066208c2213cde30fed0fde72c887f1ce50fd618c88bc87db0fdc1f6433d961225cc7094319808212048208427016b183c240904109661ba49a583f50982475c075821307da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x398c7e78fd50a2e3f62731c4d709aa398c291852f24d1398e26b84d524e2147493e49e989ae13544f48e8a9cb315d40034e219c42135c26a8e591f96147c7e64e598a5614647e94e218a663882723c4af269538fe26b84db295d31360638c4c9c6f135c26a8e318f1e028c2ab4e2d92c215da713c6e125ed388626b84d50a72149c9334e1b8f261e541bc4e178e2a53a2045c1110115382602c81190a76023a2d7c05f006616ba701c04d04a608e2306c3a900760a7401e873f24d615cc94740398e7a00e2304c609226618f48dc46098c7618e489d44b9897243bc30490f48973183430591aa85bf12e416f4dff8dc217a20d2c6c1034937661a882a09b0f44f4a0440398072361a4c1c9830df1373e02f803103be02426e3c2790df136f651287a3142136e68bb810f1e262e6a6d4c36528222e6c6098261178d369689683f71736304c1368bb08f130a1c3c448bd809e50ea29ac7370a6a512227ec20711790fbe27e838480a7014c1f74da3805e047c0474d878aea4f2a6b9c535288932b61dc8cad178e304c12d8bb0850b0a142f1941e9ac30cf47a74d5582f610a40c04d338f4e1e946114d218e6e146c8134d1d890208c20cec49908d20e2425e819d1275341e0a78153212d33ee138855499df03f4a5c4ce389121b048484cc1896610a265cc4a710ed32a637184a52695319e0c593a908120a9a621c033011d305e3b693e88bd70fc42f54bffa4ae494c2998fc4975301046174b8789664d2a5c1c6bf1ee52dd635f933296bb1afc37f4b4f8d8a18a24c5c01b13152cee23f917c964311f440484c496131af45844b0f92d61be2584c6290d321bfa56fc48310cd117e0cd86f8879b121414f83cc876b121422f83b4959f17eca268242957b3a24a268996951712bc37491d72696067c3d4444b856a112c30747ff8d5e1aa45d687ff287a220c5d34a0d896221d24e3c7ad270d25e607e927892e703f4a62494b88e608924a2c41927cd250635c8978925b10e49e2490b8d92526a437c0331d451fae23687ea90930984424442d891a10b2161c49d0585057e0af886e91971af45b448c588e63a4a45fc06b118922f603a912a915353e445448bb88ee2ffa457c477044d1fae23b87ea915b10c45ae46259d0236a20aec15d0c49222e3aa84fe909312644cb47cd81ea1f3241cce570cca396a2cccd890cca3612026c59900991d6e40a82ab0eb51d1e3a08fcf0e8e3f7a416c575230d202622c8451078d0086010801301c90d1e1448346900311f49f847ff8d5a1abc5d947eb88f636ea087c6eb021d1dfe04481f28e9b11b411347418e8249d428e9284868f0a341a347478a363f523a0c5290a6a49a2384c6ab0d52392a379d20d284d18962fe86248d0b1b3c98e80af159d0f8635686a91cad0e4e1c98c8f0cda394a1c9c6710cca32421a5c34b194e19b4737434b8ce2199465541238d5e1aac3548d0e821f45dc08786eb22ee2e1c1378b9e821f043c12e8b8482430f841a5812302423dea1c8c391072650da261c289138d0fe63bf83f90985166e144859a8cab031c657416582ca18c2312c3911ae517de35686af0d5634522d1c6ad0d5e1aa468d459d9c5e3b7472d459b85160be22b4c8b71d0113ae93e92950a523f62265c4eb099613ac627826f196d13ae13d88ae8997098c3f5404d8ea2013222ac8dd0485108606480c5197508261c791f680cf019c104441583ea4d2a1fbc6eb1d2244b45d3826f17210f868c58f5f1f5d0ee6a5494ad04ea09a45cf43b7818e332a1b8c6ad0d5639421b7d2c727510d9e2438213261646dc23243658dd650441b2826304f62ef21b2cb8704d22e421a9c6d30c850cf600c8f4686631eac23c894a860b5474a268edc85a7006c0078180833b127c106819c85871b6c0ca824685832024a8842bf89661a1215ac6c70ad10aa606587a710010a4610a87e504a908cea55936f27e506ae3a787be816b02d4445419da58e2464386823f06a60f820cbc1ab0596100207fc7470e9e213207dc16b0471030624e882c817f129c63840b9832e227a04bc0351289020e240945a80e317c4621872e80830a44020808301f601c4258855b012e53cca55880d100e02fc43a87cf0fa23c1c0ce80c1004a005c0148b41161e10e420a8107080e02e459040bf8082025ca558807101a4fcca798071096251bc14880830ab603ec41a8831108a210c07f80c101460c0405f82a900b64d5411940c18522504406042a9a956210c422883527e6123ca798301060602fc1dc82c3046503fe2f485d3223a48fc9109235248214947188e47080e385a060c04129e60304312409780e212c4a378041010603ec148809710ea1f4407f941108720ad4993829105510ad607f80710962025c43b869100820a4404180fb28224b9421c887506e60b0207fc0710962025ca378041010603ec15a80b901fe10e4993829112160c1205cc423057e02e449642b580f601c4258809710ea010404180fb05220dcc15a843905830b04424878f0bd2174c923922124120f6421042c1887212c443a83730ab60dc44658401072e06ac5d481070f1a009478342b580e212c404b887506e651bc020808301f60a4407f8423119610041ca813f80ea06e204bc071096251bc020808301f60a4441a882b10620b4ca08813f08720ad404b82c105530aa41fb42c18872) (ReplayFast.packedGroup 6 0x104643f8b2e85ef4e5c01e84e705ee1042273c2f7272e139c504887f1449139e17b84d709aa155c2a985e3272e139c28bc2130d86389a273c7270e321eec00b802501c6139c5978b4914ea1e8c063900704d6028c52144e790fe2d8c5488271018e401c3f0900488232ca443f8b5287e31e8c557825914f90bde99986bd0d8210d438c872b094e2154262847d10390b8e07b8aae83f71e8c3d28ad0820b178c505409581ee416a01ec01f002e14541f880a505c60fc401e82f50c3d00f620884d509ae456c04a803d03f6146429282e3234e007c0128433254e13241c084e70dbe325c97b81050d821b0c17b90b7040249dc81981131cf1139e01e81fb0a32135429283f108220b8c21984c905ce47b428b92a709ce199c31d915303ea146c88b83a928b611f458244e7807a13540fd85190a4a0b8c50c8ad728b612041008a85018a40ca208c0950a2a17a2171c2e3007a14ac0fd82e308220b8c0fd84e709b6135c32c86351c41139e36f84118a062ce217bc7270e32163c73741fb812a0b8c01e84110f3a23dc0fd82f709ce14ae7428b4085ef07ec38c841105ee0b8c39387bb165e351474844e78b1e389a208c41103f707ec28a83f105ea007c00b852a88230fc40fd82f50822139c17782e309ae2b2491d91dd06464072273c09503f637fc1f882f505c6005c01280e501c2164410984c909ce389c5a0441183f637fc1f882f50bd62cec00b83f103f6145404a872105ea17ac1a4801f014a0bdc1718727004a282420884e70b222d043068aed0fa604243e580f9214918368c984571c4d17ae0fd82ef07e10bde75881fb85c600f41f8851509ae007c00b84d505ee49ac05281c30bd60bc417382db0a2e479c90781fb222a07d48a891eb07ae24922f5c4d509ae0bdc916452b8c3e0292273c2e3007a19ac71f42f787e2145400f8017014a135c01e853105ee47cc01e853107e20b9c26b923889bf128c9e9441185c6005c26a84db004a2cbc07184df12162cd217bc4d7007a14c421c925907e20bdc90a82db24710bde01f8745007a0b8c1f884d705ee23bc4788ee3270a104427385670bd60252208c1c30a62182c208911b07ae07d48ab42f7807e1d1426b803d0a6202541f887270052005c2a2860d271a0a7418d911b25220e6c17b903b05364a3c1c6931d1a8a060217bc0950e32005c39580251d45025601e84d705ee025428c85310a5649fa17bc2e3007a0fc426b8e6d0a3214ac17b82f513d246ba736ce6d1d630fc417a84d509ae48b2736c03d09aa147c1f882f705ea0b8c8d189e98e0613244f44dff85ee0fc2171c03d07e2135c17182f105ee37fc28c8531247137fe26b84d524661494916473d8e7a09c412d89fa8e7b27d41328a648a5b1b8c605451b89aa136c84a42e3807a0fc426b82e30a2e0bd490f851705ea135428c921c8a2f135428b85190a4a495228bc4d709aa4964298925285c712ec171851709ae146c29891b28a37135c26a91a08a2f135428c8525234d0b8e26a82f505c614648c342e389ae462204ac4d709aa0254935853724cd0256292851f24e500f626a852d007a0fc428d82f50a2d00f61f88e6d05ee0b8c17782f51bfe14b491191e12416492c035803d11d64b4c04a924f231a132425d8843249a217c1d58b49128e2bf201ec4d507e239b417a923105de478401f8dff24961cf417b92230a2a1c6400f80170e56151401e829b271a0a7418d9109204249341cd80a504024fcc0b5881c9cdb135426b915b0a2a179473685e89d2712bc4d54e9189be2cd2745c691256537fe2f5858f0f3a23dc28a84d909b637fc35245eb8a2a17aa47bc3f109ae13548ad82f5005914b61f884d70a5a484c16d92368a5b135c26a926907e223dc93e852d1d1523de26b83f111ee3a2e94282f5246d23de26b801f004a48dc47b92df0fb64a2247bc0170a2a007c1f884d7246e0294178925709aa49a474591f10e8a00fc38c872b004a3a4474988f72706223c14e938d007a0c6c1cd928b22323a8e10080e502d6164c9f9881c9d27070c26b8e8b23e20fc48f5915503ea46c488c84bb03f53a4626b90bb00c6007c3b28e8b23e200a474888f723d60ae4a33809522aa0d5c1e8928d2512475c438946f03813a4626b903909aa49a43a2803f0e4e1c640148017266a4e0c447829d053600f418d839b250e44643de87bf263a159c0c0860109cd3a2e26b83f105ce48da28bd23f0a2e48c228dce8b24e2146c94a4e8b8a42145c93a47418e82149c29e853324d53a1e37286a49cc714642928fd09a8b203c6a24e2190662ce25bdc87d17fe2dea6a2c4d509b635121f8c3f10a2a38842f48e629c4314541f885e91c413a1633588831c7f2ce45ffc6e51c7d27a637a8b4087e327a45ff85190a4e135428a8e8507e139c62988fd697ff14545ff84d71d0e0fc25ffc9e91c42135426b853d0a66468493581e71ce212ec5ff82f3245939c626a84d72342007c0128e7124da3a2c50481170fae42c491692df24dd3a2e26a84d724da468400f8025194a10d42648383070239e408b8109216139e651287a513fd39c626a84d723421c9c38c8029003e39c44f78a090872081495387bd12561b04a418f73038139c626b801709aa009408e9031245a164c19f80e49cdf1b043dd43f19cda0fc24f4c9e91cc614542f28e6d8d7e389a731c4d709aa)) (q (ReplayFast.packedGroup 6 0x112e00b844a9417005c5454367802e0d9a160c0170581002e00b800a8653005c19442cd802e0b32504c0171e0d280e00b952282c3005c0b049ff802e39d23d4c0170f511cee00b873a93f7005c7b84463802e118a4f7c017155122a600b88a88a93005c2a44653802e194a397c01727e9060e00b81828adb005c397402b802e00aa297c52f0ad9046e3b2805d0e7200cc4f7946713f60244204811b019d27ee39c903e93df1d9439c836a867f0cfca13463780ba18dc4f149e98dca20cc439427f827207d4021827e929325243d287a31b41252670e87a71b4d08860f58220905325244148da293c70174621499d979603dc6914223829e088a4afc95f22623ec40e390ec92bf4f0c7c881c51f3920b64168ffe8b6747342d9908680b7005c3a9805a92ab105c883420192ea257a00bc017040123de370887291df1ba49884357a30647441ab908a8e7b11dc84b43eb87d61192393c4a710e91c8636e89e30cc1137e4f18f4085c73d3442442a98daa182a02ac477055100a63d38954803f0dfc26f4017802e015425986e90052007c4f4411d83be4382041c6af0c1500f633f899c804b062c07a905a802f173c44180170dae01540418029003e00944f78a09094e51bc0dc8a19007a19b45018edd258e267c37c887d0d522894a1e8a14804b1bac08e85e70b9e220c00b8055005203dc012887d169225341718ac90c2a29d2012c025003e041c00b80550052129ca3781b9007a1c9c39e8a3d031a1c8239ec19510fa1c8452f906b287a1994527472794aa2c740c58720807b129c41a841f07fe114c01e4721a0d619c43368b7b287a2d9a08ec017004a007c083811d01ee173c02a8083210104762e78883002e01540418029003e27bc50484a728de06e450c818d2269005e00b811c85c753cc2478dc2802f27ec2f080551462129ca378ab70da619b400b8a650d5e182c6388a9c807b1c9c39088351206107c93293eb0801005e02a8a31094e51bc55b866d0052007c0dc803d1556005c0c78aa1106a4ca200bca310052005c43e8ac329e6351454e817f156605448704083810628c413c89fa8107099c13189ee80ab015417188f70106521c5048267154d0b8e2598055007a38dc505827d04e62ca4a3c8a7880ab0b8c02a83f1894e51fa16fc665020b2c3ca8e405585c6351402a8883166901565ff805511062ce202ac2e305be220c53a810511de3a745538afd060a055458c8835084a353442787fd00a90b8e171803d1c6e2d4a16fd48711060fc208ec883154d020e375873d05be10dc041811d04e627ea4fac69d1f75020e133825d141210dc04149e98aca4d2a4a2c961134924962b28b8691ef09f413489fa8ad315a44d048f1891a21aa477c2151ea1211e0aa84b88c1709bc3054841896651ba412d2c71db91cae3488e9c8e3317ac33046158d5e09cc4dd460d82a2319a305c6f912d623122f5c8dd0df1164624f8abc8b1f05340f84553893e28aa2a8c8171db514ae40190f48a370c1c28cc0fd20f9145e2e293d689cf03dc84344dba89a547225cc4b921e1113e23e844e89b3123c11c44d7896626aa26ac4b31e9d115e25083fa889f12946b84411885e113a1f8c21305c6136426d8b49020a3514a5586a5166a1ff4a47814700ab01545a086a90da238fc33285ef0c2a0bde2e7845e85c721f4100c0550082287a0fdc841122e2342041c08313e904760418a64822f12b44a2411384e61be2082c6a70d2201545a0810516921b2c36386cf165e2cd42eb81131c7e353436985ef1632045c37c899f258e25ec76e8aa70966183c40f88250c8d045e53a8055168209cc504411380aa2d040828b490d8e2cd43328e3e820b015443e8b408173041c7f24055822600f4381810501721b0417b87270e32045c22b805510d61efc1be91f929cd045e05c86c11c4d044e089878f05ed04563d3900682271c0c05c86c1007a00a400b85e51a8a338c4a68b4b15fe2b3428b8e2714f206041008155018a3a5a02ac01f002e4ff402a40b98e062dd428b82f70e4e1c64014801709aa00943dd80e30bca15440fd80071c4e1af40898a25142a02e48e291a910fe182c50490f3094e355205cc5170e4e1c643dd8017004a038c17b85e50aa207ec003811313ea389c35e86e1005202e417191d713f61cf412b8a0913de129c6aa8877108e081a05cc7270e321eec0fd80170a2e009407182f70bca15440898a1113ea1b8405c91d70e7a282425384c9108e21da05cc03d003e0094083810901d60dcc08a89ff019602e47be4115944a405443f8a0881731c9c39084d709aa40f481a9017006a02e408a411387e2044c20882e31f86047481241138226045c7be44119f0e04747f642e3803e009417143f1803e00948038fb70222421c8c882e3820e106c08441fb85ee17942a880170a2e0094071801f1b7a0fc417181070212106c7ff81fb0f461462171c51723ae324c1718a9116c62b0c0638fe485c71f5c39387210f46139c17187d321110fc66de8017004a038c208851b23ae0fc454882591585146e26b801f09aa0094083810901d60d4420d83731ef6406c80e9021202600d40f38220882336f400f84d5004a0474089851b020e042420d8fbf0aea07ee5b18411202a07ea28dc7270e4213547c08f7f0fae15d47c48b6309ce1f4a28cc0c71521139e0fd87a306fe) (q (ReplayFast.packedGroup 6 0x2b4a492c87f272e0b1451044b9a72e2c4422b8a5b0e360054396881d09fe2dbc0a884b88e034e2c3808457272e28b4492887f14e124961368257124a2a8a516cb4504da2a32416ca0504da27c2380c457147e4e2c22b8a2704b62494516452b82a214aa162c2c50b071b843618f730426115c00a80270e5a2654380817f137e1434959848b0b061a92162c82d058928e613b826b14e120b622b8924858b0b14381469d8d3a12e2162c45728020074011810716ea0b122d9c7290e4628e2162c6e1132a1c6c3969397103a1ca4391828b002a0a3400e828f0512008c3dd80e309fe17949998697278a1e3c42588332686155c17883490922119425888710b660b144164925803a009c3718924947321dc5288872908f130c54c8aa288af28e49cb871b002a1cb45348ac316221b84999938b132a505422b8a8d103a2dbc1388846958721fc5344ab7893209947a04aab8e521c6c95e848b0f760d1a416c82d15dd2a7e55f826510f52a661388a6094d34e5c5348af9087228e45ba8b4516561e8c9c58b4514e21aec23a87290e36005414480230f762cac07180c718b240b2536cac5002a008c53880e1098603148034a6988724e5c38d872d0c3e2a6421c8a6894734e5c51c871b0e5a281421b861f14da2a6617a88550dc229f2536ca39140a10dc534c2072666115e00a802708ad28e69cb84a190fe288222bc6bd0d8606021fec28b003a009c14784a107fa115a1ebc3d71471299e07b93ec87e70a2c00a801d05122c2c1f9445785160a3c22b455b8962156a528c4b10fa5273643f8a8c8d3b053c0a88a68854f1b6c0c682a687bf083436e83de8cfb005401180e1129a4b0a261c4c304b609944f844c394e2096450243fb835e27321efc55f27f50f6e3608b6887af0fec98584b3156e0f6c5348a3707be2be413683d7004e00740db869d15310f7e55b83db14d228dc1eb802707f60a3400e828f08ca12940db8a990316095c89843db87ae0f6c1ef84c30cfa29c4262801d004e12940db8a610d3b062c898467d89860f7c1ed83d7004e0fec146801d051e119425984b1036e2984533818b1daa0672261c3df07b60fec146828f098629c41308a6109661192261c3df07b613142528a6104be27c21efc3db07f60a34147846507be09ac12b826d13ee129450243df87b605340138015156e05e41eb90ec87b70fec98583db147e289c1eb8027002a2adc0bc801d096612c40db8a2d146a096c1ef8a4b1136296c42b84c314a206540ce44c38dca19f21efc28b02aa0c1488090df14a20f7c419911287b7129c1fd930a87af009c55b83fb003a0f5c26181b687af009c00a8ab702f20fec146828f07b611941eb8a3714d2102c57c84a51532062c12b90d687af009c00a81790812101c5138a3f094a28b41eb89eb04b2435a1ebc409080e28fc2528a2d09460f5c4f5825915550f6e1fd8ab707b6130e146828f0d3a28dc20584c315f11a76146828f0812101c51f84c3894a11921edcab705160a2426183d707b607245168a37032a0ea4528883323b1130e1fd828d051e130c2048407147e196e253846489872adc51b81e303b644da1fdc015003a009c10a8213156e05e41fd81b714da130c51b8a9914d2062c12b8eca8987009c00e821507f606dc34e86a1051600541448a9f1e163c047698ec707be0ebc79c8f371086130c7998f310eca072c0948a2d1e5e0654528865b0a86029254fc28b05122a7c1d48ecd07ae3bf254fcec307ae3afa536c027042a0fec00a8213156e05e451c8a9f14da2bdc12b814d1d810fee22e821507f52ade00a8027051e0a241e383c5102e05ea550c5e30e050fee145801d004e0a3c1fd442388462a82559c213091e4c2a54ac0f901ee2a52557c0150046038497780e4955717c4145828922e6458c83b90e907522aaa207c3a92432078c2074aab953203d457349a9a0ea0c8c84343fb87f60ff64d483fc9553028c9d74aa78f4a296a550c28b051e12b49e34a9d9602200c5aa4a4781760e5499f8a46872b289c0628a3286f30e246d7405b89520c3c1bc8213091611941ca839700b6034c06c802a9523171464c4a8b8f52475a542cd3317a61e8c5ed44179cc63f2a00cc019001e038a1e4c38f082e0f2253ec995103929e642b86b3125d29d625789e483f707ec2aa45cd8db217344e3c5030b790c5e18b89c689ab1ba426a4a5590621f445064189895e2952093c55f0b8e22d44b08899024e15e42db808109ba06224f7c5ef276922e62518381258120fe45c812c8307060c43b432189021b0c1908a75256517f696684c113dd06c62fe81b10cb920f641f883d0ad929d66548a4319fd0c9e193856280b70c3c1ba930700b60d12532c6e1197123d631688f50c51297e372887294ab1b8c4f28017269506ae36793f3295628c40d542a784c212641538242949f1b843608877030621e24bcc9790cc126660c68998829700cc02e814b28cd29160208a1a8133027c04c802a90d321a4348869710ee4c2c2a44a43815e012400b4a3d8d821b8c24792b3064253244f2934b015e005a518c48d0ef610b443587af0ad9060e3bb886b0f26060a515c835148928963c987790ad918769dd861d103904668e1908b02323ee250fc259114d286641a93a2942b099c22a4a118bde1b4c32248e99e0a265222ac6d708aa1be200bc01711d1) (ReplayFast.packedGroup 6 0x20401881e105e60ba416e919f040e45bc1d4806d2386046429c85ab237215045c9406da306422c02c94352016022c450889f27064b4c14b829d05360c6c3838003057223241ab403ba1ee00ec03a806d00f201dc89d8fb92372460c01883ee8077471c9c8803b23710b5e1749196807700ec8b782ef1f720b5c8c190f703c200c4a0b81e50a4e44ec31a805d0122227c17684fc807743dc01d91830c6f0b748cb403ba32e0bd47dc803b237215044ea932123860bcc8cf88c30c6d00ee8cb82f51f7200ec08f91c3286a402c455888700ba024474f889f00064a640088068915707848e348a5a32e0bd47dc803300ea01e489d91b907df505c8e3411fa32e02948e582f51f72230c05291cb232e0bd47dc82f3233e16a4019805d0122228444f938325a64e348e983ef21ee50942a091b9253219dc057811e87df02948e5919705e6467c17a8fb9006601742d48091114a3b8c45093830752276c14e831b0e0e270c1a883ee8c6f465c17a8fb9006601742d48091113e4f2431a8c17272246e22d4c1eb238d047e1a885a92016474474f91f9000502968cb80a5201602bc45587e2814b03b477b8efb014a3ee429d811f0fba18da052c7650e72465c0368a2d2372148405291c701460bc48cf89b500ca44ec87b8139117d02960239197014a0bc48cf91c70eca26d40328a26945b011c8cb806d0eca1ce42a180a505e2467c8e3853700ca019c513d0f703ea44ea461c539238d14ce29991c6910f149c8e347d58faa47423f1c7e3000509fe39b82f105ce0b6c8cf916f2306019c4618887227643dc13f89b28d1f1e34a8f41bd8d6e157c34740138026003c0de42cd88320b322c9c5d10b2520b651c882c942302e455546b58cca2842111c6b5044527fe10a907a8dcf149c73142498dae09221fdc42507f506c637381b093e32acc51e48bd84da43520fbc1f71179118e2368cfa88b7116c23149cd8f623c724c9c54716991f0e24d8efe8d2f130493d45a7a5e227fa230c6d90b4d110e21e8442865f085c19742cd89520b321c8c461072119f623d8bf08493099c124465b891a36622d9c6e5107a21da0c1c1832621166e0b58ada8b2f203c247816b264a3b24317859703cd160e253946e898728144f880e904ea286a25cc4b9098603a4551428f851a0a3c32d402789ba264a012ca05147e2ba400e8027095a07a458a81b70be20094551456f8962119208bcb4511062dfc9c5811682f305e45a2887d098f131c59e417990fe220c217817916fd131e21781cc83a312642b78edc8173015ca2a8a0509b2220c50d405781722acc25984d901724c7452280bb1566015c25c84b10bc216ca05cc05703a2131c00a8023051a166c05c84af051e0854232848d01c2074402b84d9019a106c7ff88830b0502e60e8888301710af640882bc8173015c5518a7109b2033400e80230cfa160c05c459b83a2136402b80cd0d2e1f0c53885e10b06166a3e1c88303a11a5e00e80230212475a263c88314e1074626c8a44819b2a1c13e93d0811b0234066405780ae129c5594057aa52129c02b408d84e6099c530405789064c2c34b81d10be219f4a3e84c7098a02343ce82f100ad1c0606384568d3b17448fe45b39106166e57484571545164e07c86148b0703140638ac5129a2caa295c5db28664f8a26ccce30399074610a81d0897312e455189f704fa2ae225cc4b904d2099c50244b9967a099450d445783ba03d491543fd81fa1f2c2e290c4878f1b04a01411796fe03a607486df106616ca074c87f139a03a41388a2081d312d42958b77139a0a2c074848503d22afc1e383fd11a24b1c76e811716450ff65af86b908da1ca438d828d0512089c05d8700878f03a424281e9157e12645bb89cd08da0a3400e802714420f1c52d81b9109206349638ecb1276082425e840b16450f1e35f81e90dc21c8c00e828f051228ac2188b230df60f1c1e28a9f268616cc2f18843284a1d045a840e995c62ddc37089cd002a00740118a2b16462d745af80e91d02032c46892c71dba2afc07591d725be3ffa1ebc6bf28050e5636b93a883d30854259930a83cf1b3c26c41dd8dae099c3e641db84ba54720ecd111224e0eac87f41d1894a120c98541cd88ae14ac38d872d272e44a440e81d1039a28dc52d8a4b10061acc21a859b07020e0c4f58a3514660c1c5538ebd148e08ba0e8c015003a10d49e280a4839b4e5c22b852b02f21c6c3969129103a0054013817f086a132442a82f5037f06fc0ee81e703d23e420dfc1bf1f92076c7c941bf837e076488741c583a207140e681d921c107160e88f93038a3e8a1a3c435278907460ee81e703a23e2a0bcc02708ae005429583d7090205e41a393970e521c6c39683950dc629f44ca86ff0d7e50543e184b907fa28dc5138a4b02aa28b21fec69d160629fc0a68a2c872b14ac22b8395083e0ff21cac347002a008c29583d709020384013845702f2007414481b70b0612fc4768a3713d60e547fe8fef075240022c1d40d0a550f5e2958457002a0a3400e8027051e486c9c5817926661a5c23284a5036e10d447683d6868f160c295847f272e0a341448703124a0e0c1a3859306892496394871b051a0a2496187018f760d32295c457272e1c044929129147e2d1457c871b002a009c396881d02fe14ac5984a2da1e643d44018a9d0f56)))) (q (q (ReplayFast.packedGroup 6 0xd402c80e900a5016638d87290f7a2b143d28a6d08362a8a029c87d008100e601c847d10fa073452240519d564c2a01cc03510fa0104028945a806b02e451080350072281443e8a1b00a310ac0e640398172128201ac0b9144200d443f8a04806b531c05c8a21039a21f450d4033890e05a455793ac80631554a5f8dc4800300c48e58001235a00cc29891c6806700e401a80010062155c0194035a32e00048d680391f7200d401891cb238e014c3ae87650ebe0b748c191d1233e0da403f862303d60d8c9a182d1000606d48b78711211601646b980511141014e00091ad0062472c39b836b238e00c48e58001235a00e47dc80351b0e474c8cb805f211601e4032806720161c2c0e181eb03aa07848cf913b21ee014c1de82d90272460c150946706a20f44084810b110a0044125864f02fe3a9c3e24067a32e00e47dc8031239639fca158dd92305019600091ad006225648e5405fa38e00c48e58001235a00e47dc80351b0e474c39b805f0a6a180481f80391f7200c48e58001235a016414090f7284635cc80581c303d60754024919f039e44ea02fc031239600048d687372645017601083a280773a2c9a5403380ba00cc8dc8001235a00e47dc80350062472c4db926100be00ec8e1405f8062472c00091ad00723ee401a89b3266a4bec73b4033800246b401c8fb9006a00c48e5805f1a4226cc4db933524c239dc0478567242200ca01dce0921160a0c01d405d800246b401891cb0e6e409c3c291b90062472c3b2829680a701740324051a706223c99a87a71ced00e601891cb232e00048d6827f238d00ce2f291c2806300cc018919f05e6465a018c03105ae45ba018c6372306017400091ad006a3bdc77d87450062025c87b80511142227c99a938325a64f2473e81870a8a0a749c686b106360e741d38053238600e499091b90cee23f460b830707aa17bc36c855f09c500e68e98749063600048d68e7d0ace061c9e492d30c6e460c3a28287099a3bdc77d908b00ce024c0018039063e1e7c805838b26fa46e43b68677182e26b41aa85ef126e0842033d18323a20d5c9ba4053800246b473e85670c6e460c8cb805d006a20a4297900b00060124a39833f23a24d9c84540518c6e460c00091ad006200d41734031800214cc8d640018062472c00080339f720bd48cb4031806245bc0008fb900ee15348e18033237216ac84580a523060b6c8cb403180ee00047dc803100a2474c313825314ee0f0c95e80a302f9014603b8515006646e43b191c700a244ec4e58957136e269a028c0011f72014416a918280a300047dc8077006204e40fa805123a61cd40378515006622fc8dc40518c4e4de2019c0011f7206442a1807723950006019916f00020b5c8e540338002472c8e38051237215049cf9183274e44ec0ea8033114a4dea019c0310002472c02891b9273e465c2a0942523a600cc02991c300da0bcc1d5919e80a700c400091cb00a246e49cf9183232e01742a0942523a600cc8e38539012222849c1938d05e6467a028c0512306000431b91ca80a300c400091cb238e149c02980330e96014477c94170eda44ec03391c3286a152c0348581201650bc00190ad0e7e0a6c1918e9f11d6052c2d781c325a60f44088867721160d4412584b680cf00cc03391c680a700cc01880012396471c3a58051279e13ec8dc854b2386014c8c18067a82e44ec2d5908b00ea047a029c0310002472c8e38051279e46e412991d300a60b848cf40538e8600cc43783ab27bd000600081312305000603b851500621d9400080531142227c9c193c900ce13a4045853f0b1a162c8e391b92016000c4e5829b227607dc8b7406780a649844db80770a2a00c412991d30e6a033a029c05d00ee1454040803100a645bc39c803313c602440e180670a7e471c8dc81d5227604e408c825323a6269c4d888bf25a601d43b882a0823304e402884e90b1a16244df93b080cf470c052811880a700041729196800301dc28a8031233e046c8cb916f0512014c176900b066e222453b91d30e6a019c89d8a4300021634a0f8edf01cd000628a8081023216a400040538eca01dc28a8031113e498496989b723d643f489d91d30272094c53b92bd00a50bb6017851505cf3a948e34131a32e04c48dc91c705ce07ac15d82d122dd04c603b853f238600ec03b853f2386465c31187e280ef00c4a128783109500ee3ee91d08063465c018919f026200ec8e591970062467c16e91c700ee3ee429e90f70e720bb4285918285db465c01882e785b2467a16ec76500cb0b648c14031806246e401d91cb238e01dc7dc853d232e43dc16e916f0236019420791830ebe0f448e8836906c50b7601d91cb238e01dc7dc8031237214f48cb90f705a2460c3b285a524c226dca0d8003069e022e3f391c2806343dc8e380771f72078401d91cb0a7a00c48cb85010ec6022c8cf82071b9e019444f89c122de4b4c9e487310e6a1ccc3c091d3000618d430483bf06720b448c188fd0cee0f443e581bb23a21e4c63182bf0f7d022e01d91cb21ee471c03b8fb9232e022c098c2e522dd022e0f082ba80ef471c03b916f0116465c01d91cb21ee0b6c17891830262467a14bd3b92305022e01d91cb0a4a14dc8dc91c30ae6264c3ea800280ef0b9c8cb403ba32e00ec17a8fb88077471c01d908b21ee) (q (ReplayFast.packedGroup 6 0x25f444b81991346184c37c815114d60b145478489057e170c53d42c5830621f45444187830e0b14166818310fa2aea166c0eb0f8e183c40f84d3099e134436c86431302226497f85be858b2b040c18b810d52133426984cf0c1e207c1a9897d0332184c0a88b13089e073e4418b46830f133426986cf091e061c36986a905ee073a0c3c18307ea2aea098c18309a6134410686db031a052c0c3897d130a225c0cc88e70262090c22489350d520b060208a1c8263060c266826315122e04a47814729561ff40984201899a134c26882008543134c26784d10db216d4a5b86428503134c26782808513095c4cb42018d6215e41008612839b126c0c580f5051105e626984cf09a2073407b86dd089205e214ec96511b63a0212ac4d3099e095214bd48d118d0a3ea5b85be851b065476e91810c890a2e35f8b688307060ca424289a9fa04b2141c1cd15810296245851301a64acc06c80a4839b03dc0e642818232510a13fd4310d2e0cf4387424ba2d2184a0f4c6db0296460442441d181fa07320e7d3dd2565060e0c181e90bc617040e881cf141e092c43f8a22849712cc26684cf09a21b0432d80eb13e227f43e389f301961e9c2bd895b122e4bfc2dc41cf83061b8c0e782458d821bfa0e7c1d103d2178c0e7887f16c1073e0e881e90b82073c43f938b151d07de361848b0a2603a4959418383d2178c2e081d1030627e455681f710fe2b020fbc18303a2073c53184cd099e134424793f3012e1e742588a9701f21f2c2dc896912ba15dc358889b156107a60c181e903ee231c5608929151d07de0f4818303ee231c56041f783d2060c12283c703a207a40fb83d716c109164fc83c7144507de2ed81ce83d321fc0e8c70303d2074499b87c7048a092c1ed8a230d7633fc07684cd099e13442e085e303ee283a12ac11912fa1912122c1e903a20914125c1d1030627e2122c08d13e507a650381d18e06178c2e0818303a207a499b87c70bc617040c184cf09a209145568b61011a33fc42b8a7b01da082c35d85b912d222dc08c86d916b2325c5df8a4916ae09ac5494245a66e1f1c25385c10306133426784d1048a1ae4063857912b6245c2dc85b501da1b6467f946f1569091699b87c70b82060c122938b14c5091626684cf09a2023467f8a8f01da1adc0fbc7a30b72311c2bb41e983a2133426784d1168e2cb455286b70f4615dc4ad891723ae03b42db86d910822cda0e8c6e1099a133c26886c125da2cb455283f5096603ac32d8a730f8e2b1c35c87a70aee256c48b8f0d0b71073e26684d108c61ae462641cd899e134436e936b0489060e9cb8182836b176c2bc41ab899e13442e385b68323290459993ef14e5061e36d820d09a613443348a7912fa052a0c1c18703221c0c55085c10dba06ac596938b030506ae42b820d099a134c26886b71262256c996419190fe061a0c4c6bf26ad061e37081890e061b7410684d3099e13442e08187144603dc2db896912de24bc47384491e81062635386fe830f1bfc3618a2304b22a3a0c1c1830d761adc53d418390ae083426984d11266226426784d10b6a1f1c99b4179919a24ca0b0d0511269052e26984cf031a1912098c6170cfe186a08fc05904a9039619980e480f701ec617411b9d12502c1bc411989a2134c497404980922c7c0bd4117891e1a1200ac4a709061b2c00a41118916501a00ac0150305041e00a85b281d300545214099802a0262070c0151449033e00a883c819b005451840b9802a06aa052c0150311025e00a8a4e80b7005402d4091802a2a2a047c0150bf9023600a8320802f005400b408b802a112a03fc015141501de00a82c0801700540054071802a0ca2036c015059901a600a8a0880cf00545014065802a058202fc0150b4d016600a87a880af00542a44039802a194a01ac0150b0900ce00a856c805700540154025981a2eac12d8bc080471a449a5401d8396078c8a140158172007400a8023039a121c0f44023804600e200ec0330046009400e80350be241e454a89f701fa280201ac01d0ab500ce00a8023003a02e45088033039a00e2012c57f140a27ac13089f6802b0054011c01d2819005605c8035002a00e402f8a0500ae00740bc83f2802b019c02c806709b22d145388035003a00540118a05004a01945624067817200e201ac0b9006a019c21a803500ce00742644067803a0a2c144882d27a212e451f8b3d0dc6019c17d82f9039a01a4421860e80d3202420a83ca80cf4f442634035806a12d40334035896a015c01a40678172130a032c0e128bd017e26c80e880b313640e6949301d1014623481d0807300e418c8b3c8073220c43e8b44803b00e405c801d022d00d607480cc803b016401c803501721ca4391871b0e5a129c00e847f06fe0a3c0f48af3042601c455f808d01ea014200ec039017200d402c8b7f0bc21ca438d801d00461ef4571805f157e099c2118b23093a041c14494b301ee26a202fc215051e475c24080ed0c2a2a3202cc3810e521c8c3e993368073016401c80350172009600a828d003a008c43f887d148a073424281e900be0194a4983670afe0092032c1cd090a2dd4492405f83d22a8c00a828d003a008c258836726164c7c42380f700a1016601c8035002a0a3400e8023070a016402f84b106ce0b1202fc0530069016601c83850172) (ReplayFast.packedGroup 6 0x52c0c181ab030e1aa41258b7303222cfa0c3c48f113606aca5587fd03061334269861112e2245c0c389e90b061f1c59f86d5011d061ea5587fd09a61334247889b035618440cc89a107ea060c5b985cf030d06ae5ab8b65166606463728014830f2ad436b8a1704ce1be20a5c48f0d9e060c26684d309a2159c9f994ab11361e743fe8e03049604645b9814b16c905864418b72829718442eb8e2d12ed0466403874f099a133c4f480e124d1045e0c18a8905aa008c2c18a82811f133c26885cf0b69008e0c180231512023c37b814b14c60a04307408f8046023c08c8a730296298c25281610046052c531811703062a2436984cf10ae50c43078185021a3bc412a414b8046046453984a7041a045c0c18a890da6023c0a58a6f032a095442b8161a8fe2a3a0a5c1831512107473d813190fa2a3a08bc0230262045c53941318046060c54486a904862a0208cc023022f060c4418a888047023c0c181310046045c50e811927de092a08cc18316b6134c2678119122e25ec36c81ab0c8a03b407b80f9030a2aec82e8af082331b3c26684d112b625c408c8231036904660c184cd09a6051c0b5861316d5045e04781310046052ca4781190da6008c26684d3099e051c0b5824b16ae184c4b8819912f6268432281850ba21be413e8267165a2ab456581171cbd052e047813102321b4c01181c3099a13442ec86ab291e051c0b5931d017615e4100895d13421be413e82670296064208cc023141e170ca47814702d6284c4e782008047008ca4382cd02c20a0c4408b2d0bb204641068aa5030e0a0640f80eb0f8e0a8208cc6d310ae046414089a1103e1be41338186859b521c011818305a108c60c180bb019208e42458adc830f22043078aa48047060c26684d3099e288c5b08b810bb21b4c3558187028e05ac5b88613040225c40cc80bb019225ec4d08ae50c8a1be4245818504fa099ca038b4700462b020c3c18317021aac36985d9099a13440c38d1d168e09f437c89a112ba15e40648ae5091608c20c3c18317021aac36985d9099a134c26784d1017615e44ad895d12f6268432286f9030a09f41338b47030e2b02141c1830d5a1adc5ad424b8306092c5b586b116b5092e35486ab16ad04c6047824b058a21f409841619102281a098c161047604c41f382c514462d1c13384990ba20a0a0b0c13102c2057c560416182620f9c162815f11022a920afc16b046a249c0af4131858a1b4c09882cd02c227e49788881016a281a0b0c2c50da604c416686cd02c22ac4493888116664cc406a800b2861058616286d302620b3435686d30d9a133426984cf09a24bc4493888105ce058457d82e115350586369816110061bdc7b384cd099e0bb47ab8f4b0a7e3cfa176c4cd25ae3cfa173c6ad05ce3bcc0b042e7899a134c57d900d028e184c2e8845e859b1b345608b7114464bc495e892716262b941668b2505ce2d1c13e8407131e24ec259807f120e24643e18af485cf249c35486cd099a134c26784d105c34034998814701aa184c00585d112e2397c48b80ed0b6d0b3635484cd09a6133c26894bd01da17442db8969113206644d286130df2051c13e900d168d04c6162813116e20b34511428d89a6133c14642cd84ce1aa410686d305c2112416693b7133d0b8635486d309a61344497824d93420b32098c20d0da61b3442b86ad04aa0654978885711020934240831d201a2c6c0a38130849b2ccc0b08afa82bf1da422980d502be002c0158451279a093216bc4af00b209320b0c857099a134c26886b310060582125c08f03060b04a5587fd099a134c36994870b2e092c3548611033226844418a070bc21be41fa826715490b362e886f88497220c599414b92562ac2098c4cd09a61344354824a811f060c0478a59145204c435486ad149a4eac52e41318306296436984d3099e1344098881f06a625f40a58a5d10ae24bc1068a2f11020d04520414b891e060c52c84cf09a604c440f835312fa066426694ab0ffa184444d8a4c826304c452e818314b21b4c26984cf07ea28bc0a584a7095a290451d82690519052e1fa8a2f0306296443a87c7059a052c13389ec859b060c2e78a588297133c26885b512ce1be2098c18310fa2962047c08f029604c40c682cd11060614a188aa4859b06140c682cc8047129401142cda8620b820a5c08f02620b5c166814b06820b86558943d05b721f456042d78262023c166814b05ae0b6a16ec44307c50b6e26682db291e220ca558b330c4e469216dc4cf09a61b4c322898512460b6c4408b7115823b7c3748d4d0c1e2c4c3d08b2485b71b4c5a388570d5a3bcc12a42d784f209ec50342cd82962a0416682d5910629ca166ca6304861ba426784d30da619144c28923287a44fc65c8a8f14de207c42b8281088e0de42278a6a84871ab416641e98dd200520a5c4cf09a61b4c3228985119e239c10681e904c6090c22482550d4e1ab40a58a8114e60b36a1e8a8e8297098c120826301ee281c806814703e2101473d8a22811f04c40c18a8916d6023c55d86db031a052c4c288e7143a097c07b8240811f060c37484b3011e123c5c082cd05a321fc59f42cd8902129404742c583060b020c3c4a500464032098c1310306061c1668abb04f227e20c3c131030e060c54486a90da604c453184cd09a6133c307881f06a6))) (q (ReplayFast.packedGroup 6 0x1aec075860f0eee01844e280f90ba61e5c4dd8db7059a02ec2d085e31c8a022409688b3116e3a2454985fb1c22394c0a3881707990b3695a8894858b09ac35d88a7018e1e8c1a142c1a71602d20e6c25f0112177c0e642a181ea04ac45888b3258e257434387cc840314b405ac0b504010a7602c8314851f10fc1af40b590fa0a0405a8200836b3b444538dc082334e4c1488de3073102d643e8119036a03a465585e10dd232e407588310f9e1b541468e25016a347c357860b0cea0d2c7308077068d0a3637493a501d601a43c6842b278106d608c8341283206d4074411981d2010443e8118850712546af411982320a064418e5a82330464100c04101d1046607482010232092c0749477202a21f412acd1f1b9a1abc2f09488849721f46c4420184ce09e462b411990fa04620e8d44d118906d668f8e010b26373208ccd891c0250646778dcc822f062c22a40e98232074408b943123ae03a45d79397185606d413a8c10836b07440da8b991256045a0dac11703a2046413783f5175d045e0da8117182106d61008383036908060da8201070a074420d81b4840330b45eb81d110fa30ac371808d132a2ebc2278c2517ee51845ae8c1e83a32f1408c820103a23042100c24b07e20802125cc2d0402095460884a7258a092a12acbc502320746134825b03a1092e5eb82010496521c5d7424b84020464253842917ee2f1412e8c2b0dc226549998c250d7e518460f4201978a04645cc825704c607465d7938b185506d60e8939703690746616940d10fe30420dac119185606d4608826904ea2f145d7943123ae220461680e9a91e03a498e41b5894e06d499d8bae836b0464615826f0c3e2e620d5c6dd0485025e2468096823306d46088119035506d60d586e1036a302c5d741b5836a2f9c1c081ab266e1b849d281b517ce01a49768c2d094e28ac602861f25822e645fb83890812346461284350d1d06d6a0c81ab1456301424d92ed185a11ec35d820b10ae2f5c18387a5017e2fdc1c4870d253e23444eb85fb075e21820d5cc2b03a2129c0d58c2d040212340da8ad917cd06d661581ab185a080436a894d183e06d42eb943d184a1ffc5d7835104862f14075860f1256061c5cc8bf70ce2182a121c7cb01fa1984118d369152108066158bd703a206ac6168483040250fc5f34201836a2ebc0d58c2d00aa307c0f48cef178906d60d58c2d18560fd4a5593f3091e1b3c5e2874f0dae06d45eb894d0f5e307c44186ab0bae3044253889b019a521c02b8875184a2e643e886710e322f9a0dacc2b036a07464418c10836b06ac6168c2b07ea2f1436b93f329561d3c247889b29e6201ca438c2517ee2e64677867102a22f9c6338069120630120d5c87d1855030606093a8833710c4940419190321cec0c3c777138a251a0bcc16329f505861bf842b100104669cb811790fe30b206dc06901d5023e3be823081171144a37402380460b14045826f04ea09740478aa5145e129ca3f82da811f0b14011808b04ea0974121827304de1bdc37a860f01d6207c3e3808f01b60a8459b40db8f8e207c06d892b13d9036e1508b78811f21f4162408b836a022c2c1946f0486124c258818703a22baa045c2c510fa06d40118117094e022c0b0943d16ca023c0c88e9d128e10ac40891e90d221b2c01c875316b210b41e585d715aa051c0658200811f06d4162887d022e022c0b0943d094e036a045c1b5058a21f408b84a70116023c3788119287a036ea3f80da8233008c16286af04162b040bc8a22811f0b142e781170496008c16286af03361be440f899f011e1c9a08bc08b0496008c16286af166e2a945a38187022e0a3437c8b17133e240c047c917011d045e59b82c50cda19ac08c8a41164e203c496408b8496008c16286af099a1344307881f022e2cdc5a381870336046436382b50116196c3ce8b2d158e0a742bb41878b9e0b1208bc24b022e1ba425992cd269603b40c281868337008c16286af09a6133c4c18352822f008c16286af02c224ac0f4943d14a606ac5ac8b650bae053c37c819b022d092e36a82c48487160c4208aa484634d0c086807909c9073e1cb8f14836b220c162419196ca2c1c16280232a3a055446a8975022d061e36c84d3099e134430780eb103e1f1c147864a8307385c4e2413184b61982011c18300460b02026c0691419008e011804d03222a0c3328a81030e04c20c8c04d0b060b520c3c04d287a0b520a5c8171ef1036e06d86710321036e526866d16c90136011887d039e06d406d804d020f27a49f987790171013636a83f5029608340268269030e0462026d31d27e601343ce94ab0ffa02eca478147099a134c2688eef0dda1bc449893fb234625c4a46823116ad02e624789e900e21e4c05c40cf819e041c52f84b10ec108c626684d30d5218620c3c1870355036e9f984cd099e4c7402686f5234103560d6931d01aa036c01541b596e219940da41cf90fa008c9d5823114ba0f9c0e742318cda06d64418160835706ac338866d0b062d920d5ca4d0b0606463328a52830f521c08c414b956a19945584119966e19945994117899a134c3548612811f1f1c0474023822e008c0c181190296058443e8b730b062cfa0b0cb790b062d1a0a5c87f0306220c5c041198306052c0b094ab27e6123c44d8119009a4c720a5c48f1136) (q (ReplayFast.packedGroup 6 0x1b7407b8200825b06d4074812d006a373405282551a3e0a0472d81e5266e1f1c062830702620a0c6c482590a310a0ea458e2514ca207c99b87c7195249440c283591c790a0607481b504aa347c13880351b9a031414087ed1b110a060da80e9025a00d46e680a504aa347c14081e583ca3802140c27100aa0b5212ad38b014b06d473980e90bc200d46e682811a3e1abc13989bb04aa03b40524281825a521c140413181da03d4052d1d71b1100d609692a7036a396c15180e9026200d413882651a3e02946c4403589620a8c0da812d01d24e2c68f846d292e0b3c3e7883503ca015c71e82831b121e341478f4110f639ac9638aa11276398490384bd0e82101401a8854826306d470080e90546396c1708d8901ea099424b938b1a3e11b45158e3d0a5639ac5508e610ba6042c36e94b30f9604c443d80bb11be238c96388b7121a226449d835d0b7616f425e83d90d02149c2948407044a434486690c91c4a051c41889c510860f32170d43123ae07dc68f827116d21c0c35f85c11cd6118c06392a885ab2dd4735422788e6089a166c2670bb21c02151d419050306d41408e728543096416a401980324fe20dac1b516ea0a8a118c47f070620820dac1b505460a84166812d043603a425386e129164adc4ca847f01ce0b8414c82f304b208c480342f39af636046a994611a610b36096821b0dc6129467f8ca90982232c0cf861f086e4cdc96f94850022355495842a1836a0a846e5812c85430a8c5ba82a3025a06d407484a72716338468892b708fe0a820dac12d05460b340da42b184b20ac2166c0e92716079443f84b1059e525c3e780570f1a1f1c5158e2b1a0a174c35d847b1ad6096424e82b101ee21ec36e8f41137639344718db71542226472285bd0a52149c1be924883cb12c416794970f9e015c3c6807f011e5214278809f0aad06d643f82a30dc20bcc375812d038603a46828a2b036a096437f8d6b0d7e12cc4d7860f01d639342608831018e1e8c9a189c5290a258c8248515207a405c33c806b0eda47d20dacdeb054628ac715849b025a11ec35d86e1038603a40da8e4d0d7e2a845b48e450ba635ac08582ed0f96146c43d86610dba52cc6db802f11be238c05d88b7121a22644de8439044a0d742dd85bd028e15740f285290a3a3ae484f90cd21921fa485a91f90f1a0ba442f88050c3a433a0dac6bb018e1e8c2ed81b5059a4bfc6b542f3a7160a8a16dc48b11fd0b0616082da85db03dc07c8d4285cf5134a5f42e185c203240638cd285c337040628d1085bb1f4c79d42a380a603a211fc5e11cd108c63d187a51b8108064dd930914cd04b605a8b75025a32ac07482311cb609dc73580b50402362424c823f1c020a3e37094950f8e03dc36e84de847f04b41008d89195603a41188e5b1cd602d407a849904ee0b742568e3d0816062c151823f103e238c96388f7121a24ec3e3828e85bb1b8407a827710f21f1c39042a38932102c0c5823f11c62384963890d123a24ec16e4201825a32ac07482311cb609dc73580b505c2080468f8463018e1ae446b88b512c20a8c73084af0dc6183c43c808f0f9e176c2af812f0af2015c04084dd0f1a155a170c12d195603a41188e5b04ee39ac7008201120a347a118c0e9016a04b465582e1025a39ac05a80e905ce362499b938b0f8e08c468f42e7825a39ac05a80e9011a33fc68f80ed0d720b9c80a94c11b990b9e0968e6b016a023468f8e010f6601546e642e184d6097c68f808d1b1104560738299022908c606380f7046210eca59412d90fe04b2141c4990505029636180a48047008c446400d8046003216dc0230e250b1601189ac8583008c44842a19272334a096c0b516ea04b464e82a1192202d407487a328ee310406386b70dc23ca44b288db143e315c2279015132a31ec632946119450a8609680b519222dd463780e92716310435d8c9d018e1e8c2ed81b518ae1b8c67f8ca901da061499b8a651a9a113c3d987c7103e321c63d835918c906d60638259054104b6160812d036a2dd405a42318dba07ea0dac1b501d208c413586bb016a0b841628d7b0dc229946a6881f1c6a12740c585d301ee046c4dd82da858b0b1407442e1894602d407486e3089e265480a82e1018e03146e041b5846202d417380e904d61aec25386e114ca353440f82ed1bea35ec71a849f01ea062c11f811b11be386445b92c1070606d2176c6e11a9a03a413588a7018e234446b92c7116a0bcc36e82ec85e73a0c6a142ed8f9a4ea46f042e7816a1b8c2528ca91a9a3582170c17d04d61c1414c80e7200e3fbc0a6894885b737040b08e1885ab1b7407b81fa85a31acc4018562846302d4074823116ea3442118c6e11a9a33e499b87c705a232fc12f86dd01ee08c495042d1889e26546768d1708ea10240a8838910060ec498c8eb4854702242ea412d81d20b04682826b016a04b46b586e11456265436e8e2b1ca607be24e818b03db053c567412d816a0b04682812d01d20b14726826b154239140f680bb03de22520f6c0e904d607b46db8ed1018a07be46b88b505a107b607480890c1e03ac3e7805704d61edc16a85fb11aa13840f784e5030a07b20f7c36d05460d220f6c1ed03de1014339868f1ca50b560a3814d1c2227fc1da9280825b04b468242d181125352096c0e91bd60b1472686bf04d6) (ReplayFast.packedGroup 6 0xc22225d3a91c55108e2da863f126110564d084230829111e137827917550a3e204828e81175284045444381ce0dea0bfc48f0d9e4c74a64948f113605fa02ed43d1e5a017221fcb9f01962ed21ecc2630dae0f62211c99f13424b1c45b93a91d123a046ce441d933e268496388b727523a247054415916e103e7448e811a49022e2c1808a87e730d41398b8c87e3097462243ef9d02032ca7643e78b862c3a1ecc6710c190f5e338808287ab330c69a859317910f4e0648654879b3a0466143cb8f461e9c63443a78f461e9c69a436b86d6031c0648cc486d726e45d1404f8ba2013a188c72f06210d7e133836a862b09c429541bd90ae06f20dfc1bf074d068e21c92b081ab068c06a411188d2044211fc3b1047d073e41781ce833b101c0ce42a984ce115a0abc6bd11d1044e3578112822f095c2c840b38a62361a04ec2571579017e109805e8117173c441809d108202cc6f38c6d1a760d5435584031bba12740c584550ce237a4045889a813b220c04e40b98daa1be204ec09d01662104372883305960c5419f40278176009a04ec09d093e02cc42083cb080651bc228889b0e1202e471481171c9502e641986e5062902764208d6701660f2c0ab93f30172027470b4157a8de114444d8d690ce21aac65b81570552352a0abd46f08a2226c6b4814f0ce227a441986e50d5620440ab89471d3a1a4c02a8d29085a1b548fc80e10df2213433189a3080a0d7a1e5cc8d0dca313c4198314878f0aac95f43bf81962f421dece811d12367a1dac62519e50dfe0648e8286ab21f46f7433f90fa394213dc14f1c1d02ce19f826904f62104059887f18b505fe74e802102fd0cfe42080b327ee098c165c87d1add0a8e9b18a9081671b944f4884109961b3c98e948f299202cc1aa82a28363125424b8de4809f170c606404b855a013c02581e680bb017498e4133867e3a1a08bc671022d049e3fb81b080b7031c09388d6803f0dfc00f82cb00b500b601693d90f3a04ca1d8c09d0762132421a809c87630e0c04e43af840e094c2ab4047808e222a1d3ca571f1a3ec40f18fb487471a8419f43978fe61fdc428436b8dae17ac0ee4367a212488c0e4914486c71a4c19492970cb10cfe6858464862300ac1499376815f0c44057411188ea11cc684409d813a033c4a681111106303442094a1177a06ac5f043158abe03f42a740cf91060bb204ec3670dca20cca37845d013a17d436283190cb20dac067409d90660444375884106ce4af4a50894d0806220c2e883630bd20c5419f809d10fa395c3388c94867f21f472b8d6f1c2a342426d833e86d7204c3c6884a86cf220c37585e70ba20d8e0888841294205721afc4e110d90c56085816d210505760858314813b135c0ae85070216027218ad08102db03dc07c8d3a813b10c418a816d013a081a1aec6ad0d5e34221acc6af0d52340a0d6c65d0cb206b44a8435788de11b45d94355842e0f4a1a9c4f10aad0c5618a80d700550d3e2828bad172e05345fa4349861e15ba06fc0df0f72167a1a3c48b00560a4c0b38238868b1b5454843438f2e02dc288433f83ba4a846ee43338d9e20dc06643298d2637c2191c7b70f6200ca18ac31500550c86187837d06890c7e42583bd10a50c763c3878b0065047e257811e863353444e643158e5e40ba17cc31306990bce0d682f28527034c14942f78d521aac6bc411190821bac088858319590bd62af86030aed0bce0d1802a8223160c08841b18e5e1192088c84106ca06c4179884104d222040888bc885e706c4420836502220bb643e8c1482230b6c08841b18dea210413392bd04fa359c2ec86eb10fa35bc74682ec8223523c98e815b01a600ac0d681079066041c32f40af81a64ddc34a811080f30b6ca5d81a90cbe06c47fb80790d2600ac057811085db179c91f423f806a03a4375894d047e179c176913f05e50bb602680e9202a0bb4085908085e7013425380350906085401186e90c1e03ac9d282c1030e1e6408c41df806a5154026412f83be04ba121c6cf0485013602682e1a72e00d216ac48d11350b062168056852b015c506404d81d20134020429381b200aa026c03501d20134133827d04e635ac1fa8d0483cb0a4c14a82c0809b220c0748035009a07942e88d050d5e0b846db89bb005203dc72682d51ad50b86682803501d2008c4a68d6b1c9a00662f380f7018e400c00c908083cb220c6828deb03ca164c6db41e59bd634140f2894d01d6183c72687c7030e384436a80f908e607ea16ac0eb0c1e0e8415b4023885a03ac15b860e80130024011404d91060132121c2cd0962123c10994f3048652ac9f98807101a385c03489fb120604ec1cc802103cd090e24794ab074201c44038242859b10b4066877b048701a44188a0c809b00d41fa848f01d235ac36b94ab27e6201c406804d1b6e33bc6f5806912062834715883100e23934064944e809b25343d78e4d00ae090c0268dea856f20ac03442a3891e53cc44d817e82f317e40bc428f82a207c2141c0c90f4e0caa140c7cb221905063fa81410a1909563da87af006507966f58d051ad60b344a68e4c836b1b5407c81318f962a42096c68f00ad0296257830f09160b6c01d82d700b2002c15b92cc8077067c0ad803a806b06d41408e5b006a373407482551a3e031405293370f8e174c0968d8904b2))))) (q (q (q (ReplayFast.packedGroup 6 0x38321cac8831c990cfe441833e87273584a1840039d1223542708283000638a20a9d455017e0e4c375808b016a19b42fb8001227e07c41258409031e054a02ec05d0df10e4e05f86eb011602d433685f700020e540f383930002092c1cac0010dd6022c05a866d0da6253c2e785e7053207c404191bf044734543d28cce82a7054c1114393844607c4141c40902a5092e43e8e38844721f468a41f190fa38720a9c1531d11079e0c7818d1ab5074624e81998b9e1152018c03111a1061e60080c51b55000644180008127103423484bc800710342c740018002000c1fa80928007000c000808b0126061c1fb85d70d56183c40f81991996341489f87a70da619b467986f9031e267c4d089a312f625742708f6d0c8e340c34585ed10361b1c407857719d2137420492e70c6106662eb86ab03e21b4c33686f9133e268445b8199077a3a04111881b1b69061e0498001004708542468023096603ac3079431030e01841f693928277173c041412f90fa3422049c0010006183c40f80eb0f8e022c20e866d0da61aac06791d7286217646e380ed030a0176a75899e8007022c0018001003e0faa018c97b1ed9007e075860f0eee1ba424184a5042a44fc22b82c100462714189939315be37dc148400380020d04001826f04f221f45d9400380021aac045860f103e175c43e9419006a1b4c33686f9133e26844bd895d227e000c5d98cfd19ae03240c787a70945000e35586d30cda1be44d288b5134222dc4cf89191d022f6c6d880311282031c0c7843b087a04bc1f140018002000c00f83650002000c00f94ab0ffa123c355808b00ba35ac2eb86d30cda1be4a79889b1342352c2678d6880bb0004001801f27e652ac3a7879d091e084c355808b0dae01743df87950f26175c049866d031a1be422a899f1342124c4bd895d10ea119440f86470d1615f405d81e7120604ea049c48f29e6226c4818e111ca60f64715405d8dae0004001801f29561ff436786ab0116175c16a94f3059a0e4c25b86f9031a268422a8199093e37a44728dd0803f129c957805c80070004355808b0006107416586d30cda063413185d710fa1be422a899f093e127448b897b1bde38bc41a89030f8e1f3c3e8855f084616d44c385031cae3924261806723fe0c72001c00304c609e443e8bc88007022c001824b10fa506414c83a71a5606ec6b1818f2271000e355808b0dae175c43e81df0cda063437c8455133e2684222843b093e12749638901000634ac6d882831811000e00187d91811000e74780ed003e1f645f540018116000c04984cb03a200041ca8cb680031aac36b85d7079a3414336818d0df211544d0849d116e0ed441a890309a200021e6c5d70dae1aac0f8866d031a1be422a89a1093a22dc1da8823077907c60148db683a3000c04984cb0d56022c0e88cb71ad6175c369866d0df20b544cf89a1099a35a20e8c6ab0116083436b85d703a23414336818d05aa1be422a8d03133e11244f741d18dae0744336818d0df2020c22a89a1092610ec45b909708ae0b5470741d18dae0b541c986f90106267c70892c71046112a049c6eb1b721aac04581f103a2175c1ca8cbf0da619b4a1e80930df232f465a899f134617bc0c7897b09c2191c147881f19661cac65c43958bae1aac1ca86d30cda1be44cf89a1116e06642078e810446117a1cac0291a61074604581f10d56083436b81d10cda06342eb86f908aa267c4d0843b0892127445b943d01260e544f78cf6872b3a0484b8dac83a3022c0f884a70bae50f40498f2d0dae1aac20a81d10df219c468b4093890635343ef89030d222034049947c86130f9c74041f1894e39ec2028309072a175c22b866d0d561b4c37c89a309c226840cc88b7133e0b544a78441031e07c41e68cb302a232f21e6c66d0d561b4c37c89a1033222dc4cf8083044635421caccbf0bae115c16a8d531b021b541eb43099cf6101425386ab0dae08fc336818d0bae1be422a89a3087612742708309129e115c16a839519ce054467b43958106341c70241d1879a19c471d8e1f03a20e521e6c6d70df2020c4cf8e07258e0e52001c6ab01160f34001841d0cda1b4c16584d30bae21f437c8d090ad236ea269c08b079a000c20e866d0d561b5c0c685d710fa1154684849f093a020c6f78e2f1c2a125e4fa8d4c883b21f472d43cd90fa125a001c41d0532022c01a866d0da61aac00183e710fa0f32001c0350b86063433686d30d561be422a89a10876127445b887d000615547408bda8007335c67e87a7106a240c00184d18f8e108a20ec6eb1b72022c01a866d0da61aac4a780bf083a0f9c43e8d57118a330a20ec66d0da61aac0c685c308aa1be424f849d10fa33f420e81611bc9133e0cc88e482a705340a944cd916e066411144c788fa486a261c0771095108e10686d30d56157c2e186f908aa267c2248917084511062208cb48973063c0c68d58896f1b543558d6b1bd6170c38c43cd879a34d2251d4e30af9128640188e4892f09bc1318cc288df205c42a445f903634ba0b9c87d1b75058e0c7818d1775047e0a3817302c607c40c2811e87d71ba425984c12862475c10a848311de39ec33d83ea882b1aac4cf8415258e32fc1ca8cf888af12144088947085a1ebc43444419aba088e10585ef212e088c0a78613088215aa184c66d04c6) (ReplayFast.packedGroup 6 0x60c259946f0dd21bac0018411002a02d4223824d00a6369a126c6af0cda1b4ca5f88b70499111e43e8cf08823036444183f303061ba46a684b328de367c6748385018a475ca188fff0026327a1f9c6eb06820fd45f781b380a638520c1c3f304de09e45d2416f811e423c79d40d9a55633040c18883255603640b788170821036626b804d086212ac06c81910dd606cc3328c0f00a6395a0d9c191019e06441f089af025e09cc05c89a5116a121414f81b283074aac66092ab11061ba4259936103060bb443e844688d717844dd42f989360be2223cd090b2636ea17cc3070daa03e42e8910d28da243c340844683671ba4259846b0d3a020405d82ff01d606cc8fc82f90fa5128e6f18564892316c435a44898cca19ac721446b8ba203e441f80b888c7157ca0942c38d960b0a22fc49108450afe75d8e9883071224259881108ae219c07582bf03050b766f184e4849f1994587415f90fe2fea05bd431033e475c26b86e9042a1b340af84d5016e1a94286871f0e4a20ac16e41fd8cca1be206cc169275a3ab406c80d30d22002c127951303f9112e05c89670b99111e4b680b888834bc437993ac82eb205c0ba84108173174405c42e389320b8a211c215096603ac30791d7084650c221ec49f25350c9e3e583268877271438a931a864f1e94183910d064e24220d0c4ad106a1094092c1a102490c9e23a885713b20c9a171c26105c505162298144884719ec3f24417a1e2435c0ea8f8c882b3f6c27585251fa5103e0c992cb10390fb688190db03aa3e3a1f3c77700650f2e00987c4874b11dca3a43a18bea23d21a7c19525ba3b72190c67f0c890b0e30780eb1056018416192f2862f03b42b842cd8b96271a161c3a11136203c15a845308a2320c3d68057006621d43b7884a858334f4886427f89620e8413f807108a60b04034831700650b064038c8284ff1c743e8829484e319a46834255881a244c049404b891e1b3ca2c804a848f157c13841f7a6d20b0a09dc4b10275073e07e8130837b240c41a842502ff019c427415788724c9a09dc2cd0d22525443b87cf058103fe034949481c7353441a8903084a1a6434887d10f9e073c019880d01fe2192046c6930f5e095443182c10ff500e6071827f0276160c01c8b95011a4e2c61e82591196314a046c03919364bb46508b9514ca4e2c61e825918a602fc63b817d10060554198841b202a132414c8c61108a1e948934039a2524bb401c81570f461b8c25284c1195202342b28b6d0662405420d8299064240920abc08d089e1b8c25284c1195233fc5ce8ca7188a31fc35893371a9a031c19e89d311ae4b7c4b080ad02ad00e601a938b02fe07dc3708a651a9a4e9405f85ef0f460f3c01c83e7186230dc1e5820d0db603dc0de849d11ce091a01cc17d171e0d3c1d2803921c90f9e35882591896031c401856307af4c4c4e943cb9862065461b43a582fa2e3c5c6834f21ca200c3a790e6847b1b6411e41f7973a316c12c8c4482ff31545cb8259187d055e1e58516827709fc071813b02ae05fc64684b3012e21fc650417f84fe038c09d815702fe2e442ed86e323ae50c4259884103ee025c4ca804d18723254647820b0d72031c42b87a30bde157c36c93fa82ff038c13f813b02ae475ca18939703ee21fc0bf43318dc650c42598a2b10823582138c6d9293d05fe62282711739055e9c580a8827709fc0718157027605fc62f8b91191a03243d1885d0532475ca18807507ae31b420d9025004215920bfc87f02770f6c64a8b9d04e23114515813a82af05fc0ab887f1919055e13f817f0d6e217442b83cb074a317c6278479041a4e2c61c80cb0abe171436e851727f60cc44b287fd11b608a40a3860502ae323a1d2c87f02ff038c1d2817f01510e9664a8c5b04ca2e72068c3a501a10f8e35e862c87b3239c0de43d798be24e45c843cd928612f20f8c6b90f4e07c20c8c0eb0c1e08540c840e381c609fa1a4c7470e82105a18acc39191e055463a40e3a72e038c13fc0411735038e071827f28320a641a48c610f4a4e2c5158583187a321464e8b95018a3b4418a88d1104a314a1a4c0e328320a6413f87a32716039c8038321864203240638c3286432e140658b88862b0234a78427f99422e749c58c45018e506407382990796401a0f8ce810196235c4b0851681c745d4071887f191a1adc3d18a2b172207c4627813b18724cbc45341f19722176c5158c8103e2525c3e3855f25421b7407b927881c745d46508c95145609fc62d813b188a1ae40718c6907963a0406588d712c23ca45ce40e3945604ec622846d1082322c24a8ca1173a118c18a88b701da24f427284bd00260cf420380e318fe0a7c242832101f231ca13fcc9522ea32845ce81ab156e1b7407b8c7311c6525c44c89e6827703ac42086c30275092e109848b069107c60d58c6c83a320cc47b415380060004045833f0682074412581bb02a602fc0f84153867e0d040a9818b0dd610242f385cf086a45320e8c001067e34ac001415390fa35fa09dc6e9096609fa001c001088e00040458153072a0ef409d833f03a212cc307881f11061abc3368e29031e000c706881b08ae392c6d9898708d61cf20e8c00102a60ef444180010d5e022c1ca866d0276079c71481d11acd0ef64418d008277353436883950cda0cfc41188830276)) (q (ReplayFast.packedGroup 6 0xf4e43e8e22872b0e54133825d17650f2668d86651a3d0f1e1da8d6e8783303c0628db4876b33bc6f7438b98924db41d24303860636d4a8e8d9e86073a041818e4b02aa3832092c425032e12a4092802a869b0ed471442d780ce03aa15ec69f2691069e0d3930c856b1df4413429d87020af20f4c0eb1e7a1e4c15a414599ca07a466d40b799fa50f4679400b816e249c0a2819f053a002a0a2c4af05ae4d2c0ad803b0d320512191c45b0f350b9e66b827317b50aae9ca85a2851b0b9c78b41879cb60654717406d82d2121c109838f095201b41e441779b6a19946db416587a610846964021a75a4bc4010838b0381036e40580da82070f043e440dd818e061a02ac03302060e6c02a9015099a12c422b403382060e6c02a849707360154081816500660ec40dd80dc82cb04ec0a940dd820625341468033047e0e6c02a84ad096247a40c68ecb06fa12c49bf830f02ee037445487d102ca1cea146c1030736405402a4177861e4bf20b2c323078d044e33f91bc8207040c019839b00aa044c0b281771dbe528443e84cd110610742248e5682ef044c243839b1aea01520b2c487287e12b2089c10300660e6c02a811311721334a50888310fa04bc6dd835d083a173c25891e90dae19b40c684491cae1be422a88171342127445b8e2f0606106441a8903028e2134a7f8068822702fc25641038736015440891df204652ac014c0031106323462f80291871019623b94ed115d010e68f8edd19f900ce019839b00aa0194257937f042a0c3c2428e6501b63eec1d8804302ee0242032c39b00aa00cc0b084af08ae0f62021c4af042a0c3c2428e650dd203ac39d937f0f6e0aac3c6850d0eb6161c1a640338066206c1cd80550086054c40d84af18e2133202cc4110225010e01986c5102e0e6c02a84af227e03ac8f4806902ee13cc8eb80590bf20592019c03307ba0e6c02a841b051a0e6c02a8033000612bc2668947286203ac8f4806928e6010a019c39b00aa475c08180650736015420d839b00aa12bca1880eb0f9e1f448f480330f1a010a1eed4f3089e0f62146c39b051a01521ecc153099905de36284f502ee4ce4318801307b90d263a383490e821b9c73840db902a036a1c6c523250901b6a25806c808710bc1528ed900864ec2181c4770d5e089215ece1b071905be03e816e83330f6421e412390fa316a08ec47707dd015605f8054811b04747d14055811602c400a8055011a1332070c78f06050236256849f110612b40c6866d011a0d740cc408d895a3b7c25b405580aa022c3698635002a0af4a79894d1032206c4a38e9d1022023441181230f5e1a4c34885cf0c66015c90b887301c2182437c899f258e220c6278edd19010af602a94f3057a000a02ac08b0162005402a84cd099619b4256849f031a265c46f88b7110612b40a9812f06ba1fac1128455212e051c26788171d9221f42ee8e48899f21f472b44cb8996133644193f6899712b476f8883031a19b424f84b787c20662256c8830595015605894f32046000c4418c39191a015462f44ab894e4b02045c0bf011510b66778cd6872b2f241398cc285db17748dd427598b609bc661408b81620054441808b083a35aca7990231a0a0e5412e81aa8117220c13a808b095610b419f81ab04ce0bb2216c08b086210b2255c431059610b640886a284eb408c44182cb06ca09d21ccc25d025d0d961b292f107710bb61b283b929220bb213ac3b1204621f46778dba816302c41cc88831ba210dc43e8e7b1bb503960ca845481630e6400a80e5017e02c4134826717c102c605888811a75039605f887d01c902364088e9d08ae251c216869108b21ebc0468057109a1dbc43940e584ea0e640728491890a10c44088867085a1ebc02b884e84eb09d41c280e51d3a1b2c0738fff06d60ef46ca80c517c509d6a7980e5910637ba058c0b104d209746f7949119b502c669d8d4704ea1242042c08501620392248d49119610e661cc8491099511ae336826308d512461cc84ab18d6005469b943d1baa160c6eb84498bde063433886a904c61b5c10685cf0df211544cf89a108924b1c4bd892f09223a3a255c399110637421ccc0bf073111ae23587d88733220c255839888d7237405c40159106005423584ad1ba224ac26544ad998212b40c88354895b2f849ed8cdb04e612b46f380c701ce13b2256ccc1095511ae00a8883095a31ac2358883002a12b425b84cb90fa376a25bc015110612b40f48dd0895b12b42278398895b113c255d02306a911ae0008dd2882325aca5f439998da00046f342c38dd208541614119910602d206cc87d18fd02d643e8e14802b03644418015016a04641188bee823302d400a80d90462183c44186eb227e20ac0298e15091a046205ac01501b2220c05a8bef1256060a05ac01501b2220c1cc80b523ae24ac07686eb0ba2014c22386151b4d0fce357827308d50e6644186eb16fa014c1fa8e14862733a435782730bc24bfc4dd424d8ff20e620d9c0c7018a368200ac0d9110600541f981b3171a000c4a681828367005406c88830dd606cc63a801f00a631fa0d9c3f300062534a0c86eb0365046637484b3042a3cf41898118816b367c2c98ce8802b1ba406c888307e602d45c68bef000600540c1c87d17f502d644180d907e602d462e8593186902d606c888307e6) (q (ReplayFast.packedGroup 6 0x1343e381bd01ee0f8419193510f1e2862002c5830086001400f83ea800b0014021913f0682160c01a805322fe0032029c583006a010c075913f000a475c45180ed0dee1f1c1a0839b0dd610dc479868308ce11fc6448f3d011e1c5c1568aa90bd221f4173805304e633f46728d0d0936443448885cc80a72ecc5f58c091836082c24d83070712140c7a48570800b50640359441008603ac37493a500d601a4002913f0682160c1cd86eb006a1b4c00685e100a60394336808319fa063c07785a31a36371c460828e81df03ac37493a500d21e3416b843510a903962f08c4518d20fcc0f8805901da32841a584e505ae13cc1e5862e80d7010c2c183eb00d5029e332805880d7001402180eb0f8e44fc1a08583096a1bac01a800d0bc2014c03580030cda020c67e8cd705f20512035cc8b18e645ec0778c68801b21f45d98b9d04ea3022002c0430c1e207c89f80eb0dd2160c253839b0dd624ac21b88f30d0600d423f943123ae13044d7843b030a05bca158c8902123cf405387910e2e0ab455485e90b9e45e48df8005233646bc80182870e7e0a6c1d4803700d61db4475800d058a0e741d585f3041e0842021c4a7021e010a05bc1dd01ea127c160403d893a065401e8a1480e303dc09582370481010e03884a70dd6010c02980f280875064a2a80710b061bac01a80b701ca08ac0298123188a330c22480431a35048e37580530bc2048c041835918d1039637580b70b0600d403885e100a603940dd8143188a330c67e818d081210d489841438246020c639825d18d1039603886eb00a6178405b8583006a098c04182c6816f160c01a86d300e2129c37584370bc2014c0a181b9016e330c69a83f300b207c407685990cd635fc0968d770e4e4c44274868f10561a6434d8b4f053a0a5205bc5e10b0602dc2d1814919fa0f2407240b794aa10dc25384b5025a1c9c40f868f1056116c0ed835902fe02da0edcdb102ff0c0c157817e837317843698583037a06e46618d350b3201620dcc5a312061f1c41a814901ee0c8c9948d0c829317840b883591b91050e03886eb00a6160c01a81430372070c0a48cd719de33920a4c0f70bc21b4c35789bb1b362b846d881dd093e25cca2787cb0646237c4cd830b116e00240a4894a82871bac029810b028606e61ea8d468287160c01a80f7028504b63e78067025a213a0bfc38106ed050e41a89030b061bac50c876f265217a42e7911d218e42fc31c90b880e3506443e84a700e203cc087c48128a103ce087947f072901c643e858301d21b4c0ed948701e6090c5e48b9d031a19b40a18449185201c4604849d1dba030463388e1103e051c44b87270642019c7648c1a80e3107c481883502fd01be9f994870902160c2538991083e240c41a832f0c4608cc8fc807105fe01bc0dc41db81e6510407987ff10fa160c0748bc917662f6c2e781f1184605c46148083173a06f4604849d1dba065446f8455116e19ac4a58c1b028e53ec764869900ce4c420b8c6d3049e076a079c87d28aa2f245ed8cef17d5020e33686d3010503be24d838908e6082ca5f80c5060e234446b8d7d120e08b4346885910b644341ad832501da03bc0798287056613940f2818502e10dfe3e582f886b303dc1f9434f8cda01621a6c66501c90c0e1c4849d069d03c642988550eae015a027c635009e03c205acde919b6364405a8de681e30d6436a80f10df219940bb85931a0503c64d089a5116e22d41818ccb06fe340202ec0b900ba267c4d180f1123225ec27083e50c8e19240f985f3010e1e221a1c6d31bde325471780f909361744336818f08410c8e335844a863b11a4a81429594aa0c8c14a430986861a92137c9d705a1039624e80e4816b19941844033899a02d4137803283fb0d643698cb71a060d340fe426991060d6443e84b10da618d425680b5107209a48f484310b9e1be44cf92c70b3a240c41a89550f9e01a40c29199063a106207fc4b10aa222b48f489530eb203fa184c6af0611048e09182751ac5041672b88390209010e0c680030cda1b4c31a8cfd0086319c24e80c111c2051c40f88970e4e0c840338ec91a190b1e0918c6919de31ca131d13f129e21f41318ce5085a330a13ac26f04e90a0e43e8d5684eb1abc141426384c60fc413a42838cda0a0a038c3ff0802114c1638070874b073c9b4843c857f032c1d287a7057d0ed643e8883076905ce44181728733220c20e412f910604ba134c26907311086210837884f70c5413d8457829a05446814283831e0a0a02ec6d300b9108648f8921113225fca72408f811e183a1a2c60f01d6475ca18881f0f8e03b40c28344869b267c4d092c7116e3b741a643b5876a36ea20ec87d1c5d0c8636985c90a060c8422a43458da610744c08899068a16f42818e40883b12243698649130e140c72144198596173c43e84178da618d47248503082e1a0433f86451302261444c88e70b6a19342ce44178da6115437c849d133e38bc48b897b120619143e3868b0b69104622484ce84c7098c13a428d906606b44f441f783ee0b3212ec25d051907be12b81ee87df071420b42cd8db20b321f5c92b07d50f7636e8978849b13348ba41538d6612820a1c1c302a500ce0e1803281170e6c045402f82860932000c5670001000e0e18002801300bc00443638d220d8a176c66b05d9) (ReplayFast.packedGroup 6 0xea001c88300a608ec00180550002408c067800500b2121c3668169047202ec15480b1294203fc03684cf009a0aac1a6839880b3014c11d800300aa000481180cf000a04bc1ae805902e608fc02e835f016203fc134405d8002199433584cf02964d4202cc0530476000c02a80012046033c00280c5055202c4a5080ff099e002c026405384760004002811904fe013c13388830019013e000800511062fba021c6eb04ce0c6c221401f841a0662001c365000302fc00280010006010c4a685e10762014c375943d0276007c17b80b102161b542f38d511aa6353c07c855f036a17bc759804b9d6e087a021c00308fe014c0028283026a0052001c043287a000402980050b06012c121827f0ba2000c027892b18ba31e463d800b1869013e6a88d251aa6002c659404b8b06010ca1e800100a6001400a80b11aa234946a985e10cca002c659804b290e01bc6258d4904f20dfa021c00100a60014141804f0b060d0400a8035088e1a0c36985d1069e0362000c053000a2ee40218015125609fc0004053a8aa506402180050b0600d436b804f00a60364336805d0162174402c9477088d01760028583006a013c02980d90cda010c36b81dd01ea4b1c05b899f0f8e1c9c2e8881f0226371a029c04304ce00142c18035290e111c12e94bf0162234496385d11dba002c1e981bd10fa382a027c00510fa369a021c005030500060028b8d00022fca01ec3b71b6500a63558e99128a02e2013c4070639002e36980a6801303f45f540058dd60014004800b004e528409d824304fe01341dc83f70bce039c30780eb2862475c20d881f10561f1c0c280ed00d21e344068029024207e442a40298dee1bd44418bd1174e3034a7587a70196256c74c40278016009c13e86f700120014375802907ea1b3c24793f3280e042c0b688fb1e8a4272014c00b004e09f437b8009000a0e6c1dc83f7108207a4a1891d7005e01340cf8c89068a06040d140279106002c004800507362f8437b86ef0dd6009c1d8848d05aa25340268c0f0bce30342f7802907ea1b3c9f9940702162ef43ce80bb01fa3adc1ef4029843a0ee41fb860f09663cf4a18882b034e4e4a013cbe10dee1bac5e8802907ea1b3c24793f3280e042c5de8f4501fa009a014cbe107722e9c01782bf1819002e4418009001609fc37585e70b9e00a420d918a80530014004800b0276090c13f94a1009a00ec37585e70b9e039c801802901c600f40b281fd01ba0c141e0403d901e24b417686fc8077220c5e88ba703e23032005c883001200141cd800b001a2104026913f07ea12cc075860f0dd2085479e81e90f3200bc01d848d0676109c148403b8da6013c05a402f81d63cf43cb860f106227140f488410dd2085436582c310ca274416e400d8dd617840064027870a4272006c10b02da05742f3894d070a41e2005c009000a2f8436a85cf00162ef41fa884103d22e9c3ff804d05be303a005c1ab19de30344a68bd0801300141cd80cf00121bd4133827904e612b4266812f0dd2183c07584b3227e475c005802f12360cfc14c81730f4e492a004c883004e0d443758005001209340068841009a19b436980eb0f8e183c40f913f0dd20f6406785d1010604bc43e8e2f031e102401d867f07c2191c16b8985119e1dfc08f8ec926a100ee0c7866d0da60172013c883000a00240068841009a03ac3e3860f103e44fc067887d068500360028009001a528444184ad0dd60934026818d0cda0f64067841908d603dc208835d210605e409f9136801b0014006888306a9003600284ad0dd6002412683d9019e077446f88b7118a04bc95e838502164b42004c005019e0e6c00483b1047e1b4c00686e90c1e03ac259913f005e04bc01388830bc221f401d84390259009e002839b00120034374860f096644fc017812f022208fc36983b1019e220c2f0887d004e00ee3578104805f085424584c105b600ec0934027800a0d54357800d01d61f1c30788310dd20854004823f0da60ec406786eb011e3cf44e2879701f20c8c0fd9351067e13a43628319061a17e406b80990f1e155a006c009047e1b4c1d88005019e0e6c256800d1106178443e80530496010c017859d030e237c963895d133e009c37c841706e20f84274890a804f122c1d888390b361b240b5803d067e009c3154053800a0034441887d019e178452a84ad001208fc1d8812f02220d740b884cf037a0e642ce8187093a237c50a82b1116e19ac19f822712964d4405d814709d23b2415e87b100ed010e2458213061e12c44818d4d106a10940d0939d032e1a4434d806905260d1c17e836d26ed00f636480fa801b0014004888306aa033c25685e1055202ec11f86d30aa602040ee88e3113203d443e83b10dd6042c3e581ab0b7a0b341ee833f0a024d442ae868106be20e4274830d0aae47e48444009800a033c1cd86eb0012178401e80051106002489f887d1c5e0e240b980eb0f8e11c41c2835509360c1c8eb8ee9001900f622f800b083641fa006cee5062d002600281730386033c25686d71106178443e8b43001a0e6424e804306a25284026859d030e238c470807101ee21ec44c8897018602f4004881f141a1f1c2dd85bd0d0218e450a400981ee1b5c2308c3b060600f400482210759010e1da84ac801b220c43e80cf02e612b42018903078e)))) (q (q (ReplayFast.packedGroup 6 0x1e9c1358c73192e067c01a9049119610cc6fe86671be64ac46448d5481b70e0400392ed01ae0e0c99b938b0f8e034c6728beb04b200142e986dd0401036606981151bf1035e003838307024bb46cd4007800e0e0c1c0938b198a11ec42e9337094e1b843e3843b1a9a160c6c7803501b233fc4b18b751196113c6f18c8901ae36546cb81811b1a0dac0aa8ff281b32f2c691899d054207dc6ca8aa11b2503567f9902d03c64122003c7a510ba0e0c1c0800719521b8c67f8341094a13044b18de3191231c499b82cf1e7a108c0c9843b07f2043438b84bf055a29f406a8ba317ba232c6aa8be502aa076206ac4b501aa401c8169017207a40448278677075623e466c8ee304d6104a003d129070221749c59337094e0b3c370819300c21c5c0038be5176e2e8c36e84351a9a2f7c0f78b8b29164ccc381881d0d7e01569e285e4800f0e0442e938b266e129c16780610e2e0e0c21d819302161e9400380bf01aa207402a825919be336407b880321a501566a08cb100aa34da003c38110ba4e2c99b84a7059e01843cb87a5070610ec00386e108f203646a08cb1018a3b440f884350b061dd446b8d3f0ffa200c11686bf1a6e11f41c8935a81b30e0442e9337070610ec08587a509cd035e1c086e107061e943d18b5d1b29035606480c516ea3372069cbeb19ca03146cd40cfa24a457c0e49262811b033c04681eb03c63e2a067cf9d229e078486f40cd874e34b43d28d7e81872a1465280b10f4e024205ec87f00f100e636d818d03d9000600080388173000460340b780022fa205ac001182502c60008c20815f000461340a78002360a052c001178d02660008bf8812300045ec408b80023352042c0011a25020e0008bb080f700045cd4079800230ba03bc001183101c640f805e80df11ec23a8ba480db0c3c1cf930680d71b741d2406988da234c45e405d80ba017e25882ce80bb0adca4b40598002304c603840717f101561eb82d080a7157c10f8a90809f21fc7334041800201040278021802a077c0058020808700540ef94bb008626aa020c01503be526400c402193d2041c06a82328017521c00a81df106600540ef80210082029418782db0916090c37284b10cae0e8c0d6865d0a0e0bcc00580ae80830b6c245883b035e049419480d3280d008600a81df00420ccca4c803380020102010c01503be01e4085801503be01e416d848b015e0bcc32f832d06524acc0198507000200540ef92bd0bca40ac01080418082014a010c2db002a077c2458235257a13e4010400b861e122c00a81df042612c432b93d527f24dc43e7871106e6002c17e83fb0f761b3409940538002304c027c87f185d00ce0b3815b0621008601985e912a2037c00c802080671b3c28480cc804300045f48c2107fa2f1a00ad38b004251ec00a4021805221fc0008ba9048600569c580010066521c01093db002a013a010c0190002005402a804f00a618d45e38c07032a01640008bd910ba0e143d292f100420a648a4405980022f1c0ca86db090e4af46108235184e17bc00f4053a922014a02ac015009e121c0b48425071e48041098209275a4bc404240538002362c03d805300023974a488e1280a70994617404f800201045fc404b8f4a1e8c6df404388a23da200ac0150a5a012c43f804280970054296801900961b0c5b480148097000400a83f5185d005600a887f2716010e00080410002521c6094015802a4e2c0008ba8802b00549c5803b800200ce0208be8802b4e2c0008015006601045e34033800200640198c07032a0e24203948f2956051c3fe843d161a2622019c4b5263a4fcc47d810b1e8a03f43e5909d214a41e43f3842523f212ec91240198002010200ad4870002005400c829700510066a438018805300040208c128033000400a93ef272e000408586d91ada393c6098ded1caa179c10680f70b8e157c2f786b1009604c200ad38b1cb900363ab82fe8017122c149930680132f2407c8d46800b03dc004400381fa2e8a000c88300060004002800b001a0fd4a798d4a801b002c0018001000a046416580150dd2036c02f83d90862029422091d68017000400c800b006600ec811881b128e1e7400694a1027605dc6d98ccb007a09cc014400d806600640008005002a0ee4006403b8066002c0018001000a352c6cf813b002900ce00580030002001408c82cb025e05cc00a80db095e00cc9bf84310ece0242005c0190006000400286eb0636002c2f0803b2046039c02183bd196e032400a80eb23ae0db42f3901e8087002c01d831b2046039c00c85e10dd609cc062837a807700640018001000a0c4c6a5400b8032000c000800502320b2c0978015108200cc02680ff0ba2002c26740198006000437580cf009e2ef43ff8ba72046206c4a381911082082c6068c0f0f3a2f44073804d0daa175c2f380cb1d42118a001c5cf1106010c01d826700aa10c4001823b00021bac00c882329e6206c40884910d46039c02685e703fa400c062803c803300ec133804300aa000c000833f06e2006402994a100da03fc0268399069a133a029c001000a02c4045824906be05cc3328175099d00660018001067e00ec133823b0dd6006409740439106000400281190076099c001823b001a383409d82431b3e0324021403b800608ec00080cf009e53cc1dc80550922) (q (ReplayFast.packedGroup 6 0x502004cce300510016002800881af057c5f7407d805252840e880d710662efc7b9870301be0ca403e937d10964a4c20740d780521b944198a2b1082035c18f878f01c21bec079828d06c5038641980d7063e1e3c5c185e481af2e0c419946f08b2114421780d7078a0bbc07040fda66600a207dc5e3004503de217846e80f704e43c7807b03ea10d407d951708de37ea03dc0f701fa155c03d85e304a503f609c810d00fa214c21b841f085603ec0db88cb02f903de42a8437083e10ac07b80fb8682526469581ba81ef05f41e586bd07410226044802e81df0a6404180cd200d024604682030001021604280908077500401d8bbd04ae2e9a072d0570396418a070c207037e0002046c95f01c2023203bc1ff00ed03860e481d703a63e4a06dc6c1005102e68a587db228d02d69a0882706e902be3c780f101c10296281802e813312740c580da8127070c084407b8ab203bc017404180fa423a019c349005d00a600c8023805202fc019802329e600a60118099005202d4020846900f603940528da9093203dca55948f0ffa051c04980b907120952049c02301ee52ac07280a5005202d4020807b0132100c074880f012602ba07bc02900650396014803307ea008a018c031212d038e2f7823c81a322ec222811c805f521401740bd85d22c8205bc669029e533484b40b1831e102c1384091974a031c675408583660562041c165087e2f0203cc0c71a1e03146df407781ca0002032c1d521c501667f48fe30c763faa01dc26104da2e7a017c01900ed00a66b28023805200bc01d8231005e00a40118032807700ec05c802f0052020c03d8059016a369423684950816019444980b680cb04ec0194059805e11fc01484a500761ba42c18135072500ee89f8028805f00a489f8083012211dc014820b017200ec04c8389005e129402c807910ae475c07580ed0f8e16b4003940c80b3120ca28402f807602e40488029010602d402c849510fe01e403288bb016209fc0174065817202d4048803b10fe01e404c80291b4a125426b943123ae03a40c280ed0c1e03ac36c881f0f8e263448f890d11320a0454880b704fe02c201dc0b900ca00ec05f8da50052020c04880bf09ae03a48eb820b0db202f4811881b1d3a251c05880850bce03ac05786a70f3a17142af891b0bde3c7c9fd40bd817e00ca032c493092a126c05a8007258100ee0418091005200ec03d8cc1016a21fc03c902303e202c201dc083012211dc0148215041612cc01d80b1204601e442b86bb10fe1e9405a847d258203ac0038351060e019405d843b1e7a15843cc830d08ca02bc1c388d9152500ee04881f1010500a607d80b1017a00a40d580a48053029405e849f010603ec05886b90052082c65680bf259e0264233848308fe01e4048885701961eac183803b01a208ba05ec0fb016200a40528083016e02f407b8cac817b02f421b85ff03e2024205ec0b501fa02e407180bc81fb02d407e88df1dba528402640fd916e3a0443f8091027601e207dc0a501f632b405a80fd0122253401940fd90fe33bc03c827f016d03ee01480a50106082c21b84a70c3e13142148e7b000e11fc04c8079093e03f404886bb064d03de003861e805302940418db9005202c407b86bb01fe01ec05281050b0602fc074809d013103de03c827f129a02dc6778090805303fc03d8db9014a020c35c80f700f203ec0748997013a237c04c88b7017e206c01488bd015d03ee6dc80a5294206ac05b40f781f603da082c85d006503ee2c180fa81ef03dc07fc0a5093e127424c80b7017208ac05a40f7814a01ec07486b9132e027446f8099116e03dc74080b70122058407dc87f016903de052807b01d2265c47188990db6073a03ad43100ea475a077c0f701fe03ec0828fd4819303bc0f38e34810b021405880cb0105021606480c50109043e607826d175900761b3801d21ba075c882403d818e00f40628d00821309ec22b8ce8820f21fc5d9406984da01a2063c0c70192022a082c0ff0a423f7a07fc0f701f614dc28f8fd681f714ec29c838c81ef1054275853d0a4e49fa079c693139103be0f3818b1af503960e283ef01ca071c0f0913681cb3ed40e58f948073095c01c40df8dbe19643498f7281bb10c40c040db829a095c56740d7885e214a069c99502f9024e33480d68117036c0498caf0116034c67f80ed25da335c99b87c7108202fc4658aa119a6331c6688ccf08ea200c75a86d90545036ea42808a81a7034c66540d9892a102c13b84bc81a7024c657808b07b60362049c09319ae4e5c0454093812621fc6654093812630cc106808b01b6333c3708a6525da522c40f8cd7198e215c35b87a301a61af466887030b06353416885c119a633244eb89df0db606542f7897b12c20bd432340db81161afc069d3330115024e0498ccb0b06334c0698ba08127022c3708d4d0126332466994a1198a009c6638ce301b321fc66b402783160984013819d12761a241b740d7881a0544153409381161b846a68cc9093a098442492c7127621fc66b8ce30126331a069c08b0dc2353466486db04be4ea44708897032a32e4253881f1eda03046688cc708564b0440b8007278a0734666403b88ee51a41954007870200ec976800701b60e046a3838301ae0a2c1a08ce501a6129467f8ca917d637e414c80e701b2) (ReplayFast.packedGroup 6 0x1c405980e7009600fc8e28223029e43c405f80d280970a6473380790096401a01fc6910cd201f40a6402f831e3e8c0178fa30f1e3e943ed87e11f363ea47d386231f3200fc7d6805f0c72530c7d0403f8eca1e4c7d18057023e1d443a98fab1f3e00fc7cb402b8e7200aa08fc74f023d04de5fe81951779030e0558e46817b028c048c105030e03f200ac105002a03f403780a30bc9005621b8091002a030c0a84091886e024200ac1670c3e051409b80c3002a10dc4218159040e081409c80bd07020b4c0c0813b038104de082874b0a960622061c137086e030c1028207020a01ec2f24091840e01ec1024019803215341298090832300240be414d82e600d20a1c14d0286031c0628d14828705340638dc48127036c049886a80cb050c0f0806483170efc5d3415190a62154903818b0065024e228816a803f007c43f8092814b0294164413f897206340c7887f1ac504ee6448154803f04ec1cd8151027d000e00f8002831302b409581890139052691c87db247902a60a48020807700ec054418ba84a081a0c4c06f09ed030e061806f013904de08280a3026e061e03785e48007000c5cf40298b8a174c0104025804a00a2005c00b0051045608a802880f701ec014418387c600a20bfd37300510426084802881a7034c014405d80ba00a202fc05f0051025e04b802882f3302c01441778f8200a20bac8f7005105ce122802882e30624014416fa3de00a20b5c2cf005105a6a4b802882cf29940144165954200a20b0ca750051057e654802882bb0694014415b850a00a20accb090051055667f802882a74e0401441379ee600a2095c995005104769cb80288233094401440cba66e00a2061c6df005102ce35e8028815b1b8401440ab8dc600a204ec6ff005101c6361802880df1afc0144055a22e454c0e592748067155c019403f807e02ca01bc0370a1e00ca01bd3430aad00ae4479389239d008e10c82170055007e0119129003e00dc02a8bed18060084037800100e230243d18e9b00fa03a2038d2ed004501be00f803700aa2fb46018023004210dc03792ed181101bea3092a5179d01565158022806f131c0048023089e007c6018c091776522c0008257152623444bd8a6500fa207c07481630db63db2013c78f0255007e10d802100464bb405f801f004e00dc5e48bb928c250645da40378c0201f4074802325da00dc000850502fa19a402a80ad01860a64891405588360cc201bd33725da1c0c21b86830bca103c9e24027803e02fc01193370f8e129c976820b004e215c01b8bf5014e33fc076805500024adc341847f17ca181c5ea4055803e008c01b80a70dc20f4499b8cff094e1304654807d038600e619e92df281900de8948022804f008c61488cb1791007e01192ed003e009c8948c28804f01f4074849d017e008435c80270002095c04e828911be22dc74094191799009e05f821b00de215c00f849d094e008c370820b0042187c95b899508fe2fd45ea80c30712032ca2b8006803f01f40748195093a00842f780270072000430f801f000d009e24e80bf00fa03a4253802325da008435c8bfb013a000430f92b708fe2f6c1c58006804b10ac370881700aa1f02010c02117e6009405f8c0c804b00845f9800902310086011803718464bb408e8bc1181a00840008261006e308c0ad8023145601f460080e9004e30ec0388be28043303401b8c23073604745e0802300420094515807d18020144074403782a6000423a8857023a2f0410680230dc228ac03e938b180203a45d58389093a065436d86bb10fe30342538a65256e265440f847f183a2f4c06188030bde055443089d713ba278448c897b026e1c34498891525720fa432580ab060e0ecc4e980370f11054e08e8bc1004628ac03e8c0101d21b6c04c938b17550476011811d1456300208ec15d17e6047400084090712056460683411756008c1ed8c230dc6265403e8c1d05c2054c44e867c82bb05642278c0c823b056408e8c0c82b73034206815a804f009c0adc00917e50476011811d02b608c45e9415b804612cc4d580151756082c611847b10ae494460089e501da0464606933729161f1c5f983890d0616b45f141598232008c08ec6c10dc6085408e414d98462ecc0658bda8017524c005413d8c4204f20a5d38b0051052613582771a0105165158028826b063c09a40699a2a01a47334143a242071c8ae4141a25200a209fcd1b029a04ee711814f19e104d6017808903e504ce91c87e1247504be0148b75000104ae051892d0872214c102810d075d03ee07d90be824f049c095863d0c8242ea095c77320cd049e85e90d10c7641ca07dd0b90c7641a200ac01503bd00662f1801901f50476465811c824b063c07c8d38824709ac12f8cba814f048c6b494191a5e2f0c053938b197a031410592ed1b0a215c3708d4d1aba022c21a84c9017e001c6a8849b07121e94a2b4123814e21fc9cb8d84811711ec23c808a82434b4c4d891ce823f1fbc1f3411da86203ac30791d701be0c22077c0e701dd046643f8c22822b1b7c38186ff0a8e4f82089cff9207618ec823411190fe2f22084c84511ee017c20741058e0600a207fd0211fea18ec80e402f8cde00ba079c667005d02d69af80b4816309b405840c38f3a030a00fc6dd003d024e049831481c310e455440df8ca2))) (q (ReplayFast.packedGroup 6 0x18d401d82b501221e3c86487e1219500ee0058017009a18d40478091028a01bc001815702ea017c08580012986024c002801120d5005e0268635008204340ba40138282052c0bd807680170244005803b004e052c02e81450006013431a8141023a0584061841b0202004c00b82a5003e442201dc03b00aa00ec029800b00ba02443c780490065015605e805280770514037800300760154000805b823a004202ac0910f1e01a4005805d012201263aa892c8077052c005805d01221e3c037802922b245748aa803b03860124277815b0a9a450415d8fa2809338c4048403b800600ec89b4011827e0132005c14101221e3c037800b0066015407584b3259613fc008804880ab0414048878f001600cc0ad8003021601540e1805b023a001202dd0bb2192424c15d8f8480170244051800b00ab015407e4059a1921f6c86640558216000c06d8071000a00ec841400b8122028c9554005800a21fc005404d800601f4026405380fa05140dd4051815a0212027c0ad01a5002e0b6800a805b00b40054049815a3d3a023c0f90015010e0568878807f021c0054031815a1a92010c0950015005600586bb00b6229a005c11d0296000c005801517c201f4074814500de00840188bbd026e01aa018c1410016000c5d38c1510ae01f407587c701d2002c607806f00421ae410580290abe4bfc0714015815a01bc0108003001630543d18ba7002a01f407484b102d20174187878d006202ec01f806d016a12145f78043181e02cc0bb80470bca13bc04480328087215c35c820b048e09ba01fc37d002900c603e80e90006002c36c806f0042157c014847b0f46215c35c820b0a2e4fec4b285ed0bde236c6078229008e051c0c140158006002c037802117a21e9c0a5801501ce047414c9025070a0d440b4805d06da0da401487310f1a3fb480b9043209a018c3b282b902421792005c0ad02e601bc01080490002014411d800b10fe01545d9849504161ae40a08c29007e03a42f780290abe1b640188beb0f96475c076946d089a014a018c0ad00de008443f855f005201240008051028200fc0748c2902c201fc72380ed030a00c43c7809f011e0d4c02e403f80de002c74994bb0352013c6f18c8901ba00fa005c0710016010a028c14b020e044403780210d720d5c0248001096a096c43f814500fa30240748edd11be22dc1128e810e9a051c5ed80bb00a2035c0568439090a0a7c0cd8805078a165422c8878809321fc0568049025630a2024c0ad00b221fc6a6807d1812012407440598296041a02acbc9269e3022027c1a900f1007e00f812e809311b4058404780ce05a201fc0bd03fd00f606d88f0806b1fc409e401d814602ba00ac03d03160082001c435015a04ac0014007815a02cc0528ea90c425342001d527013a214c001801525560f3a001c0030122020400381150119000e056809102e205e400192a501cd000ea0c80ad01220204003808d01360274429934502e2215402394550196077c0128299000601540898575019d000e05680070102057c0488171028a05e43f080d5003a013c06383810e22000c04c4007815a02744298855012205c4040814502f2005403d817d131601240af83c31172508494182ff000e0e0c6fd8c7d015a01ec0af808b02e205e403e8035268a00fc02c8024807f02b40af8179000603d4092803e80b30a6402c804f02861e8c83740a580ea026482c81c9215102763c78090813301d4835408b815a05e400a943d032101e605e8204804f05940134039807252ac0ae816502fe123400080e70cd201e407f891b023101e60b7879d02fe1234a55815d00f221545ea8021181e2eb420280d0811318a431785f9017a545a041c10f04ee020a032c0651f49021604e812b01b62072041c26b1a05020600a812e80eb03940f181d720a501be03780fc80d302f40194057815a5342027c18d031e058c69380c5196900e6026815d006900c607980a4804b04140a58025006202a402b4031804a01f40ef81450296008401c887f1a0238a423d8057031e00c404480b70282013a018c057004a05140a5803910fe38a4680807d03be1b640188d67028207bc7254031804a01f40ef814b007221fc36c878f028a38a402b818f1a0211ec307808f103e00c4027806901ee3832034c78f0d760514714840902360d8424d80811bce00cc277805c8073394401c80578002009c2f24039828a38e424a80211a2a11b403e81df081603640c7806905c624ec49f8d7f123213843078135103e1e3c1bc80f71c39009600a8001029600842e080cb02ce051403e881f03be009401c83cf0192048c02b86db283210d403a84ab0e22001c07a855320c607ac8354075811601f40ef86db028a01d435d80310106045c04c8ddf025a38ca041c0e7053202144a48ffa80eb33d40608cea80af0054000814500fa03240b383cf283200fe14c80e7019a020c7fd403980fa0514065801502be055403a8038804b0054000814b0042345413580251afe057c0aa8075007e40542514025828a38e403e81df02ce207c00a80010db6127406089991c3a0094733404f809e392a025d1490fc2451a01fc14b01ce012c14c90070fae40247ff8021007e03bc3888fe4807f039c0258fff0156027420d803f0709012e010814310fe00f407e803f8532008400a80010d22) (q (ReplayFast.packedGroup 5 0xc1698036800f0014048878f00ba00043ac806f000601dc00b80328007001400080910f1e05a43e782eb01e100060a58005001602440b4836901c200140b4836d001205140378003009a000433481410106047420d8011000e0084053400b82820134004806f001a10e40008669085e00b400281690f9e017c0a280030c6a05f4041800b067a037c288803101b6003a005c04d001201bc0068439000219a40018083085e05f4009800b023a007c86b4013800a017c006884501221e3c026800900de10e400086690006020c217817d0c6a023c2728039001f007c875400d800a05a43e7805d001202443c7814500de000c0268855025a0bec00e8815114600040be8669010623b4003c00502c2014a002c091000a24b400380910f1e001442a800900de000c026892d085e0004006838505b20b94178831b002a003c0c7802f03c200fc009806507da43643b2802a802b0714009c14b009d003e0378005000600341c28153004a02443c78855085e10140a2804d001e382c7178de50db211a40d88047079a04c2007c06f000a000c006838502a60094048878f028a013443f8ddd0db2011c00a814b19e500360488005125a1e3c42588310012013431a800f0c76002c047800c801f012c4e280b8801b05244e28132801701bc00081450006016a002c091004e0014003d2ab00a5001608e943100160024048878f028a01bc001804d0c6a042c002800d000e04144228439085e04240b58127000202cc22e853f0ef20044261907320da419482f80570ed604a401a9052800f000c002810b00160024048878f028a01bc429887100c21e6400780a301360284000802300ea00440818007081d003e00580910f1e214c030879910e220c40858003000a00340378c51004a0514026863506020bfc1c28337066a0a7c0828019006e006c1cb84651d2a3964757400d81221e3c0a2806f0052013431a934123aa049c07d8033108a0062005c0910f1e051403780290006013431a817501d62114085800500164d048f280fb003200ca005c00301d6001408580910f1e0514037800b01460004008906d0fb641c2005c00302ea211441580910f1e003418082ff070a0a7c028400981221e3c001804d0c6a002c047934100764d14039800902d2003c422830105fe0e1419c803d000a0102007c009008611440b4804d0c6a002c01d82b5011e02443c7800302fe001402c40098016013431a803b268a01cc007801b002e4d04048878f00de002402e800d125a004a006c8450019002601d887100161df402686352682023c048878f0006271402080050012025c0b78385108a0112020c00b009a) (ReplayFast.packedGroup 1 0x9a18d4048878f000a017452a81690f9e00043ac80f1000e0eec07e80710166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39632 : (runProg 6 (evenMask 217) (s39632,get4 s39632 0) p39632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h39 h56 h64 h72 h80 h84 h103 h108 h120 h124 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2964,(R Z6935 u80 80),(R u1 Z3 1)⟩,⟨(R (R Z614 u80 80) u108 108),(R Z3994 u72 72),Z7544,(R (R Z614 u80 80) u108 108)⟩,⟨Z1410,(R Z4840 u72 72),Z1410,Z1410⟩,⟨Z2136,Z5575,Z2136,Z2136⟩⟩,⟨⟨Z141,(R u64 Z3280 64),(R Z7074 u80 80),Z141⟩,⟨Z802,Z4163,Z7771,Z802⟩,⟨(R u93 Z1529 93),Z4991,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2299 45),Z5978,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z340,Z3528,Z7216,Z340⟩,⟨(R u84 Z1040 84),Z4434,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1765,Z5139,Z1765,Z1765⟩,⟨(R (R Z2485 u80 80) u128 128),Z6358,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z510,Z3721,(R Z7419 u80 80),Z510⟩,⟨(R u84 Z1232 84),Z4703,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1951,Z5292,Z1951,Z1951⟩,⟨(R u113 Z2617 113),Z6738,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3015,(R (R Z6975 u24 24) u108 108),(R u65 Z28 65)⟩,⟨Z692,(R Z4042 u72 72),(R Z7635 u24 24),Z692⟩,⟨(R u84 Z1447 84),(R Z4871 u72 72),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2172,Z5633,Z2172,Z2172⟩⟩,⟨⟨(R u84 Z183 84),Z3352,(R Z7112 u24 24),(R u84 Z183 84)⟩,⟨(R u84 Z921 84),Z4208,Z7805,(R u84 Z921 84)⟩,⟨(R u93 Z1580 93),Z5027,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2324 109),Z6071,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z368,Z3578,(R Z7272 u108 108),Z368⟩,⟨Z1112,Z4496,Z1112,Z1112⟩,⟨Z1824,Z5185,Z1824,Z1824⟩,⟨(R u113 Z2513 113),(R (R Z6466 u24 24) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z541,Z3759,(R Z7444 u80 80),Z541⟩,⟨Z1315,(R Z4753 u72 72),Z1315,Z1315⟩,⟨Z1974,Z5434,Z1974,Z1974⟩,⟨(R u56 Z2745 56),Z6770,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3044 127),Z7010,(R u65 Z62 65)⟩,⟨Z746,Z4079,(R Z7661 u24 24),Z746⟩,⟨(R u29 Z1472 29),Z4915,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2209,Z5708,Z2209,Z2209⟩⟩,⟨⟨Z258,Z3413,Z7146,Z258⟩,⟨(R u84 Z968 84),Z4247,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1653 u80 80),Z5068,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2358 109),(R Z6174 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3617,(R Z7313 u108 108),(R u65 Z447 65)⟩,⟨Z1138,Z4536,Z1138,Z1138⟩,⟨Z1847,Z5228,Z1847,Z1847⟩,⟨(R u49 Z2530 49),(R Z6542 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z564,Z3840,(R Z7465 u80 80),Z564⟩,⟨Z1352,(R Z4775 u72 72),Z1352,Z1352⟩,⟨Z2030,Z5475,Z2030,Z2030⟩,⟨(R Z2784 u120 120),(R Z6821 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3183,(R Z7056 u24 24),(R u1 Z99 1)⟩,⟨Z783,Z4122,Z7708,Z783⟩,⟨(R u93 Z1494 93),Z4957,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2240 u108 108),Z5777,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R Z294 u72 72),Z3463,(R Z7181 u108 108),(R Z294 u72 72)⟩,⟨(R u84 Z1024 84),Z4361,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1734,Z5109,Z1734,Z1734⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6286,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z491,Z3675,Z7390,Z491⟩,⟨(R Z1173 u24 24),Z4615,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1905 109),Z5253,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),(R Z6630 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z580,Z3878,(R (R Z7505 u24 24) u108 108),Z580⟩,⟨Z1381,(R Z4815 u72 72),Z1381,Z1381⟩,⟨(R u56 Z2050 56),Z5526,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6876,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z2975 124),(R Z6942 u80 80),(R u1 Z10 1)⟩,⟨Z618,(R Z4008 u72 72),(R Z7570 u24 24),Z618⟩,⟨Z1416,(R Z4847 u72 72),Z1416,Z1416⟩,⟨Z2150,Z5593,Z2150,Z2150⟩⟩,⟨⟨Z159,Z3318,(R Z7078 u80 80),Z159⟩,⟨(R u113 (R u65 Z866 65) 113),Z4171,(R Z7778 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z4997,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2304 45),Z5998,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3538,(R (R Z7231 u24 24) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1050 29),Z4449,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1811,Z5146,Z1811,Z1811⟩,⟨(R u49 Z2492 49),(R Z6402 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z516,Z3726,(R (R Z7425 u24 24) u80 80),Z516⟩,⟨(R u29 Z1255 29),(R Z4736 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,Z5301,Z1961,Z1961⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6744,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3024 u60 60) u63 63),Z6984,(R u65 Z32 65)⟩,⟨Z696,Z4051,(R Z7640 u24 24),Z696⟩,⟨Z1451,(R Z4887 u72 72),Z1451,Z1451⟩,⟨(R Z2183 u108 108),Z5654,(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3359,(R Z7121 u108 108),(R u1 Z195 1)⟩,⟨Z926,Z4214,(R Z7825 u108 108),Z926⟩,⟨(R u93 Z1590 93),Z5042,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2330 45),Z6106,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z376 u24 24),Z3585,Z7285,(R Z376 u24 24)⟩,⟨(R Z1118 u24 24),Z4516,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1828,Z5211,Z1828,Z1828⟩,⟨(R u113 Z2517 113),(R Z6478 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z545,Z3763,(R Z7448 u80 80),Z545⟩,⟨Z1321,(R Z4758 u72 72),Z1321,Z1321⟩,⟨(R u39 Z1983 39),Z5443,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2752,Z6775,Z2752,Z2752⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3093 124),(R Z7017 u108 108),(R u65 Z66 65)⟩,⟨Z767,Z4087,(R (R Z7667 u24 24) u108 108),Z767⟩,⟨(R u29 Z1476 29),Z4923,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2214,Z5715,Z2214,Z2214⟩⟩,⟨⟨Z263,Z3430,(R Z7152 u108 108),Z263⟩,⟨(R u84 Z972 84),Z4328,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5090,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u109 Z2362 109),Z6214,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z465,Z3633,(R Z7338 u24 24),Z465⟩,⟨Z1144,Z4548,Z1144,Z1144⟩,⟨Z1854,Z5235,Z1854,Z1854⟩,⟨(R u113 Z2550 113),Z6571,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z568,Z3854,(R Z7476 u80 80),Z568⟩,⟨Z1356,(R Z4782 u72 72),Z1356,Z1356⟩,⟨(R u39 Z2035 39),Z5492,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6832 u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3207 u125 125) u128 128),Z7060,(R u1 Z103 1)⟩,⟨Z787,Z4138,(R Z7734 u108 108),Z787⟩,⟨(R u29 Z1501 29),Z4964,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2246,Z5802,Z2246,Z2246⟩⟩,⟨⟨Z298,Z3471,(R Z7189 u80 80),Z298⟩,⟨(R u84 Z1028 84),Z4378,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1749,Z5116,Z1749,Z1749⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6303 u24 24) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z497,Z3682,(R Z7403 u80 80),Z497⟩,⟨Z1181,Z4654,Z1181,Z1181⟩,⟨Z1928,Z5261,Z1928,Z1928⟩,⟨(R u49 Z2589 49),(R Z6646 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z584,Z3935,Z7523,Z584⟩,⟨Z1386,(R Z4821 u72 72),Z1386,Z1386⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5535,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6892,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z2985 124),Z6954,(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4016 u72 72),Z7597,(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z4853 u72 72),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2157,Z5602,Z2157,Z2157⟩⟩,⟨⟨(R Z165 u20 20),Z3325,Z7087,(R Z165 u20 20)⟩,⟨Z883,Z4184,Z7784,Z883⟩,⟨Z1552,Z5006,Z1552,Z1552⟩,⟨(R u109 Z2313 109),Z6014,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z354,Z3543,Z7243,Z354⟩,⟨(R u93 Z1076 93),Z4462,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,Z5159,Z1815,Z1815⟩,⟨(R u49 Z2497 49),Z6430,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z524,Z3733,(R (R Z7429 u24 24) u80 80),Z524⟩,⟨(R u93 Z1286 93),(R Z4740 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1965,Z5420,Z1965,Z1965⟩,⟨Z2681,Z6753,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R u124 Z3030 124) 127),Z6992,(R u1 Z37 1)⟩,⟨(R Z718 u80 80),Z4056,(R (R Z7645 u24 24) u108 108),(R Z718 u80 80)⟩,⟨(R u124 Z1455 124),Z4904,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2187,Z5667,Z2187,Z2187⟩⟩,⟨⟨(R u65 Z226 65),Z3392,Z7128,(R u65 Z226 65)⟩,⟨Z953,Z4227,Z953,Z953⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5059,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2334 45),Z6134,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z406,Z3593,(R Z7296 u80 80),Z406⟩,⟨Z1124,Z4526,Z1124,Z1124⟩,⟨Z1832,Z5216,Z1832,Z1832⟩,⟨Z2522,(R Z6506 u108 108),Z2522,Z2522⟩⟩,⟨⟨Z551,Z3793,(R (R Z7454 u80 80) u108 108),Z551⟩,⟨Z1330,(R Z4763 u72 72),Z1330,Z1330⟩,⟨(R u39 Z1990 39),Z5452,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2770,(R Z6782 u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 (R Z3102 u108 108) 124),Z7029,(R u65 Z70 65)⟩,⟨(R Z773 u80 80),Z4098,(R Z7680 u24 24),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),Z4927,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2231,Z5723,Z2231,Z2231⟩⟩,⟨⟨Z270,Z3451,(R Z7156 u108 108),Z270⟩,⟨(R u84 Z1016 84),Z4336,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5095,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2382,(R Z6246 u24 24),Z2382,Z2382⟩⟩,⟨⟨Z475,Z3642,Z7353,Z475⟩,⟨Z1148,Z4582,Z1148,Z1148⟩,⟨Z1863,Z5240,Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z6582,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z572,Z3861,(R Z7484 u80 80),Z572⟩,⟨Z1360,(R Z4802 u72 72),Z1360,Z1360⟩,⟨(R u39 Z2039 39),Z5510,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u127 Z2831 127),Z6842,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3255 127),Z7064,(R u65 Z117 65)⟩,⟨Z791,Z4146,(R Z7741 u108 108),Z791⟩,⟨(R u29 Z1505 29),Z4974,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2255,Z5845,Z2255,Z2255⟩⟩,⟨⟨(R u39 Z304 39),Z3495,(R (R Z7195 u80 80) u108 108),(R u39 Z304 39)⟩,⟨(R u84 Z1032 84),Z4403,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1754,Z5125,Z1754,Z1754⟩,⟨(R u64 Z2452 64),(R Z6313 u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z502,Z3707,(R (R Z7411 u24 24) u80 80),Z502⟩,⟨Z1191,Z4667,Z1191,Z1191⟩,⟨Z1939,Z5270,Z1939,Z1939⟩,⟨(R u113 Z2603 113),Z6678,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z588,(R Z3978 u72 72),(R Z7532 u108 108),Z588⟩,⟨Z1393,(R Z4828 u72 72),Z1393,Z1393⟩,⟨(R u45 Z2095 45),Z5545,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2927 113),Z6909,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2990,(R Z6971 u24 24),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4028 u72 72),Z7608,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1443 124),(R Z4863 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2161,Z5619,Z2161,Z2161⟩⟩,⟨⟨Z176,Z3335,Z7099,Z176⟩,⟨(R Z905 u20 20),Z4202,(R Z7799 u108 108),(R Z905 u20 20)⟩,⟨(R u29 Z1556 29),Z5016,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2318 109),Z6038,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z360,Z3572,(R Z7258 u108 108),Z360⟩,⟨Z1091,Z4472,Z1091,Z1091⟩,⟨Z1820,Z5173,Z1820,Z1820⟩,⟨(R u113 Z2509 113),(R Z6454 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z534,Z3739,(R Z7435 u80 80),Z534⟩,⟨Z1304,(R Z4745 u72 72),Z1304,Z1304⟩,⟨Z1969,Z5426,Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6766,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3034 124),(R Z7002 u108 108),(R u1 Z42 1)⟩,⟨Z722,Z4074,(R Z7654 u24 24),Z722⟩,⟨(R u124 (R u84 Z1459 84) 124),Z4910,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2197,Z5678,Z2197,Z2197⟩⟩,⟨⟨Z244,Z3399,Z7137,Z244⟩,⟨(R Z959 u20 20),Z4234,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1618,Z5063,Z1618,Z1618⟩,⟨(R u45 Z2338 45),(R Z6142 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,(R Z7302 u80 80),(R u65 Z434 65)⟩,⟨Z1134,Z4532,Z1134,Z1134⟩,⟨Z1836,Z5223,Z1836,Z1836⟩,⟨(R u49 Z2526 49),Z6526,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z560,Z3800,(R Z7459 u80 80),Z560⟩,⟨Z1343,(R Z4771 u72 72),Z1343,Z1343⟩,⟨(R u39 Z2000 39),Z5459,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2780,(R Z6791 u80 80),Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 (R u29 Z3124 29) 45),(R Z7046 u108 108),(R u1 Z89 1)⟩,⟨Z779,Z4103,Z7699,Z779⟩,⟨(R u93 Z1489 93),Z4932,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2236 u108 108),Z5738,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z290,Z3456,Z7174,Z290⟩,⟨(R u84 Z1020 84),Z4349,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5102,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6266 u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z483,Z3651,(R Z7370 u108 108),Z483⟩,⟨(R Z1169 u24 24),Z4599,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1869 u108 108),Z5247,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2558 113),Z6610,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z576,Z3874,Z7499,Z576⟩,⟨Z1369,(R Z4808 u72 72),Z1369,Z1369⟩,⟨Z2045,Z5516,Z2045,Z2045⟩,⟨(R u56 Z2843 56),(R Z6856 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7070 u24 24) u80 80),(R u65 Z127 65)⟩,⟨Z795,Z4152,Z7760,Z795⟩,⟨(R u29 Z1509 29),Z4984,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2267 u60 60),Z5954,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u39 Z310 39),Z3503,(R Z7203 u24 24),(R u39 Z310 39)⟩,⟨(R u84 Z1036 84),Z4426,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1760,Z5132,Z1760,Z1760⟩,⟨Z2457,(R Z6342 u80 80),Z2457,Z2457⟩⟩,⟨⟨Z506,Z3715,(R Z7415 u80 80),Z506⟩,⟨Z1198,Z4687,Z1198,Z1198⟩,⟨Z1946,Z5278,Z1946,Z1946⟩,⟨(R u113 Z2613 113),Z6694,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z599,(R Z3983 u72 72),Z7540,Z599⟩,⟨Z1406,(R Z4833 u72 72),Z1406,Z1406⟩,⟨(R u109 Z2116 109),Z5557,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),Z6926,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2965,(R Z6938 u80 80),(R u1 Z5 1)⟩,⟨(R Z615 u108 108),(R Z4004 u72 72),(R Z7546 u108 108),(R Z615 u108 108)⟩,⟨Z1411,(R Z4842 u72 72),Z1411,Z1411⟩,⟨Z2138,Z5579,Z2138,Z2138⟩⟩,⟨⟨Z146,(R u64 (R u56 Z3284 56) 64),(R (R Z7075 u80 80) u108 108),Z146⟩,⟨Z803,Z4167,Z7772,Z803⟩,⟨(R u93 Z1530 93),Z4992,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2300 45),(R Z5982 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z343,Z3531,(R Z7220 u108 108),Z343⟩,⟨(R u84 Z1041 84),Z4442,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u39 Z1770 39),Z5141,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6362,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z511,Z3722,(R Z7421 u80 80),Z511⟩,⟨(R u84 Z1238 84),Z4704,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1954,Z5293,Z1954,Z1954⟩,⟨Z2628,Z6740,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3020 u60 60) u63 63),(R Z6976 u24 24),(R u65 Z29 65)⟩,⟨Z693,(R Z4043 u72 72),(R (R Z7636 u24 24) u108 108),Z693⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4874 u72 72),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2179,Z5636,Z2179,Z2179⟩⟩,⟨⟨(R u84 Z187 84),Z3353,(R Z7113 u24 24),(R u84 Z187 84)⟩,⟨(R u84 Z922 84),Z4210,Z7808,(R u84 Z922 84)⟩,⟨(R u93 Z1581 93),Z5036,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2326 109),(R Z6074 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z371,Z3579,(R Z7273 u108 108),Z371⟩,⟨Z1114,Z4506,Z1114,Z1114⟩,⟨Z1825,Z5208,Z1825,Z1825⟩,⟨(R u113 Z2514 113),(R Z6470 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z542,Z3760,(R Z7445 u80 80),Z542⟩,⟨Z1316,(R Z4754 u72 72),Z1316,Z1316⟩,⟨Z1975,Z5436,Z1975,Z1975⟩,⟨(R u56 Z2748 56),(R Z6772 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3080 124),Z7011,(R u65 Z63 65)⟩,⟨Z747,Z4080,(R Z7662 u24 24),Z747⟩,⟨(R u29 Z1473 29),Z4916,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2210,Z5710,Z2210,Z2210⟩⟩,⟨⟨Z259,Z3417,Z7147,Z259⟩,⟨(R u84 Z969 84),Z4248,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1654 u128 128),Z5071,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2359 109),Z6182,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z452 65),Z3618,(R Z7332 u24 24),(R u65 Z452 65)⟩,⟨Z1140,Z4545,Z1140,Z1140⟩,⟨Z1848,Z5229,Z1848,Z1848⟩,⟨(R u49 Z2531 49),Z6546,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z565,Z3841,(R Z7466 u80 80),Z565⟩,⟨Z1353,(R Z4777 u72 72),Z1353,Z1353⟩,⟨(R u39 Z2032 39),Z5476,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2785,(R Z6824 u24 24),Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3201,Z7057,(R u1 Z100 1)⟩,⟨Z784,Z4123,Z7718,Z784⟩,⟨(R u93 Z1496 93),Z4959,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2241,Z5781,Z2241,Z2241⟩⟩,⟨⟨(R Z295 u72 72),Z3464,Z7182,(R Z295 u72 72)⟩,⟨(R u84 Z1025 84),Z4362,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1735,Z5110,Z1735,Z1735⟩,⟨(R u109 Z2412 109),(R Z6298 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z492,Z3677,(R Z7398 u80 80),Z492⟩,⟨Z1177,Z4616,Z1177,Z1177⟩,⟨(R u109 Z1906 109),Z5256,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),(R Z6634 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z581,Z3879,(R Z7509 u24 24),Z581⟩,⟨Z1383,(R Z4817 u72 72),Z1383,Z1383⟩,⟨Z2067,Z5527,Z2067,Z2067⟩,⟨(R u56 Z2852 56),Z6885,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z2976 124),(R Z6944 u80 80),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4012 u72 72),(R (R Z7571 u24 24) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1419,(R Z4849 u72 72),Z1419,Z1419⟩,⟨Z2151,Z5596,Z2151,Z2151⟩⟩,⟨⟨(R Z162 u20 20),Z3319,(R Z7080 u80 80),(R Z162 u20 20)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4172,(R Z7779 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5000,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2306 45),(R Z6002 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3539,(R Z7235 u24 24),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1056 29),Z4450,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1812 u103 103),Z5152,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2493 49),Z6406,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z518,Z3729,(R (R Z7426 u24 24) u80 80),Z518⟩,⟨(R u29 Z1266 29),(R Z4737 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1962,Z5305,Z1962,Z1962⟩,⟨(R u124 Z2668 124),Z6748,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 (R u124 Z3026 124) 127),Z6986,(R u65 Z34 65)⟩,⟨Z714,Z4052,(R Z7641 u24 24),Z714⟩,⟨(R u124 Z1452 124),(R Z4889 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2184 u108 108),Z5657,(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨(R u1 Z213 1),Z3361,Z7122,(R u1 Z213 1)⟩,⟨Z927,Z4216,Z7835,Z927⟩,⟨(R u93 Z1591 93),Z5045,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2331 45),(R Z6110 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z377 u24 24),Z3586,(R Z7293 u80 80),(R Z377 u24 24)⟩,⟨(R Z1119 u24 24),Z4518,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1829,Z5212,Z1829,Z1829⟩,⟨(R u113 Z2518 113),(R Z6482 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z546,Z3764,(R Z7450 u80 80),Z546⟩,⟨Z1322,(R Z4759 u72 72),Z1322,Z1322⟩,⟨(R u39 Z1984 39),Z5445,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2754,Z6776,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7019 u108 108),(R u65 Z67 65)⟩,⟨Z768,Z4094,(R (R Z7668 u24 24) u108 108),Z768⟩,⟨(R u29 Z1477 29),Z4924,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2215,Z5718,Z2215,Z2215⟩⟩,⟨⟨Z267,Z3433,(R Z7153 u108 108),Z267⟩,⟨Z979,Z4330,Z979,Z979⟩,⟨(R (R Z1658 u80 80) u128 128),Z5091,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 Z2363 109),(R Z6234 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z466,Z3637,(R Z7339 u24 24),Z466⟩,⟨Z1145,Z4564,Z1145,Z1145⟩,⟨Z1856,Z5236,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z6573 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z569,Z3855,(R Z7477 u80 80),Z569⟩,⟨Z1357,(R Z4799 u72 72),Z1357,Z1357⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5494,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6839,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3208 u125 125) u128 128),(R Z7061 u108 108),(R u1 Z104 1)⟩,⟨Z788,Z4139,Z7735,Z788⟩,⟨(R u29 Z1502 29),Z4966,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2247,Z5805,Z2247,Z2247⟩⟩,⟨⟨(R Z299 u72 72),Z3488,(R (R Z7190 u24 24) u80 80),(R Z299 u72 72)⟩,⟨(R u84 Z1029 84),Z4379,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1750,Z5118,Z1750,Z1750⟩,⟨Z2435,(R Z6305 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z498,Z3684,(R (R Z7404 u80 80) u108 108),Z498⟩,⟨Z1182,Z4655,Z1182,Z1182⟩,⟨Z1931,Z5262,Z1931,Z1931⟩,⟨(R u49 Z2590 49),Z6654,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z585,(R Z3974 u72 72),(R Z7524 u108 108),Z585⟩,⟨Z1389,(R Z4824 u72 72),Z1389,Z1389⟩,⟨(R (R Z2082 u72 72) u120 120),Z5536,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u49 Z2895 49),(R Z6894 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z2986 124),(R Z6959 u24 24),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4023 u72 72),(R Z7598 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z4854 u72 72),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2158,Z5603,Z2158,Z2158⟩⟩,⟨⟨(R Z166 u20 20),Z3327,(R Z7088 u108 108),(R Z166 u20 20)⟩,⟨Z900,Z4194,Z7789,Z900⟩,⟨Z1553,Z5007,Z1553,Z1553⟩,⟨(R u109 Z2314 109),Z6022,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z355,Z3564,Z7246,Z355⟩,⟨(R u93 Z1077 93),Z4463,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),Z5160,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z528,Z3735,(R (R Z7430 u24 24) u80 80),Z528⟩,⟨(R u93 Z1287 93),(R Z4741 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,Z5421,Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R Z6757 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R u124 Z3031 124) 127),Z6995,(R u1 Z38 1)⟩,⟨(R Z719 u80 80),Z4062,(R Z7646 u24 24),(R Z719 u80 80)⟩,⟨(R u84 Z1456 84),Z4906,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2188 u108 108),Z5673,(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3393,Z7129,(R u65 Z227 65)⟩,⟨Z954,Z4228,Z954,Z954⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5060,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2335 45),Z6137,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3594,(R Z7298 u80 80),(R u1 Z408 1)⟩,⟨Z1127,Z4527,Z1127,Z1127⟩,⟨Z1833,Z5217,Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z6510,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z556,Z3794,(R Z7455 u80 80),Z556⟩,⟨Z1332,(R Z4766 u72 72),Z1332,Z1332⟩,⟨(R u39 Z1996 39),Z5455,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2777,(R Z6785 u80 80),Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7037,(R u65 Z71 65)⟩,⟨(R Z774 u80 80),Z4099,Z7688,(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),Z4928,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,Z5732,Z2232,Z2232⟩⟩,⟨⟨Z281,Z3452,Z7164,Z281⟩,⟨(R u84 Z1017 84),Z4342,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5096,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2383 45),Z6250,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z476,Z3644,Z7356,Z476⟩,⟨Z1160,Z4584,Z1160,Z1160⟩,⟨(R Z1865 u108 108),Z5241,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2555 113),Z6586,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z573,Z3866,(R Z7486 u80 80),Z573⟩,⟨Z1362,(R Z4804 u72 72),Z1362,Z1362⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5512,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6848,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7066,(R u65 Z118 65)⟩,⟨Z792,Z4147,Z7742,Z792⟩,⟨(R u29 Z1506 29),Z4977,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2257,Z5855,Z2257,Z2257⟩⟩,⟨⟨Z306,Z3496,(R Z7197 u80 80),Z306⟩,⟨(R u84 Z1033 84),Z4414,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1755,Z5127,Z1755,Z1755⟩,⟨Z2453,(R (R Z6321 u80 80) u108 108),Z2453,Z2453⟩⟩,⟨⟨Z503,Z3708,(R Z7412 u80 80),Z503⟩,⟨Z1193,Z4675,Z1193,Z1193⟩,⟨Z1940,Z5271,Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z6681,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z590,(R Z3979 u72 72),Z7533,Z590⟩,⟨Z1394,(R Z4829 u72 72),Z1394,Z1394⟩,⟨(R u45 Z2096 45),Z5549,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2928 113),Z6912,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2991,(R Z6972 u24 24),(R u65 Z25 65)⟩,⟨Z671,(R Z4030 u72 72),Z7625,Z671⟩,⟨(R u84 Z1444 84),(R Z4866 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2162,Z5620,Z2162,Z2162⟩⟩,⟨⟨(R u84 Z177 84),Z3337,(R Z7107 u24 24),(R u84 Z177 84)⟩,⟨(R Z906 u20 20),Z4203,(R Z7800 u108 108),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),Z5022,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2319 109),(R Z6042 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z362,Z3574,Z7259,Z362⟩,⟨Z1095,Z4487,Z1095,Z1095⟩,⟨Z1821,Z5176,Z1821,Z1821⟩,⟨(R u113 Z2510 113),(R Z6458 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z536,Z3741,(R Z7436 u80 80),Z536⟩,⟨Z1307,(R Z4746 u72 72),Z1307,Z1307⟩,⟨Z1971,Z5429,Z1971,Z1971⟩,⟨(R Z2731 u125 125),(R Z6767 u24 24),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3035 124),Z7003,(R u1 Z43 1)⟩,⟨Z724,Z4075,(R Z7655 u24 24),Z724⟩,⟨(R u29 Z1468 29),Z4911,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2198,Z5687,Z2198,Z2198⟩⟩,⟨⟨Z247,Z3401,(R Z7138 u108 108),Z247⟩,⟨(R Z960 u20 20),Z4235,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u64 Z1625 64),Z5064,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u45 Z2339 45),Z6150,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3614,(R Z7305 u80 80),(R u65 Z440 65)⟩,⟨Z1135,Z4533,Z1135,Z1135⟩,⟨Z1837,Z5224,Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6534,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z561,Z3823,(R (R Z7461 u80 80) u108 108),Z561⟩,⟨Z1347,(R Z4772 u72 72),Z1347,Z1347⟩,⟨(R u39 Z2001 39),Z5462,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2781 u120 120),Z6798,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u45 (R u29 Z3125 29) 45),(R Z7053 u80 80),(R u1 Z90 1)⟩,⟨Z780,Z4114,(R Z7705 u108 108),Z780⟩,⟨(R u93 Z1490 93),Z4935,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2237 u108 108),Z5741,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z291,Z3458,Z7175,Z291⟩,⟨(R u84 Z1021 84),Z4350,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5104,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2395 45),Z6270,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z486,Z3671,Z7373,Z486⟩,⟨(R Z1170 u24 24),Z4603,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1870 u108 108),Z5249,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2574,Z6614,Z2574,Z2574⟩⟩,⟨⟨Z577,Z3875,(R Z7501 u24 24),Z577⟩,⟨Z1370,(R Z4811 u72 72),Z1370,Z1370⟩,⟨(R u56 Z2046 56),Z5519,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6857,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 (R Z3263 u125 125) 127),(R Z7071 u80 80),(R u65 Z128 65)⟩,⟨Z796,Z4155,Z7761,Z796⟩,⟨(R u29 Z1510 29),Z4985,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2268 u60 60),Z5958,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z314,Z3505,Z7206,Z314⟩,⟨(R u84 Z1037 84),Z4427,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1761,Z5133,Z1761,Z1761⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6343 u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z507,Z3716,(R (R Z7416 u80 80) u108 108),Z507⟩,⟨Z1200,Z4688,Z1200,Z1200⟩,⟨Z1947,Z5279,Z1947,Z1947⟩,⟨(R u113 Z2614 113),(R Z6719 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z605,(R Z3984 u72 72),Z7541,Z605⟩,⟨Z1407,(R Z4836 u72 72),Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z5567,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2942 u125 125),Z6927,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2967 u60 60),(R Z6940 u80 80),(R u1 Z7 1)⟩,⟨(R (R Z616 u80 80) u108 108),(R Z4006 u72 72),Z7553,(R (R Z616 u80 80) u108 108)⟩,⟨Z1413,(R Z4843 u72 72),Z1413,Z1413⟩,⟨Z2146,Z5591,Z2146,Z2146⟩⟩,⟨⟨Z148,(R u64 (R (R Z3287 u60 60) u63 63) 64),(R Z7076 u80 80),Z148⟩,⟨(R u49 (R u1 Z840 1) 49),Z4168,(R Z7776 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z4993,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2301 45),Z5990,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3533,(R Z7227 u24 24),(R Z347 u72 72)⟩,⟨Z1042,Z4444,Z1042,Z1042⟩,⟨Z1789,Z5142,Z1789,Z1789⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6370,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z512,Z3724,(R (R Z7423 u24 24) u80 80),Z512⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4733 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1956,Z5296,Z1956,Z1956⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6741 u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3022 u60 60) u63 63),(R Z6977 u24 24),(R u65 Z30 65)⟩,⟨Z694,(R Z4044 u72 72),(R Z7637 u24 24),Z694⟩,⟨(R u124 Z1449 124),(R Z4883 u72 72),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2180,Z5641,Z2180,Z2180⟩⟩,⟨⟨(R Z189 u72 72),Z3355,(R Z7114 u24 24),(R Z189 u72 72)⟩,⟨(R u84 Z923 84),Z4211,Z7809,(R u84 Z923 84)⟩,⟨(R u93 Z1582 93),Z5037,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6078,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z374 u24 24),Z3581,Z7278,(R Z374 u24 24)⟩,⟨(R Z1116 u24 24),Z4507,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1826,Z5209,Z1826,Z1826⟩,⟨(R u113 Z2515 113),(R Z6473 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z543,Z3761,(R (R Z7446 u80 80) u108 108),Z543⟩,⟨Z1317,(R Z4755 u72 72),Z1317,Z1317⟩,⟨Z1976,Z5438,Z1976,Z1976⟩,⟨(R u56 Z2749 56),Z6773,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3082 124),Z7013,(R u65 Z64 65)⟩,⟨Z748,Z4082,(R Z7664 u24 24),Z748⟩,⟨(R u29 Z1474 29),Z4919,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2211,Z5711,Z2211,Z2211⟩⟩,⟨⟨Z261,Z3422,Z7148,Z261⟩,⟨(R u84 Z970 84),Z4326,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5088,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2360 109),(R Z6186 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z455,Z3620,(R (R Z7336 u24 24) u108 108),Z455⟩,⟨Z1142,Z4546,Z1142,Z1142⟩,⟨Z1850,Z5230,Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6550,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z566,Z3843,(R (R Z7469 u80 80) u108 108),Z566⟩,⟨Z1354,(R Z4778 u72 72),Z1354,Z1354⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5479,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2786 u120 120),Z6830,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3205 u125 125) u128 128),Z7058,(R u1 Z101 1)⟩,⟨Z785,Z4124,Z7725,Z785⟩,⟨(R (R u93 Z1499 93) u125 125),Z4960,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2243,Z5797,Z2243,Z2243⟩⟩,⟨⟨(R Z296 u72 72),Z3465,Z7183,(R Z296 u72 72)⟩,⟨(R u84 Z1026 84),Z4363,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1736,Z5113,Z1736,Z1736⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z6301 u24 24) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z495,Z3679,(R (R Z7399 u24 24) u80 80),Z495⟩,⟨Z1178,Z4651,Z1178,Z1178⟩,⟨(R Z1920 u103 103),Z5258,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6638 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z582,Z3881,Z7514,Z582⟩,⟨Z1384,(R Z4819 u72 72),Z1384,Z1384⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5530,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6886 u80 80),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z2983 124),Z6950,(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4014 u72 72),(R Z7573 u24 24),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1425,(R Z4850 u72 72),Z1425,Z1425⟩,⟨Z2152,Z5599,Z2152,Z2152⟩⟩,⟨⟨Z163,Z3320,(R Z7083 u24 24),Z163⟩,⟨(R u113 (R u65 Z875 65) 113),Z4182,(R Z7780 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5003,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2307 45),Z6006,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3540,Z7240,(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1057 29),Z4451,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1813 u103 103),Z5155,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2494 49),Z6414,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z519,Z3730,(R (R (R Z7427 u24 24) u80 80) u108 108),Z519⟩,⟨(R u29 Z1267 29),(R Z4738 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1963,Z5418,Z1963,Z1963⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6749 u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3028 124),Z6987,Z35⟩,⟨Z716,Z4054,(R Z7643 u24 24),Z716⟩,⟨(R u84 Z1453 84),(R Z4892 u72 72),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2185 u108 108),Z5658,(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨Z218,Z3373,Z7123,Z218⟩,⟨Z934,Z4219,Z7844,Z934⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5049,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2332 45),(R Z6122 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z378 u24 24),Z3589,(R Z7294 u80 80),(R Z378 u24 24)⟩,⟨(R Z1121 u24 24),Z4519,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1830,Z5213,Z1830,Z1830⟩,⟨(R u113 Z2519 113),(R Z6486 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z547,Z3765,(R Z7451 u80 80),Z547⟩,⟨Z1323,(R Z4761 u72 72),Z1323,Z1323⟩,⟨(R u39 Z1986 39),Z5447,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2768,Z6777,Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u124 Z3100 124) u128 128),Z7022,(R u65 Z68 65)⟩,⟨(R Z771 u80 80),Z4095,(R (R Z7670 u24 24) u108 108),(R Z771 u80 80)⟩,⟨(R u29 Z1481 29),Z4925,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2229,Z5719,Z2229,Z2229⟩⟩,⟨⟨Z268,Z3434,(R Z7154 u108 108),Z268⟩,⟨Z980,Z4332,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5092,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2364 109),Z6238,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z471,Z3639,Z7345,Z471⟩,⟨Z1146,Z4568,Z1146,Z1146⟩,⟨Z1857,Z5237,Z1857,Z1857⟩,⟨(R u113 Z2552 113),(R Z6574 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z570,Z3856,(R Z7479 u80 80),Z570⟩,⟨Z1358,(R Z4800 u72 72),Z1358,Z1358⟩,⟨(R u39 Z2037 39),Z5497,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u39 Z2803 39),Z6840,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3209 u125 125),Z7062,(R u65 Z115 65)⟩,⟨Z789,Z4142,Z7736,Z789⟩,⟨(R u29 Z1503 29),Z4968,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2249,Z5809,Z2249,Z2249⟩⟩,⟨⟨Z300,Z3489,(R Z7191 u80 80),Z300⟩,⟨(R u84 Z1030 84),Z4380,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1751,Z5121,Z1751,Z1751⟩,⟨(R u64 Z2447 64),(R Z6307 u80 80),(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z499,Z3686,(R Z7405 u80 80),Z499⟩,⟨Z1184,Z4656,Z1184,Z1184⟩,⟨Z1936,Z5263,Z1936,Z1936⟩,⟨(R u49 Z2591 49),Z6666,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z586,(R Z3975 u72 72),Z7525,Z586⟩,⟨Z1390,(R Z4826 u72 72),Z1390,Z1390⟩,⟨Z2083,Z5537,Z2083,Z2083⟩,⟨Z2916,Z6896,Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z2987 124),Z6963,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4024 u72 72),Z7599,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1441 84),(R Z4857 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2159,Z5606,Z2159,Z2159⟩⟩,⟨⟨(R Z167 u20 20),Z3328,Z7089,(R Z167 u20 20)⟩,⟨Z901,Z4198,(R Z7797 u108 108),Z901⟩,⟨(R u29 Z1554 29),Z5010,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2315 109),Z6030,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z357,Z3566,Z7248,Z357⟩,⟨(R u93 Z1082 93),Z4470,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,Z5163,Z1818,Z1818⟩,⟨(R u113 Z2506 113),Z6442,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z531,Z3737,(R (R Z7431 u24 24) u80 80),Z531⟩,⟨(R u93 Z1292 93),(R Z4742 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,Z5422,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6764 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R u124 Z3032 124) 127),Z6996,(R u1 Z39 1)⟩,⟨(R Z720 u80 80),Z4066,(R Z7652 u24 24),(R Z720 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z4908,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2189,Z5674,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z232 65),Z3395,(R Z7130 u108 108),(R u65 Z232 65)⟩,⟨(R Z957 u20 20),Z4231,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1606,Z5061,Z1606,Z1606⟩,⟨(R u45 Z2336 45),Z6138,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z415 1),Z3595,(R Z7299 u80 80),(R u1 Z415 1)⟩,⟨Z1132,Z4528,Z1132,Z1132⟩,⟨Z1834,Z5220,Z1834,Z1834⟩,⟨(R u49 Z2524 49),Z6514,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z557,Z3797,(R Z7456 u80 80),Z557⟩,⟨Z1335,(R Z4769 u72 72),Z1335,Z1335⟩,⟨(R u39 Z1998 39),Z5457,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2778,(R (R Z6786 u80 80) u108 108),Z2778,Z2778⟩⟩⟩,⟨⟨⟨Z87,(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7039,Z87⟩,⟨Z776,Z4100,Z7691,Z776⟩,⟨(R u93 Z1486 93),Z4930,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2233,Z5733,Z2233,Z2233⟩⟩,⟨⟨Z282,Z3454,Z7165,Z282⟩,⟨(R u84 Z1018 84),Z4347,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5097,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6251,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z478,Z3647,(R Z7363 u108 108),Z478⟩,⟨Z1165,Z4594,Z1165,Z1165⟩,⟨(R Z1866 u108 108),Z5242,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2556 113),Z6594,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z574,Z3868,Z7492,Z574⟩,⟨Z1365,(R Z4806 u72 72),Z1365,Z1365⟩,⟨Z2043,Z5514,Z2043,Z2043⟩,⟨(R u56 Z2841 56),(R Z6849 u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7068 u80 80),(R u65 Z125 65)⟩,⟨Z793,Z4148,(R Z7748 u108 108),Z793⟩,⟨(R u29 Z1507 29),Z4980,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2260,(R Z5907 u24 24),Z2260,Z2260⟩⟩,⟨⟨Z308,Z3498,(R Z7199 u80 80),Z308⟩,⟨(R u84 Z1034 84),Z4415,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1756,Z5129,Z1756,Z1756⟩,⟨(R u64 Z2454 64),(R Z6330 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z504,Z3710,(R Z7413 u80 80),Z504⟩,⟨Z1195,Z4676,Z1195,Z1195⟩,⟨Z1943,Z5272,Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6682,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z593,(R Z3980 u72 72),Z7534,Z593⟩,⟨Z1396,(R Z4831 u72 72),Z1396,Z1396⟩,⟨(R u109 Z2110 109),Z5553,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),(R Z6920 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2997,(R Z6973 u24 24),(R u65 Z26 65)⟩,⟨Z682,(R Z4031 u72 72),(R Z7633 u24 24),Z682⟩,⟨Z1445,(R Z4869 u72 72),Z1445,Z1445⟩,⟨Z2170,Z5623,Z2170,Z2170⟩⟩,⟨⟨(R u84 Z181 84),Z3339,(R Z7110 u24 24),(R u84 Z181 84)⟩,⟨(R Z907 u20 20),Z4204,Z7803,(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),Z5023,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2321 109),(R Z6054 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z364,Z3575,Z7266,Z364⟩,⟨Z1101,Z4492,Z1101,Z1101⟩,⟨Z1822,Z5178,Z1822,Z1822⟩,⟨(R u113 Z2511 113),(R Z6462 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z537,Z3756,(R (R Z7437 u80 80) u108 108),Z537⟩,⟨Z1309,(R Z4749 u72 72),Z1309,Z1309⟩,⟨Z1972,Z5431,Z1972,Z1972⟩,⟨Z2734,Z6768,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3037 127),Z7004,(R u1 Z44 1)⟩,⟨Z729,Z4076,(R Z7656 u24 24),Z729⟩,⟨(R u29 Z1469 29),Z4912,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2199,Z5696,Z2199,Z2199⟩⟩,⟨⟨Z250,Z3405,Z7143,Z250⟩,⟨Z962,Z4236,Z962,Z962⟩,⟨(R Z1627 u24 24),Z5066,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2356 109),Z6154,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3615,Z7311,(R u65 Z441 65)⟩,⟨Z1136,Z4534,Z1136,Z1136⟩,⟨Z1838,Z5225,Z1838,Z1838⟩,⟨(R u49 Z2528 49),Z6538,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z562,Z3829,(R Z7462 u80 80),Z562⟩,⟨Z1349,(R Z4773 u72 72),Z1349,Z1349⟩,⟨(R u39 Z2002 39),Z5468,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2782 u120 120),(R Z6806 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3158,Z7054,(R u1 Z91 1)⟩,⟨Z781,Z4115,Z7706,Z781⟩,⟨(R u93 Z1491 93),Z4953,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2238 u108 108),Z5745,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z292,Z3460,(R Z7176 u24 24),Z292⟩,⟨(R u84 Z1022 84),Z4351,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1712,Z5106,Z1712,Z1712⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6274,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z488,Z3672,(R Z7377 u108 108),Z488⟩,⟨(R Z1171 u24 24),Z4604,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1871,Z5251,Z1871,Z1871⟩,⟨Z2575,Z6618,Z2575,Z2575⟩⟩,⟨⟨Z578,Z3876,(R Z7503 u24 24),Z578⟩,⟨Z1374,(R Z4813 u72 72),Z1374,Z1374⟩,⟨(R u56 Z2047 56),Z5521,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2846 56),Z6860,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 (R u56 Z3278 56) 64),(R Z7072 u80 80),(R u65 Z129 65)⟩,⟨Z797,Z4156,(R Z7769 u108 108),Z797⟩,⟨(R u93 Z1527 93),Z4986,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),Z5966,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3506,Z7207,(R u39 Z320 39)⟩,⟨(R u84 Z1038 84),Z4428,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1762,Z5136,Z1762,Z1762⟩,⟨(R (R Z2483 u80 80) u108 108),Z6350,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z508,Z3718,(R Z7417 u80 80),Z508⟩,⟨(R u84 Z1228 84),Z4701,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1948,Z5280,Z1948,Z1948⟩,⟨(R u113 Z2615 113),Z6726,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z612 u80 80),(R Z3991 u72 72),Z7542,(R Z612 u80 80)⟩,⟨Z1408,(R Z4838 u72 72),Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z5570,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R Z6932 u80 80),Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z2973 124),(R Z6941 u80 80),(R u1 Z9 1)⟩,⟨(R (R Z617 u80 80) u108 108),(R Z4007 u72 72),Z7559,(R (R Z617 u80 80) u108 108)⟩,⟨Z1414,(R Z4844 u72 72),Z1414,Z1414⟩,⟨Z2147,Z5592,Z2147,Z2147⟩⟩,⟨⟨Z152,Z3317,(R Z7077 u80 80),Z152⟩,⟨(R u49 (R u1 Z846 1) 49),Z4170,(R Z7777 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),Z4996,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2303 45),Z5994,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3536,(R Z7230 u24 24),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1044 29),Z4447,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1800,Z5143,Z1800,Z1800⟩,⟨(R u49 Z2490 49),Z6382,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z513,Z3725,(R (R Z7424 u24 24) u80 80),Z513⟩,⟨Z1254,(R Z4734 u72 72),Z1254,Z1254⟩,⟨Z1957,Z5298,Z1957,Z1957⟩,⟨(R u124 Z2662 124),Z6743,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3023 u60 60),(R Z6979 u24 24),(R u65 Z31 65)⟩,⟨Z695,Z4050,(R Z7638 u24 24),Z695⟩,⟨(R u84 Z1450 84),(R Z4884 u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2182,Z5645,Z2182,Z2182⟩⟩,⟨⟨Z194,Z3357,Z7120,Z194⟩,⟨(R u84 Z924 84),Z4212,Z7810,(R u84 Z924 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5040,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2329,Z6082,Z2329,Z2329⟩⟩,⟨⟨Z375,Z3582,Z7284,Z375⟩,⟨(R Z1117 u24 24),Z4515,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1827,Z5210,Z1827,Z1827⟩,⟨(R u113 Z2516 113),(R Z6474 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z544,Z3762,(R Z7447 u80 80),Z544⟩,⟨Z1318,(R Z4757 u72 72),Z1318,Z1318⟩,⟨(R u39 Z1980 39),Z5441,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u56 Z2750 56),Z6774,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3087 124),(R Z7016 u108 108),(R u65 Z65 65)⟩,⟨Z750,Z4086,(R Z7665 u24 24),Z750⟩,⟨(R u29 Z1475 29),Z4922,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2212,Z5712,Z2212,Z2212⟩⟩,⟨⟨Z262,Z3427,Z7150,Z262⟩,⟨(R u84 Z971 84),Z4327,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5089,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2361 109),Z6190,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z459,Z3632,(R Z7337 u24 24),Z459⟩,⟨Z1143,Z4547,Z1143,Z1143⟩,⟨Z1851,Z5233,Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z6570,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z567,Z3850,(R (R Z7472 u80 80) u108 108),Z567⟩,⟨Z1355,(R Z4779 u72 72),Z1355,Z1355⟩,⟨(R u39 Z2034 39),Z5489,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2787,Z6831,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3206 u125 125) u128 128),Z7059,(R u1 Z102 1)⟩,⟨Z786,Z4134,Z7733,Z786⟩,⟨Z1500,Z4961,Z1500,Z1500⟩,⟨Z2244,Z5800,Z2244,Z2244⟩⟩,⟨⟨(R Z297 u72 72),Z3467,Z7185,(R Z297 u72 72)⟩,⟨(R u84 Z1027 84),Z4370,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1737,Z5115,Z1737,Z1737⟩,⟨(R u109 Z2421 109),(R (R Z6302 u24 24) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z496,Z3680,(R Z7402 u80 80),Z496⟩,⟨Z1180,Z4652,Z1180,Z1180⟩,⟨Z1924,Z5259,Z1924,Z1924⟩,⟨(R u49 Z2588 49),(R Z6641 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z583,Z3892,Z7522,Z583⟩,⟨Z1385,(R Z4820 u72 72),Z1385,Z1385⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5533,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6887,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z2984 124),Z6951,(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4015 u72 72),Z7588,(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z4852 u72 72),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2156,Z5601,Z2156,Z2156⟩⟩,⟨⟨(R Z164 u20 20),Z3324,Z7086,(R Z164 u20 20)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4183,Z7782,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),Z5005,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2312 45),Z6010,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3542,(R Z7241 u108 108),(R Z352 u103 103)⟩,⟨(R u93 Z1070 93),Z4452,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),Z5158,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2496 49),Z6426,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z522,Z3732,(R (R Z7428 u24 24) u80 80),Z522⟩,⟨(R u93 Z1281 93),(R Z4739 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1964,Z5419,Z1964,Z1964⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6751,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3029 124),Z6989,(R u1 Z36 1)⟩,⟨Z717,Z4055,(R Z7644 u24 24),Z717⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z4896 u72 72),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2186 u108 108),Z5661,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3382,Z7124,(R u65 Z221 65)⟩,⟨Z936,Z4220,Z7846,Z936⟩,⟨(R u93 Z1593 93),Z5058,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2333 45),Z6130,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z379 u24 24),Z3591,(R (R Z7295 u24 24) u80 80),(R Z379 u24 24)⟩,⟨Z1122,Z4520,Z1122,Z1122⟩,⟨Z1831,Z5215,Z1831,Z1831⟩,⟨(R u113 Z2521 113),Z6494,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z548,Z3773,(R Z7453 u80 80),Z548⟩,⟨Z1327,(R Z4762 u72 72),Z1327,Z1327⟩,⟨(R u39 Z1987 39),Z5449,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2769,(R (R Z6781 u24 24) u80 80),Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7028,(R u65 Z69 65)⟩,⟨(R Z772 u80 80),Z4096,(R (R Z7671 u24 24) u108 108),(R Z772 u80 80)⟩,⟨(R u29 Z1483 29),Z4926,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2230,Z5720,Z2230,Z2230⟩⟩,⟨⟨Z269,Z3439,(R Z7155 u108 108),Z269⟩,⟨Z988,Z4334,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5093,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2365 109),Z6242,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z472,Z3641,(R Z7346 u108 108),Z472⟩,⟨Z1147,Z4572,Z1147,Z1147⟩,⟨Z1860,Z5238,Z1860,Z1860⟩,⟨(R u113 Z2553 113),Z6578,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z571,Z3857,(R Z7481 u80 80),Z571⟩,⟨Z1359,(R Z4801 u72 72),Z1359,Z1359⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5501,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u127 Z2828 127),(R Z6841 u108 108),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3254 127),Z7063,(R u65 Z116 65)⟩,⟨Z790,Z4143,Z7737,Z790⟩,⟨(R u29 Z1504 29),Z4973,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2251,Z5841,Z2251,Z2251⟩⟩,⟨⟨Z303,Z3493,(R Z7192 u80 80),Z303⟩,⟨(R u84 Z1031 84),Z4386,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1752,Z5122,Z1752,Z1752⟩,⟨(R u64 Z2451 64),(R Z6311 u80 80),(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z501,Z3688,(R Z7409 u80 80),Z501⟩,⟨Z1190,Z4666,Z1190,Z1190⟩,⟨Z1937,Z5266,Z1937,Z1937⟩,⟨(R u113 Z2602 113),Z6674,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z587,(R Z3976 u72 72),Z7531,Z587⟩,⟨Z1391,(R Z4827 u72 72),Z1391,Z1391⟩,⟨(R u45 Z2084 45),Z5540,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z6902 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z2988 124),Z6966,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4027 u72 72),(R Z7605 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1442,(R Z4862 u72 72),Z1442,Z1442⟩,⟨Z2160,Z5612,Z2160,Z2160⟩⟩,⟨⟨(R u84 Z175 84),Z3333,(R Z7095 u24 24),(R u84 Z175 84)⟩,⟨(R Z904 u20 20),Z4199,(R Z7798 u108 108),(R Z904 u20 20)⟩,⟨(R u29 Z1555 29),Z5015,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2317 109),Z6034,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z358,Z3570,Z7251,Z358⟩,⟨(R u93 Z1083 93),Z4471,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1819,Z5172,Z1819,Z1819⟩,⟨(R u113 Z2507 113),(R Z6450 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z533,Z3738,(R (R Z7432 u24 24) u80 80),Z533⟩,⟨(R u93 Z1293 93),(R Z4744 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,Z5424,Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z6765,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3033 124),Z7001,(R u1 Z41 1)⟩,⟨(R Z721 u80 80),Z4070,(R (R Z7653 u24 24) u108 108),(R Z721 u80 80)⟩,⟨(R u124 Z1458 124),Z4909,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2191,Z5675,Z2191,Z2191⟩⟩,⟨⟨(R u65 Z233 65),Z3397,Z7131,(R u65 Z233 65)⟩,⟨(R Z958 u20 20),Z4232,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u64 Z1613 64),Z5062,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u45 Z2337 45),Z6139,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z429,Z3596,(R (R Z7300 u80 80) u108 108),Z429⟩,⟨Z1133,Z4531,Z1133,Z1133⟩,⟨Z1835,Z5222,Z1835,Z1835⟩,⟨(R u49 Z2525 49),Z6522,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z559,Z3799,(R Z7457 u80 80),Z559⟩,⟨Z1336,(R Z4770 u72 72),Z1336,Z1336⟩,⟨(R u39 Z1999 39),Z5458,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2779,(R Z6788 u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨Z88,(R u45 (R u29 Z3115 29) 45),Z7042,Z88⟩,⟨Z778,Z4102,(R Z7698 u108 108),Z778⟩,⟨(R u93 Z1487 93),Z4931,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,Z5736,Z2235,Z2235⟩⟩,⟨⟨Z283,Z3455,(R Z7173 u80 80),Z283⟩,⟨(R u84 Z1019 84),Z4348,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5100,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2386 45),Z6258,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z481,Z3649,Z7364,Z481⟩,⟨Z1167,Z4595,Z1167,Z1167⟩,⟨(R Z1868 u108 108),Z5245,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2557 113),(R Z6601 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z575,Z3873,Z7493,Z575⟩,⟨Z1368,(R Z4807 u72 72),Z1368,Z1368⟩,⟨(R u56 Z2044 56),Z5515,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6850,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7069 u80 80),(R u65 Z126 65)⟩,⟨Z794,Z4150,Z7754,Z794⟩,⟨(R u29 Z1508 29),Z4982,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2266 u60 60),Z5935,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u39 Z309 39),Z3500,(R Z7200 u80 80),(R u39 Z309 39)⟩,⟨(R u84 Z1035 84),Z4422,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1759,Z5131,Z1759,Z1759⟩,⟨(R u64 Z2455 64),(R Z6341 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z505,Z3712,(R Z7414 u80 80),Z505⟩,⟨Z1196,Z4686,Z1196,Z1196⟩,⟨Z1945,Z5275,Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z6683,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z594,(R Z3982 u72 72),(R Z7539 u108 108),Z594⟩,⟨Z1402,(R Z4832 u72 72),Z1402,Z1402⟩,⟨(R u109 Z2115 109),Z5554,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),Z6924,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2999,(R Z6974 u24 24),(R u65 Z27 65)⟩,⟨Z688,(R Z4032 u72 72),(R Z7634 u24 24),Z688⟩,⟨(R u124 Z1446 124),(R Z4870 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2171,Z5632,Z2171,Z2171⟩⟩,⟨⟨Z182,Z3351,(R (R Z7111 u24 24) u108 108),Z182⟩,⟨(R u84 Z920 84),Z4206,Z7804,(R u84 Z920 84)⟩,⟨(R u29 Z1567 29),Z5024,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2322 109),Z6066,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z366,Z3577,Z7269,Z366⟩,⟨Z1102,Z4494,Z1102,Z1102⟩,⟨Z1823,Z5181,Z1823,Z1823⟩,⟨(R u113 Z2512 113),(R Z6463 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z539,Z3758,(R Z7442 u80 80),Z539⟩,⟨Z1310,(R Z4751 u72 72),Z1310,Z1310⟩,⟨Z1973,Z5432,Z1973,Z1973⟩,⟨Z2744,Z6769,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3042 127),(R Z7009 u108 108),(R u1 Z45 1)⟩,⟨Z745,Z4078,(R (R Z7660 u24 24) u108 108),Z745⟩,⟨(R u29 Z1470 29),Z4914,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2203,Z5700,Z2203,Z2203⟩⟩,⟨⟨Z255,Z3410,(R Z7145 u108 108),Z255⟩,⟨(R u84 Z967 84),Z4246,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1643,Z5067,Z1643,Z1643⟩,⟨(R u109 Z2357 109),Z6170,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3616,Z7312,(R u65 Z446 65)⟩,⟨Z1137,Z4535,Z1137,Z1137⟩,⟨Z1845,Z5226,Z1845,Z1845⟩,⟨(R u49 Z2529 49),(R Z6541 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z563,Z3830,(R Z7463 u80 80),Z563⟩,⟨Z1351,(R Z4774 u72 72),Z1351,Z1351⟩,⟨(R u39 Z2003 39),Z5474,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2783 u120 120),(R Z6819 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z3169 64),Z7055,(R u1 Z92 1)⟩,⟨Z782,Z4116,Z7707,Z782⟩,⟨(R u93 Z1493 93),Z4955,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2239 u108 108),Z5774,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z293,Z3462,Z7177,Z293⟩,⟨(R u84 Z1023 84),Z4352,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1723,Z5108,Z1723,Z1723⟩,⟨(R u109 Z2409 109),Z6278,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z489,Z3674,Z7383,Z489⟩,⟨(R Z1172 u24 24),Z4614,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5252,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2576 49),Z6622,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z579,Z3877,(R Z7504 u24 24),Z579⟩,⟨Z1380,(R Z4814 u72 72),Z1380,Z1380⟩,⟨(R u56 Z2049 56),Z5523,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6863 u108 108),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 (R u56 Z3279 56) 64),(R Z7073 u80 80),(R u65 Z130 65)⟩,⟨Z799,Z4162,Z7770,Z799⟩,⟨(R u93 Z1528 93),Z4989,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),Z5974,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z321,Z3527,Z7210,Z321⟩,⟨(R u84 Z1039 84),Z4432,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1763,Z5138,Z1763,Z1763⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6354 u24 24),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z509,Z3719,(R Z7418 u80 80),Z509⟩,⟨Z1229,Z4702,Z1229,Z1229⟩,⟨Z1950,Z5283,Z1950,Z1950⟩,⟨(R u113 Z2616 113),(R Z6736 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z3992 u72 72),Z7543,(R (R Z613 u80 80) u108 108)⟩,⟨Z1409,(R Z4839 u72 72),Z1409,Z1409⟩,⟨Z2133,Z5572,Z2133,Z2133⟩,⟨Z2953,(R (R Z6934 u24 24) u80 80),Z2953,Z2953⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39632 ok39632)
