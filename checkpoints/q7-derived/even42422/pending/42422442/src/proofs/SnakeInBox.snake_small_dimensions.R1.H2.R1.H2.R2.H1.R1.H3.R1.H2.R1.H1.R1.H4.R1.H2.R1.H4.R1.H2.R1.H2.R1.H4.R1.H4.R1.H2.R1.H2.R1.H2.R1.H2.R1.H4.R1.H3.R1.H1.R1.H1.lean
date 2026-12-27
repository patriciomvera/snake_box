import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s32104 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 57349) (lf 57349)) (node (lf 86441664369572614550798358) (lf 1135019269370642508) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115624304824) (lf 1135030259856408672) (lf 106115624304824) (lf 106115624304824)) (node (lf 9224371956932425629850) (lf 8560172030501967134728) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13355901063) (lf 3375405) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 100067235512366) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 972862741193359374) (lf 128107668906183) (lf 128107668906183)) (node (lf 8929278100447367282850) (lf 972858889278324756) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3422740499) (lf 3162467) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864341) (lf 1134992876326158364) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065159822) (lf 1130512369127571492) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 59930564993069) (lf 7305658340891777351716) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7896026205551422750854) (lf 1335422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543145) (lf 1135030259721961512) (lf 4362543145) (lf 4362543145)) (node (lf 119311441649815) (lf 1130538759688732742) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 9076870070726705397868) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 53330676293661) (lf 98966247473176) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747322053) (lf 882790748243132424) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 6051207673089068548108) (lf 16980353237) (lf 16980353237))) (node (node (lf 900803497552822404) (lf 3506491) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234445) (lf 123158187999296) (lf 11611234445) (lf 11611234445)) (node (lf 8560262138234951729288) (lf 972862741596012564) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443613413) (lf 9076861015148939018260) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840616371656237074) (lf 3285391) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101716973625493) (lf 6715398556030482104350) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 936839992360697894) (lf 15101206733) (lf 15101206733)) (node (lf 9298226494919463764140) (lf 7969876235535350530084) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48932092846101) (lf 810733699330375708) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548467) (lf 8265006131814288850990) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 1130538760896692312) (lf 6510288983) (lf 6510288983)) (lf 974937))) (node (node (node (lf 2483200005) (lf 3211543) (lf 2483200005) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 116558702215196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512007) (lf 1130481581190922252) (lf 13490512007) (lf 13490512007)) (node (lf 14967038111) (lf 9076536751577721241612) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217674763) (lf 3342663) (lf 42334217674763) (lf 42334217674763)) (node (lf 11142328850567594852390) (lf 14228111444) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551661581) (lf 1044920335768289302) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 7969822184643240591382) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230220957885309074) (lf 10940022812) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855654) (lf 1134993975972691998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 972878684984377400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1908945) (lf 9002983975657512042532) (lf 1908945) (lf 1908945))) (node (node (lf 119309428007049) (lf 963857187447529502) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 7896107283534492270646) (lf 4094074925) (lf 4094074925)) (node (lf 119311441666201) (lf 1130538762238869612) (lf 119311441666201) (lf 119311441666201)) (lf 1024123))) (node (node (node (lf 2617319431) (lf 3277089) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583015338118) (lf 10604232734) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 1130531059214909452) (lf 44535120437257) (lf 44535120437257)) (node (lf 827459) (lf 1107963581577822222) (lf 827459) (lf 827459))) (node (node (lf 918828892453707908) (lf 3359063) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1581229) (lf 8264925054926368129048) (lf 1581229) (lf 1581229)) (node (lf 8707854109071898132620) (lf 118757658394656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047258153) (lf 1044936275599491104) (lf 7047258153) (lf 7047258153))) (node (node (lf 87421443301523) (lf 12885450816) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 105561572507688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1062957274601717828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415221) (lf 8560181070686570725444) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85837127537679366701088780) (lf 963869282075697204) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4362592287) (lf 1135012667670364224) (lf 4362592287) (lf 4362592287)) (node (lf 680011) (lf 972852292208558088) (lf 680011) (lf 680011)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (node (lf 999886538786652302) (lf 1135023662652096579) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 680003) (lf 698136016694919176) (lf 680003) (lf 680003)) (node (lf 6510321693) (lf 7969930263337716285448) (lf 6510321693) (lf 6510321693))) (node (node (lf 40134926082057) (lf 3457327) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 138550143057966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 1130533258372415502) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 6789140490831622602772) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161191059) (lf 3342691) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 7527172387765978988572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 972867687720615972) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429720636300764741676) (lf 8707610890496253411364) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31337759301653) (lf 810731500307120152) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719513) (lf 7379508371979579588652) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061571270) (lf 1062963871671484496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69826975031351))) (node (node (node (lf 1597579) (lf 3162383) (lf 1597579) (lf 1597579)) (node (lf 10625756967207516225560) (lf 116558433779736) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412670172896167502018) (lf 1130517864806744072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353181) (lf 972854491231813644) (lf 16980353181) (lf 16980353181))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 11611185293) (lf 116561655005256) (lf 11611185293) (lf 11611185293)) (node (lf 1679563) (lf 1062934734143586324) (lf 1679563) (lf 1679563)) (node (lf 16443547813) (lf 972859988789952534) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235091) (lf 3539315) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 8264961087021922041886) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 1044926383417786406) (lf 14430150867) (lf 14430150867)) (node (lf 1958123) (lf 7969885242734605287460) (lf 1958123) (lf 1958123))) (node (node (lf 48932092846089) (lf 918820090991370268) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564851) (lf 1008901982499110958) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 1130534363923857512) (lf 53332287332425) (lf 53332287332425)) (lf 7986683961))) (node (node (node (lf 10000343173) (lf 3424537) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049378) (lf 10470015004) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 747682759690207244) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510288977) (lf 8560172032700990390284) (lf 6510288977) (lf 6510288977))) (node (node (lf 9887797121270128132100) (lf 3391821) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819226791) (lf 138553498501216) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 1130537656955863062) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 882795691481792544) (lf 15638257831) (lf 15638257831))) (node (node (lf 1237015) (lf 10603749406) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1008901980485435432) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 1062950677531951160) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679219) (lf 9076843009546522525732) (lf 7852679219) (lf 7852679219))) (node (node (lf 972878684850667656) (lf 109955995164712) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107741) (lf 8265105215404137693238) (lf 8389107741) (lf 8389107741)) (node (lf 123709622395033) (lf 1130538762775740532) (lf 123709622395033) (lf 123709622395033)) (lf 2056435))) (node (node (node (lf 4764852231) (lf 3309861) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 13690830888) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333810761) (lf 1130537656284774412) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892581) (lf 7305649321597894688782) (lf 1892581) (lf 1892581))) (node (node (lf 1215988393071165446) (lf 3178841) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 3557187603) (lf 864774699795087384) (lf 3557187603) (lf 3557187603)) (node (lf 14027415695) (lf 138004547862560) (lf 14027415695) (lf 14027415695)) (node (lf 15638241481) (lf 1107994367903711264) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615582834823) (lf 13691543628) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 1008916274136809512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 1130537660042870852) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329169461) (lf 8560262135479863541828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386137229) (lf 954868679756505152) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341871) (lf 9298113886230101524552) (lf 8523341871) (lf 8523341871)) (node (lf 1810635) (lf 6789140484234552836104) (lf 1810635) (lf 1810635)) (lf 1040481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18144022470681) (lf 117656200593443) (lf 18144022470681) (lf 18144022470681)) (node (lf 1728707) (lf 698140414741495816) (lf 1728707) (lf 1728707)) (node (lf 8389369933) (lf 9002983960264349253640) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760605869319544422404) (lf 3522869) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477723173) (lf 116560312827956) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 81372115107860) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693605) (lf 7969732111551181389844) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3342697) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 900805695837372444) (lf 101716973740181) (lf 101716973740181)) (node (lf 184724396580936) (lf 1098968479434702884) (lf 184724396580936) (lf 184724396580936)) (node (lf 16980484325) (lf 7674674287159932289060) (lf 16980484325) (lf 16980484325))) (node (node (lf 48930482233367) (lf 954846689523949592) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565532897432) (lf 7896107278036934131756) (lf 105565532897432) (lf 105565532897432)) (node (lf 9076798002144061472918) (lf 1130538760359821392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1112522164304265398))) (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 10201579544) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 1130531058946473992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338079) (lf 6125057699778824273932) (lf 6510338079) (lf 6510338079))) (node (node (lf 9597722763) (lf 3260741) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 13422805064) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 1107970730417373204) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986815079) (lf 7231862349700968775702) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 9298059819944828796958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369477) (lf 1130534359494672422) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040960209) (lf 8560226089090658467876) (lf 16040960209) (lf 16040960209))) (node (node (lf 101715094462613) (lf 1134992876326379548) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056371) (lf 7527172400960118521908) (lf 2056371) (lf 2056371)) (node (lf 5973385241) (lf 1130538761970434152) (lf 5973385241) (lf 5973385241)) (lf 7852597337))) (node (node (node (lf 11074117765) (lf 3473693) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 100066161770526) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 891789700288266252) (lf 48933703852103) (lf 48933703852103)) (node (lf 106389051217826615441096736) (lf 8560262104693537964044) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 95118293049477) (lf 3211601) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 9297861658262689251352) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 137999849668640) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781959) (lf 1044925280483049504) (lf 16577781959) (lf 16577781959))) (node (node (lf 30238247673863) (lf 1597480) (lf 30238247673863) (lf 30238247673863)) (node (lf 105015777091735) (lf 900819985864507432) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704738771093) (lf 1130538758749208632) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 8707745999584586399782) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 117660831105064) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 8265042170506912530496) (lf 16980123837) (lf 16980123837)) (node (lf 977398781112287384) (lf 8559919828922833928200) (lf 977398781112287384) (lf 977398781112287384)) (lf 114852565098911132447113276))) (node (node (node (lf 9597689991) (lf 3227943) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 1032232) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 738675560569667598) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876131) (lf 8707601871202370748430) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911371) (lf 3440987) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 900803496814116888) (lf 16308953267) (lf 16308953267)) (node (lf 16040681671) (lf 135250333057056) (lf 16040681671) (lf 16040681671)) (node (lf 16040960235) (lf 1108004263508508704) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488007) (lf 14362001475) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 963882476215304232) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 972886381565771846) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461493) (lf 8560226107782356140102) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282651873428) (lf 918844280247222307) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 963880279876485192) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 6789149491433807593480) (lf 1827019) (lf 1827019)) (lf 1024065)))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 1335429) (lf 1335429)) (node (lf 53328528793625) (lf 85772107743256) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926090784102505085681668) (lf 747682759421771784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305037) (lf 666609712812425228) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187370117) (lf 3359035) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532857727317475340) (lf 109963377180726) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906121) (lf 1130504671472320532) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906709733) (lf 9076689878363098628116) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 3309933) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 963857187447570462) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712333) (lf 882796796832153638) (lf 1712333) (lf 1712333)) (node (lf 16980484269) (lf 8781478931584518651940) (lf 16980484269) (lf 16980484269))) (node (node (lf 31338296188949) (lf 83571339976728) (lf 31338296188949) (lf 31338296188949)) (node (lf 516147) (lf 9298167914032467279916) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 1130533263338471512) (lf 48934106603593) (lf 48934106603593)) (lf 7986913385))) (node (node (node (lf 4630585349) (lf 3227925) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 98966515908636) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 1098963530357309448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321431) (lf 7674584201973245181964) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624270987) (lf 3211591) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 138552156323916) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132727140421) (lf 747682760361295894) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927751) (lf 8560027923010472411158) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108525670533) (lf 3506557) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 9298113863140357341214) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610133) (lf 1130511270958104632) (lf 64327403610133) (lf 64327403610133)) (node (lf 1958097) (lf 9076734923155465437220) (lf 1958097) (lf 1958097))) (node (node (lf 119309428007063) (lf 864777994370547742) (lf 119309428007063) (lf 119309428007063)) (node (lf 9224227824150015983770) (lf 9298167918430513791028) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311441764553) (lf 1130537662727225452) (lf 119311441764553) (lf 119311441764553)) (lf 860217))) (node (node (node (lf 13221798021) (lf 3408159) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 116558836432926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 972862741059141644) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709958095056) (lf 6051198666989325418510) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 918820095354028164) (lf 3391829) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959233624260750) (lf 810731499300388888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 107762541953056) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 1107975676205760544) (lf 1908841) (lf 1908841))) (node (node (lf 84022336846697872777953286) (lf 11678277678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 100064014286888) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 972885282054144068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 9076897053841562697766) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 900814488306475052) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 954868682575216704) (lf 12684992669) (lf 12684992669)) (node (lf 761939) (lf 7969660047360073564168) (lf 761939) (lf 761939)) (lf 1139548161054572732))) (node (node (node (lf 10134610055) (lf 3424553) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 116559775957036) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 882790748645785614) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892515) (lf 6051207677487115059220) (lf 1892515) (lf 1892515))) (node (node (lf 11745353871) (lf 3318163) (lf 11745353871) (lf 11745353871)) (node (lf 29140480991253) (lf 711654505716105244) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040648847) (lf 747687706351681572) (lf 16040648847) (lf 16040648847)) (node (lf 9224444023324234301610) (lf 1108016358136594464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7895918115861830975622) (lf 16912769148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 963886874261880872) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 1062958374113345606) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513849524) (lf 9076861048134287851600) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 18144022421519) (lf 1135017065582231619) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543137) (lf 8265105231896812109908) (lf 4362543137) (lf 4362543137)) (node (lf 2056403) (lf 8560117987306438590472) (lf 2056403) (lf 2056403)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 86441664369572614550798350) (lf 112163273293900) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 565315) (lf 129752774959212) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525))) (node (node (lf 13356032135) (lf 3440941) (lf 13356032135) (lf 13356032135)) (node (lf 11745468587) (lf 112161863598126) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 1044920335231418382) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876069) (lf 1098959680723746836) (lf 1876069) (lf 1876069))) (node (node (lf 82814444134824463330082835) (lf 3195235) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 85770363011100) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065127054) (lf 936838892849070116) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 68726792233005) (lf 7674593222366639472676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1253401) (lf 1032259) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 123153758814248) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415255) (lf 1130522267685158992) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 9076897092324469669996) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 100065759117336) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840344261) (lf 1130511267736879112) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 738667307118886924) (lf 14832803997) (lf 14832803997))) (node (node (lf 109961364447366) (lf 3522875) (lf 109961364447366) (lf 109961364447366)) (node (lf 15906218155) (lf 138551351017536) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443769480) (lf 1130522263658627092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676933) (lf 9076897043945958047764) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840614172431630340) (lf 3309935) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 6715425577628246376478) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 1130517866820010022) (lf 15101206729) (lf 15101206729)) (node (lf 1957999) (lf 8560172045895129923620) (lf 1957999) (lf 1957999))) (node (node (lf 31338296188937) (lf 819740898585133084) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548459) (lf 9298023799943902789678) (lf 1548459) (lf 1548459)) (node (lf 53332287348761) (lf 1062977065811017832) (lf 53332287348761) (lf 53332287348761)) (lf 974905))) (node (node (node (lf 4630683653) (lf 3227927) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 117658213859356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503909063) (lf 1130484879725854732) (lf 15503909063) (lf 15503909063)) (node (lf 1826975) (lf 6789149493632830849036) (lf 1826975) (lf 1826975))) (node (node (lf 42334217805837) (lf 3490121) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 123159664394326) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947140) (lf 1130531059885998102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 9076861016248450646038) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230218758660702340) (lf 10469531676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 900814488306286632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974708232082422267924) (lf 1130522266074546232) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 130857723298000) (lf 9076770951952484466724) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 828746454143238280) (lf 963857187447791646) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 8265042165009354391606) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493385) (lf 1130537662861443182) (lf 123709622493385) (lf 123709622493385)) (lf 1040507))) (node (node (node (lf 4764803079) (lf 3178789) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981061849222) (lf 11543085096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 1062934733606715404) (lf 57730333745221) (lf 57730333745221)) (node (lf 827427) (lf 6125057700878335901710) (lf 827427) (lf 827427))) (node (node (lf 1171471) (lf 3408215) (lf 1171471) (lf 1171471)) (node (lf 12886327468) (lf 7379508360984463310872) (lf 12886327468) (lf 12886327468)) (node (lf 8707854107422429315212) (lf 127553751547936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047028777) (lf 1098979471933243424) (lf 7047028777) (lf 7047028777))) (node (node (lf 87421443301511) (lf 13087801408) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 918844280247222312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834291348) (lf 1130533261996294212) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8389566549) (lf 9076689904751377694788) (lf 8389566549) (lf 8389566549))) (node (node (lf 85837127663781805736280084) (lf 900819985864613942) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 7822338331533634011208) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608356753915930) (lf 1044909887320227848) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1040509)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 999903581552459926) (lf 1135023667417153620) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 1130481580922486792) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 8560226073697495678984) (lf 6241820749) (lf 6241820749))) (node (node (lf 9740061028098481635332) (lf 3391797) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 11677974574) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1098963530759962638) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 7231862348601457147924) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 3178857) (lf 12013723795) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 7822320292945868685340) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1513262256791060552) (lf 1044925283906158628) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16980484331) (lf 9076545771971115532324) (lf 16980484331) (lf 16980484331))) (node (node (lf 48929945346069) (lf 900803493190197272) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703129) (lf 810742499382820908) (lf 106115288703129) (lf 106115288703129)) (node (lf 8191327264458147414166) (lf 1130533262801600592) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135805928259798))) (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 10625756967207516209176) (lf 117657945423896) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7822338331541218279556) (lf 972862740790706184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 1044912086343483404) (lf 1826911) (lf 1826911))) (node (node (lf 2885804043) (lf 3178821) (lf 2885804043) (lf 2885804043)) (node (lf 15906218149) (lf 117661166649416) (lf 15906218149) (lf 15906218149)) (node (lf 1925323) (lf 1130533258775068692) (lf 1925323) (lf 1925323)) (node (lf 15369543845) (lf 1107967979624333334) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 864777998329970718) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1130531060959739942) (lf 14430134419) (lf 14430134419)) (node (lf 1958119) (lf 8560181053094384680996) (lf 1958119) (lf 1958119))) (node (node (lf 84628054252200188107210772) (lf 954848888547205148) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564827) (lf 1135002772065714222) (lf 1564827) (lf 1564827)) (node (lf 6510288981) (lf 1099005862830047336) (lf 6510288981) (lf 6510288981)) (lf 958569))) (node (node (node (lf 11074084997) (lf 3375389) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 10603528222) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1130494775330652172) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332287299617) (lf 8560181039900245147660) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887797121271134789636) (lf 3440973) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11745419407) (lf 15033417824) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 1107970730551590934) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577847527) (lf 891802890870751264) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238247673875) (lf 13087522846) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957911) (lf 900818886352863272) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510599237829) (lf 1130533261190987832) (lf 121510599237829) (lf 121510599237829)) (node (lf 111830139851395719213236274) (lf 9076861023945032040484) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 972878684850651272) (lf 109964249595944) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559221) (lf 9298167919530025418806) (lf 12953559221) (lf 12953559221)) (node (lf 1008925627905638600) (lf 5460866824533992112136) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 2056427))) (node (node (node (lf 2617434119) (lf 3326245) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241189) (lf 14227767336) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852041) (lf 1107970729880502284) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925349) (lf 7674584203072756809742) (lf 1925349) (lf 1925349))) (node (node (lf 1215997189164187654) (lf 3277145) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12282405043) (lf 7822320290746845429784) (lf 12282405043) (lf 12282405043)) (node (lf 14966988999) (lf 138004682096672) (lf 14966988999) (lf 14966988999)) (node (lf 128108541542600) (lf 1107999865461932064) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782161559) (lf 13690830915) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 1135017065582231592) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 1107993270875504708) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576213) (lf 9002983993249698086980) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572181645) (lf 963875879145463872) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341855) (lf 954873080621727816) (lf 8523341855) (lf 8523341855)) (node (lf 2056413) (lf 7674584199774221926408) (lf 2056413) (lf 2056413)) (lf 1040449)))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 1106053) (lf 1106053)) (node (lf 35736342749213) (lf 117656200593475) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 9076861008551869251592) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205152083657170950) (lf 3408183) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59926403915789) (lf 123157382692916) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 738675560972320788) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564549) (lf 8560027921910960783380) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509587) (lf 3178861) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025331) (lf 810734797835272222) (lf 134702591025331) (lf 134702591025331)) (node (lf 1513262256791060552) (lf 1107975678689460260) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15906676941) (lf 7969822192339821985828) (lf 15906676941) (lf 15906676941))) (node (node (lf 31337759301641) (lf 963853888912908312) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532881048) (lf 9298059827641410191404) (lf 105565532881048) (lf 105565532881048)) (node (lf 9076798001593970114710) (lf 1044953871208480856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135805122822326))) (node (node (node (lf 872488965) (lf 3522835) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 86871887822876) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1062934733338279944) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 6789140486433576091660) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 116561923440716) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 1130538756333289492) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047274567) (lf 7305649325995941199894) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 900806795349000222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 1098969578946330662) (lf 46734814781461) (lf 46734814781461)) (node (lf 1958125) (lf 8707800041680603316260) (lf 1958125) (lf 1958125))) (node (node (lf 119307280507029) (lf 85770363232284) (lf 119307280507029) (lf 119307280507029)) (node (lf 1400987) (lf 7822320306140008218676) (lf 1400987) (lf 1400987)) (node (lf 6510288921) (lf 1071986464089030764) (lf 6510288921) (lf 6510288921)) (lf 7852597305))) (node (node (node (lf 13221601413) (lf 3490077) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 105563719991326) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 1130512367516958732) (lf 57729796874311) (lf 57729796874311)) (node (lf 1013431976714764496) (lf 9002983962463372509196) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112710479093893) (lf 3244369) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971431) (lf 6715326495137909162008) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724033677) (lf 101165472088096) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 1062939679260966944) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447000599) (lf 11544059948) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 918834384642424872) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 891820488761327684) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 8560262118987189125158) (lf 16577880275) (lf 16577880275))) (node (node (lf 221195) (lf 138551552344104) (lf 221195) (lf 221195)) (node (lf 12685058221) (lf 9298059838636526469184) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905540248) (lf 8707493781512778776584) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 139104664527069))) (node (node (node (lf 10134560903) (lf 3260711) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 95669054717996) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614661) (lf 747682759824424974) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925351) (lf 9002749776382260445198) (lf 1925351) (lf 1925351))) (node (node (lf 10671480971) (lf 3473755) (lf 10671480971) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 7896161310237346398232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13624729743) (lf 135248185573408) (lf 13624729743) (lf 13624729743)) (node (lf 15906726091) (lf 1099005860212703264) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532423) (lf 15033720928) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 1008918473160097832) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 1130522267014070342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664330421) (lf 9076861042636729712710) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282651873420) (lf 918844286085726280) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 1135017065716875336) (lf 12819292335) (lf 12819292335)) (node (lf 2056415) (lf 7969741112153366380552) (lf 2056415) (lf 2056415)) (lf 8389402689)))) (node (node (node (node (lf 1597573) (lf 3457291) (lf 1597573) (lf 1597573)) (node (lf 53330676293663) (lf 86871619387416) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681079912863791333380) (lf 1130494775062216712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980386013) (lf 6051198665889813790732) (lf 16980386013) (lf 16980386013))) (node (node (lf 83572078723204) (lf 3391803) (lf 83572078723204) (lf 83572078723204)) (node (lf 11068532865973856059404) (lf 123157516910646) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262142083443769540) (lf 1130511268542185492) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 9002983966861419020308) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801187861) (lf 3162479) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 1008893184392364062) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 1130511269750145062) (lf 15101206729) (lf 15101206729)) (node (lf 15906480301) (lf 9076626836764408348708) (lf 15906480301) (lf 15906480301))) (node (node (lf 48930482233365) (lf 711654507528044572) (lf 48930482233365) (lf 48930482233365)) (node (lf 417835) (lf 1135001672554086444) (lf 417835) (lf 417835)) (node (lf 5973401685) (lf 1130534362850115672) (lf 5973401685) (lf 5973401685)) (lf 7986913369))) (node (node (node (lf 1409392645) (lf 3277077) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 100066027552796) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 1130537656016338952) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1843423) (lf 7969732107153134878732) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 13691240524) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 1130504671606538262) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 8707601875600417259542) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508519) (lf 954849990877544478) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 891813891691561016) (lf 64327135043605) (lf 64327135043605)) (node (lf 15906709713) (lf 8560262117887677497380) (lf 15906709713) (lf 15906709713))) (node (node (lf 101715094446217) (lf 900806791724818462) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 1008905281033994292) (lf 1548349) (lf 1548349)) (node (lf 119311441764505) (lf 1108015258624950299) (lf 119311441764505) (lf 119311441764505)) (lf 729145))) (node (node (node (lf 1105927) (lf 3440927) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 117658348077086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 972854493581082636) (lf 57729259986953) (lf 57729259986953)) (node (lf 123709958062288) (lf 675618011578810382) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 918828891447050372) (lf 3424597) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953444525) (lf 819738698689347608) (lf 12953444525) (lf 12953444525)) (node (lf 8707854109071898132676) (lf 138001863180320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047274569) (lf 1044926379994693664) (lf 7047274569) (lf 7047274569))) (node (node (lf 84023517438318590189256710) (lf 12080930868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 900825483422728232) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 1130522266879852612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566579) (lf 9002983986652628320312) (lf 8389566579) (lf 8389566579))) (node (node (lf 1269899) (lf 963864884028997667) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 963875881829974080) (lf 16980091053) (lf 16980091053)) (node (lf 761931) (lf 738665108095631368) (lf 761931) (lf 761931)) (lf 1139548160517701820))) (node (node (node (lf 11208351879) (lf 3457321) (lf 11208351879) (lf 11208351879)) (node (lf 10920724715757726105608) (lf 123156845821996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 119311039013063) (lf 1130511268139532302) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990891) (lf 738671705165398036) (lf 1990891) (lf 1990891))) (node (node (lf 783713206178758790) (lf 3375457) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538930286629) (lf 6715326497336932417564) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071978771065159878) (lf 828752501791981604) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1941613) (lf 1108019656671526944) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900690) (lf 16912449603) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542185) (lf 1135023662652096552) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610110881991) (lf 1130533262130511942) (lf 122610110881991) (lf 122610110881991)) (node (lf 1103514964915290292) (lf 9003074076237361938520) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 52229017165839) (lf 954875276826345507) (lf 52229017165839) (lf 52229017165839)) (node (lf 11806208975238779568160) (lf 9298122900026426048596) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1728667) (lf 7305793433487435923464) (lf 1728667) (lf 1728667)) (lf 3195139))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (node (lf 105014031999119) (lf 963886874261880867) (lf 105014031999119) (lf 105014031999119)) (node (lf 581699) (lf 698134917183275016) (lf 581699) (lf 581699)) (node (lf 6510321749) (lf 7674737322161552801800) (lf 6510321749) (lf 6510321749))) (node (node (lf 1122313) (lf 3457325) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 116559910174766) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 1130531059349127182) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 1107966880112705556) (lf 7315726437) (lf 7315726437))) (node (node (lf 10134659219) (lf 3228003) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 7379508363183486566428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071978770662473870) (lf 1130517866685792292) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13429788191944845590604) (lf 7969741127546529169444) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 18143619768341) (lf 1597566) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719541) (lf 138546921832488) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 1044949473161969744) (lf 122609976533143) (lf 122609976533143)) (lf 7986667575))) (node (node (node (lf 1204363) (lf 3293453) (lf 1204363) (lf 1204363)) (node (lf 10625612834976808796184) (lf 105563317338136) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 117111478853765) (lf 891797947497889800) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353229) (lf 747674506507845644) (lf 16980353229) (lf 16980353229))) (node (node (lf 109961364447364) (lf 3350935) (lf 109961364447364) (lf 109961364447364)) (node (lf 130303739125901) (lf 12885934144) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 1044920335634071572) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676901) (lf 738672804677025814) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840616371656237060) (lf 3342703) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 7379517371482252951582) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 972868789379727398) (lf 1728595) (lf 1728595)) (node (lf 1648386740300103782) (lf 8707745998485074772004) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 48930482233353) (lf 864776894858919964) (lf 48930482233353) (lf 48930482233353)) (node (lf 1548443) (lf 7822320302841473335342) (lf 1548443) (lf 1548443)) (node (lf 5973401673) (lf 1130533264412213352) (lf 5973401673) (lf 5973401673)) (lf 7986815065))) (node (node (node (lf 4630814725) (lf 3277079) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 123155772080156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 137998104789004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1843297) (lf 8707610877302113878028) (lf 1843297) (lf 1843297))) (node (node (lf 9887652997285959254020) (lf 3539273) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745452199) (lf 138552827412566) (lf 11745452199) (lf 11745452199)) (node (lf 100344237589254090412032012) (lf 1062934734277804054) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798375) (lf 747687700647411744) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957683957892) (lf 13087506460) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 1008900880973791272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400518164) (lf 1044936279022436408) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 8707908128071660404772) (lf 1990771) (lf 1990771))) (node (node (lf 972861642219094152) (lf 1134993975838007326) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094009373) (lf 9298059833138968330294) (lf 4094009373) (lf 4094009373)) (node (lf 123709622493337) (lf 1130538762373087342) (lf 123709622493337) (lf 123709622493337)) (lf 1007731))) (node (node (node (lf 1543626759) (lf 3195173) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 11677319208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 1130533258238197772) (lf 48933166948361) (lf 48933166948361)) (node (lf 843843) (lf 6789140487533087719438) (lf 843843) (lf 843843))) (node (node (lf 25840603750411) (lf 3424599) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 7896017195049270280216) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 138004279394336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282128667113555558440) (lf 1107986671322202144) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615985504407) (lf 13423108168) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 954873077803057192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1130534361507938372) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 7969930296323065118788) (lf 8389566517) (lf 8389566517))) (node (node (lf 85837127663781805736280076) (lf 963870381587324982) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 9298077857433082495048) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 1107960283042938888) (lf 1827037) (lf 1827037)) (lf 8523849825)))) (node (node (node (node (lf 286731) (lf 3547567) (lf 286731) (lf 286731)) (node (lf 999903581552459918) (lf 116556688949315) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 698139315229851656) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 8707800026287440527368) (lf 8389369941) (lf 8389369941))) (node (node (lf 9740205143286557491204) (lf 3424565) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 109963242962996) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 1130537656418992142) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852630117) (lf 7305649324896429572116) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161207443) (lf 3211625) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 8265042150715703230492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1513262256791060552) (lf 1062939682415673380) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15906726093) (lf 7231952429390097743908) (lf 15906726093) (lf 15906726093))) (node (node (lf 18143619768329) (lf 900827138058944536) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565532897460) (lf 8265006130714777223212) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571222) (lf 1130534362313244752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135805928259766))) (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 123155503644696) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 1130522262853320712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338135) (lf 1098955282677235724) (lf 6510338135) (lf 6510338135))) (node (node (lf 5033287691) (lf 3195205) (lf 5033287691) (lf 5033287691)) (node (lf 12684992653) (lf 123158724870216) (lf 12684992653) (lf 12684992653)) (node (lf 1663115) (lf 1130534358286712852) (lf 1663115) (lf 1663115)) (node (lf 1892455) (lf 6125057705276382412822) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670547) (lf 3375481) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 7896107270340352737310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 1062940781927301158) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958063) (lf 9002902910864219226148) (lf 1958063) (lf 1958063))) (node (node (lf 84628054252200188107194376) (lf 963856087935901724) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2056383) (lf 8265006135112823734324) (lf 2056383) (lf 2056383)) (node (lf 5973385289) (lf 1130537662458789992) (lf 5973385289) (lf 5973385289)) (lf 958553))) (node (node (node (lf 13221568645) (lf 3391773) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682161262724) (lf 94568603549726) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 1130504670935449612) (lf 57729259987013) (lf 57729259987013)) (node (lf 6510288929) (lf 8560226075896518934540) (lf 6510288929) (lf 6510288929))) (node (node (lf 95118293049483) (lf 3457357) (lf 95118293049483) (lf 95118293049483)) (node (lf 16040452263) (lf 16912466044) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 90170355646496) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 936838887815544864) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650343447) (lf 327715) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669491) (lf 918833285130780712) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771141) (lf 1130534360702631992) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 8560118003799113007142) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 112163272884264) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 1008906380545622070) (lf 12953559213) (lf 12953559213)) (node (lf 8265118743802991411352) (lf 7231754255613330292744) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 2072701))) (node (node (node (lf 4764917767) (lf 3162407) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174537) (lf 15033172008) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 1107962482402443276) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990885) (lf 7969732108252646506510) (lf 1990885) (lf 1990885))) (node (node (lf 1215997190170861578) (lf 3359067) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 12148170899) (lf 7896107267041817853976) (lf 12148170899) (lf 12148170899)) (node (lf 16040730823) (lf 138005084799008) (lf 16040730823) (lf 16040730823)) (node (lf 1925227) (lf 1044953867785797664) (lf 1925227) (lf 1925227))) (node (node (lf 100615985488019) (lf 13691805772) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813353) (lf 109959619084328) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 1130538759554515012) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 8707908145663846449220) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 846763051944411276) (lf 1135012667535679552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 8265105225299742343240) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 7969732104954111623176) (lf 1810587) (lf 1810587)) (lf 8523620417)))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 1138821) (lf 1138821)) (node (lf 53328528793629) (lf 138546921832515) (lf 53328528793629) (lf 53328528793629)) (node (lf 46734412161093) (lf 85221278220296) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 6051171644292049518604) (lf 8389369885) (lf 8389369885))) (node (node (lf 9740205152083657170948) (lf 3424567) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11068316684945203691532) (lf 12080627764) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013001) (lf 747682760227078164) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564517) (lf 8707601874500905631764) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004497941) (lf 3195245) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 819741997224230942) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432137) (lf 828753601303609382) (lf 14027432137) (lf 14027432137)) (node (lf 15906676909) (lf 8560118002699601379364) (lf 15906676909) (lf 15906676909))) (node (node (lf 48929945346057) (lf 963877532842246168) (lf 48929945346057) (lf 48929945346057)) (node (lf 499755) (lf 7822338316140471222316) (lf 499755) (lf 499755)) (node (lf 1777753) (lf 1130531064315183192) (lf 1777753) (lf 1777753)) (lf 1112522164304265398))) (node (node (node (lf 1409359877) (lf 3178773) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 10469310492) (lf 1351843) (lf 1351843)) (node (lf 12027664485213765386246) (lf 1130533257969762312) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6376054815) (lf 7231862344203410636812) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 117661435084876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 137998775877654) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274535) (lf 7674584207470803320854) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 7896161313535881281566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610181) (lf 1130537658029604902) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040927441) (lf 8781587017975575740452) (lf 16040927441) (lf 16040927441))) (node (node (lf 101715094462601) (lf 810734798842003486) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056363) (lf 9298059832039456702516) (lf 2056363) (lf 2056363)) (node (lf 103971162662587912732344344) (lf 1130534364192292972) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 7852466233))) (node (node (node (lf 11074183301) (lf 3522845) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 109961766567966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 1130517865075179532) (lf 44535120453641) (lf 44535120453641)) (node (lf 1013431976714764496) (lf 8707908114877520871436) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112711552966797) (lf 3342673) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971407) (lf 7895918115857467949080) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 138001057775648) (lf 130306155323533) (lf 130306155323533)) (node (lf 15503777959) (lf 1071946878649925664) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832446984211) (lf 11543273516) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 963870381587218472) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206549) (lf 1130512371275055172) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 9002983976757023670310) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 8456265768) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 900825487046672448) (lf 12685058205) (lf 12685058205)) (node (lf 1008925627771322520) (lf 666607513789169672) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1139548161054703836))) (node (node (node (lf 11208302727) (lf 3309863) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 98967589650476) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502125765) (lf 1130494775464869902) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990887) (lf 9076536752677232869390) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911367) (lf 3490139) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 8265096191712208519192) (lf 1482805) (lf 1482805)) (node (lf 16040845511) (lf 138005219033120) (lf 16040845511) (lf 16040845511)) (node (lf 15906726059) (lf 1108013059601661984) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782210711) (lf 15033172035) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772715033) (lf 1135019264605519912) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038389123694614) (lf 1044943975603830854) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980628) (lf 8560262142076933308496) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414155484147122316) (lf 918844280247222339) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 8265096220299510841420) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 8560036922513145774088) (lf 1826971) (lf 1826971)) (lf 794689)))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 1138823) (lf 1138823)) (node (lf 35736342732825) (lf 10200875032) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681115941660810297348) (lf 828747552714588168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304989) (lf 6124985642184786214924) (lf 15101304989) (lf 15101304989))) (node (node (lf 900803497552822404) (lf 3440955) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068532865973856010252) (lf 12214845494) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7969930299079227113608) (lf 1130512368053829652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 9003056024455457079316) (lf 15638241477) (lf 15638241477))) (node (node (lf 83417800140907063963435012) (lf 3211631) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 86869874638878) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712329) (lf 891803996086911014) (lf 1712329) (lf 1712329)) (node (lf 139104127590573) (lf 7305793448880598712356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759285257) (lf 85766403588124) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558540946620442) (lf 8264952088618760306734) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106603545) (lf 1098997066737025112) (lf 48934106603545) (lf 48934106603545)) (lf 7986913337))) (node (node (node (lf 2483134469) (lf 3293461) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 1107970729612066824) (lf 14430052551) (lf 14430052551)) (node (lf 15101321375) (lf 8560027917512914272268) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 61027123585063) (lf 123159530176596) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535388872717) (lf 1130517865746268182) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 9002749780780306956310) (lf 7986798663) (lf 7986798663))) (node (node (lf 6641530511650192507012) (lf 3473791) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 8265105202209998159902) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632900) (lf 1130512370469748792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941737) (lf 8707836070477622345764) (lf 1941737) (lf 1941737))) (node (node (lf 119307280490633) (lf 900806791725080606) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 7379562420672666271798) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 1108015261108060268) (lf 123709622509769) (lf 123709622509769)) (lf 7047159865))) (node (node (node (lf 1006706695) (lf 3522847) (lf 1006706695) (lf 1006706695)) (node (lf 819750800901554310) (lf 123155906297886) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852101) (lf 1130522263121756172) (lf 48933703852101) (lf 48933703852101)) (node (lf 123709823844560) (lf 6051207674188580175886) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 918828892453707914) (lf 3473749) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1433773) (lf 900803493189976088) (lf 1433773) (lf 1433773)) (node (lf 8117504253868195217548) (lf 108862053597216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047274537) (lf 1107976775717404704) (lf 7047274537) (lf 7047274537))) (node (node (lf 84023517546404981246148614) (lf 12214362166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 1008911876090232872) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406036) (lf 1044942876092203076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679253) (lf 9076861034940148318264) (lf 7852679253) (lf 7852679253))) (node (node (lf 1286173) (lf 963864884029186092) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 9298167925027583557696) (lf 16980091037) (lf 16980091037)) (node (lf 778323) (lf 747672307484590088) (lf 778323) (lf 778323)) (lf 9335178535360133824700))) (node (node (node (lf 13355835527) (lf 3506473) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826474012186542088) (lf 138550008840236) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 128107132035271) (lf 1130512367651176462) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 828743699054985236) (lf 1925315) (lf 1925315))) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 819740897712603164) (lf 31339638464533) (lf 31339638464533)) (node (lf 999913480043151502) (lf 882795697320525860) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68726792478797) (lf 6789149506826970382372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7896026202252887867526) (lf 16913031292) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639465) (lf 1008923970718318632) (lf 3825639465) (lf 3825639465)) (node (lf 122610110881943) (lf 1130534361642156102) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041811574325428) (lf 9076861052532334362712) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 34636696838159) (lf 963882476215304259) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575609) (lf 9298167936022699835476) (lf 12953575609) (lf 12953575609)) (node (lf 2056395) (lf 7674728314962298044424) (lf 2056395) (lf 2056395)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 855771350710796430) (lf 963886874261880899) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 614467) (lf 1130480481410842632) (lf 614467) (lf 614467)) (node (lf 6510321741) (lf 8560181037701221892104) (lf 6510321741) (lf 6510321741))) (node (node (lf 22541666164741) (lf 3506477) (lf 22541666164741) (lf 22541666164741)) (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013061) (lf 1062934733740933134) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852597349) (lf 6125057704176870785044) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 864776898818342940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 972867689868099620) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845590572) (lf 8560036937906308562980) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13745439023113) (lf 702645109250031640) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 8264925065921484406828) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 1130531063778312272) (lf 135804116066455) (lf 135804116066455)) (lf 65428660084791))) (node (node (node (lf 1335435) (lf 3326221) (lf 1335435) (lf 1335435)) (node (lf 10625756950164884652056) (lf 109961363914776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 117111747289221) (lf 1130512367248523272) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832738461) (lf 828739301008474124) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 3408193) (lf 1138699) (lf 1138699)) (node (lf 12684992677) (lf 112163608428616) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 1130531059751780372) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 891795194289324054) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460773) (lf 7896026205547059920926) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 1130522264866586662) (lf 5839167571) (lf 5839167571)) (node (lf 1648378493627318318) (lf 7674737337554715590692) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 48932092911641) (lf 900805692213452828) (lf 48932092911641) (lf 48932092911641)) (node (lf 2056381) (lf 9298167915131978907694) (lf 2056381) (lf 2056381)) (node (lf 5973401625) (lf 1071984265065775208) (lf 5973401625) (lf 5973401625)) (lf 7986815033))) (node (node (node (lf 9463472261) (lf 3326231) (lf 9463472261) (lf 9463472261)) (node (lf 810742502000967812) (lf 138548935098396) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 738675560435449868) (lf 1646665) (lf 1646665)) (node (lf 6510338129) (lf 9076626823570268815372) (lf 6510338129) (lf 6510338129))) (node (node (lf 9887797112474035109892) (lf 3375437) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11745452175) (lf 14362329174) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 1130534358420930582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 828752495148040224) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230220957885309060) (lf 10940039198) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407757334) (lf 819750793317302312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 1130531062167699512) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 8781695104366632828964) (lf 7986913395) (lf 7986913395))) (node (node (lf 972878684850667668) (lf 86869874860062) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389107757) (lf 900819989488533558) (lf 8389107757) (lf 8389107757)) (node (lf 119311307448473) (lf 1108019656671526939) (lf 119311307448473) (lf 119311307448473)) (lf 2072827))) (node (node (node (lf 2617368583) (lf 3260709) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 13422362664) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 1098955283147685900) (lf 57729259970569) (lf 57729259970569)) (node (lf 106994141370981130044981282) (lf 7231862345302922264590) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961448981879698046982) (lf 3539287) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3691421747) (lf 7379517368183718068248) (lf 3691421747) (lf 3691421747)) (node (lf 14027415751) (lf 129752774836256) (lf 14027415751) (lf 14027415751)) (node (lf 15638257865) (lf 1107993268392067104) (lf 15638257865) (lf 15638257865))) (node (node (lf 118208171548823) (lf 13423370312) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 963880277192015912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 1098986071620747332) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852433461) (lf 8560226106682844512324) (lf 7852433461) (lf 7852433461))) (node (node (lf 85837127663780156267462668) (lf 900825483422752832) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 918844283602698312) (lf 4228243487) (lf 4228243487)) (node (lf 1810643) (lf 6125057697579801018376) (lf 1810643) (lf 1810643)) (lf 8523849793)))) (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 8191210140077751713934) (lf 1135024762163740739) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 1130484879457419272) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 8560262102494514708488) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205152082650513412) (lf 3473717) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926403964965) (lf 112162266251316) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 85222083526676) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693637) (lf 7674584206371291693076) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 9298059818845317169180) (lf 101716973740197) (lf 101716973740197)) (node (lf 184723389907016) (lf 1071946881670430756) (lf 184723389907016) (lf 184723389907016)) (node (lf 15906726061) (lf 7305739405685070168100) (lf 15906726061) (lf 15906726061))) (node (node (lf 31338296188951) (lf 918817891968114712) (lf 31338296188951) (lf 31338296188951)) (node (lf 101717040857240) (lf 7822320301741961707564) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076770979996205891734) (lf 1130537660848177232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135805928128694))) (node (node (node (lf 7158066364012550996100) (lf 3260687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 1044920334828765192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523620447) (lf 1107962482066194444) (lf 8523620447) (lf 8523620447))) (node (node (lf 80396297311661228071944203) (lf 3227973) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15906218125) (lf 138551887888456) (lf 15906218125) (lf 15906218125)) (node (lf 1679437) (lf 1130537656821645332) (lf 1679437) (lf 1679437)) (node (lf 7449944167) (lf 6789140491931134230550) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321931657349) (lf 3449251) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 8265042151815214858270) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1130533259983028262) (lf 1744981) (lf 1744981)) (node (lf 16040960233) (lf 7969930278730879074340) (lf 16040960233) (lf 16040960233))) (node (node (lf 84122774184073) (lf 963856087936163868) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466523) (lf 864790092957876276) (lf 1466523) (lf 1466523)) (node (lf 48933972287513) (lf 1108013062084804712) (lf 48933972287513) (lf 48933972287513)) (lf 958521))) (node (node (node (lf 10000375941) (lf 3440925) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 98966650126366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 1130511268005314572) (lf 40136939708425) (lf 40136939708425)) (node (lf 6510223393) (lf 8707800028486463782924) (lf 6510223393) (lf 6510223393))) (node (node (lf 112710479093899) (lf 3178833) (lf 112710479093899) (lf 112710479093899)) (node (lf 16040452239) (lf 7379400274593406222360) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301381) (lf 91269867290656) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911015) (lf 972867685371379744) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836387863) (lf 1335336) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 954862082686615592) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307415701) (lf 1130537659237564472) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 9076626837863919976486) (lf 16443662547) (lf 16443662547))) (node (node (lf 237595) (lf 116561319460904) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 7896107289032050409536) (lf 12953559197) (lf 12953559197)) (node (lf 1008925627905638552) (lf 7674476113383164837896) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 8389566573))) (node (node (node (lf 4765048839) (lf 3211559) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 16912449576) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 698139315632504846) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876163) (lf 8560027918612425900046) (lf 1876163) (lf 1876163))) (node (node (lf 1215997190170861574) (lf 3391835) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16308936883) (lf 9298059816646293913624) (lf 16308936883) (lf 16308936883)) (node (lf 14027382927) (lf 135247849324571) (lf 14027382927) (lf 14027382927)) (node (lf 7449976939) (lf 1098997064119549984) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532435) (lf 14227767363) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 954875276826345512) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 1130517868967493702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461525) (lf 9076861041537218084932) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990878240020267148) (lf 105561572532288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 9298122893429356281928) (lf 12953575599) (lf 12953575599)) (node (lf 1827027) (lf 8560027915313891016712) (lf 1827027) (lf 1827027)) (lf 1024097)))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 1204357) (lf 1204357)) (node (lf 35736342749209) (lf 138551552360572) (lf 35736342749209) (lf 35736342749209)) (node (lf 97926681115943860034904130) (lf 738675560167014408) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305045) (lf 5534689831825006821388) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370119) (lf 3522871) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532865973856059428) (lf 105565330604086) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035209) (lf 1130494775867523092) (lf 128107132035209) (lf 128107132035209)) (node (lf 6778560549) (lf 7969822183543728963604) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190542357) (lf 3244397) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 918821190502776862) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206733) (lf 1130504672680280102) (lf 15101206733) (lf 15101206733)) (node (lf 16980484301) (lf 8707691955289546227748) (lf 16980484301) (lf 16980484301))) (node (node (lf 18143619751945) (lf 1134990677303123992) (lf 18143619751945) (lf 18143619751945)) (node (lf 1007677) (lf 954857687458938924) (lf 1007677) (lf 1007677)) (node (lf 53332287348821) (lf 1062968269717995608) (lf 53332287348821) (lf 53332287348821)) (lf 974965))) (node (node (node (lf 2483101701) (lf 3195157) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 95667980976156) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 1130534357481406472) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8523603999) (lf 7305649320498383061004) (lf 8523603999) (lf 8523603999))) (node (node (lf 11476787339) (lf 3162439) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 738675561106538518) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986864231) (lf 7969732112650693017622) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339626117) (lf 3473789) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 8265096195010743402526) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 882806692436803640) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958121) (lf 9002947946860493013028) (lf 1958121) (lf 1958121))) (node (node (lf 119307280507017) (lf 819741998096760862) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056347) (lf 8265096207105371308084) (lf 2056347) (lf 2056347)) (node (lf 123709622509781) (lf 1099008061853302892) (lf 123709622509781) (lf 123709622509781)) (lf 860249))) (node (node (node (lf 13221666949) (lf 3359007) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 112160789856286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 972854491231772684) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709958095064) (lf 9076861010750892507148) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 774704907278172292) (lf 3375445) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384938639) (lf 8264852997332330070040) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 107756703186971) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870068535266164902) (lf 1098968476816801824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47832447049751) (lf 13087637548) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 1008906378532012072) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 1130517868833275972) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 9076861025044543668262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 13087260712) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 8265096213702441074752) (lf 16980091061) (lf 16980091061)) (node (lf 778333) (lf 6789068426640514777096) (lf 778333) (lf 778333)) (lf 1139548161054703804))) (node (node (node (lf 13355786375) (lf 3326247) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 109962706092076) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 1130504671069667342) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 9076861011850404134926) (lf 1892547) (lf 1892547))) (node (node (lf 10671480967) (lf 3539291) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579237) (lf 8265105198911463276568) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966907023) (lf 747687708499165220) (lf 14966907023) (lf 14966907023)) (node (lf 16040943787) (lf 1108015258624950304) (lf 16040943787) (lf 16040943787))) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655849) (lf 112158642372648) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748167) (lf 1130531063107223622) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980596) (lf 9002983999846767853648) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302559) (lf 963880277192015939) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 9298113888429124780108) (lf 12819226783) (lf 12819226783)) (node (lf 1728715) (lf 7969822176946659196936) (lf 1728715) (lf 1728715)) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 53328528777241) (lf 95667712540696) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681115943859833552900) (lf 1130504670667014152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832804045) (lf 8559955859918876213260) (lf 14832804045) (lf 14832804045))) (node (node (lf 109960357789828) (lf 3473723) (lf 109960357789828) (lf 109960357789828)) (node (lf 11611234469) (lf 109964048269376) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 1130517865612050452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 9076843000750429503508) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980732527781374738436) (lf 3244399) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859493557) (lf 8264916051025648255006) (lf 134702859493557) (lf 134702859493557)) (node (lf 1843409) (lf 1130512369261789222) (lf 1843409) (lf 1843409)) (node (lf 139104127393965) (lf 7674728330355460833316) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48929945329673) (lf 774704902311346204) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564861) (lf 8264961095818015064110) (lf 1564861) (lf 1564861)) (node (lf 53332287348809) (lf 1130537661385048152) (lf 53332287348809) (lf 53332287348809)) (lf 974953))) (node (node (node (lf 4630618117) (lf 3162391) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 109961632350236) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 1130538755527983112) (lf 15503794375) (lf 15503794375)) (node (lf 1827031) (lf 8707601870102859120652) (lf 1827031) (lf 1827031))) (node (node (lf 42333143932939) (lf 3293511) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 138552693194836) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 972862741730230294) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 9076536757075279380502) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822122132367603810436) (lf 10201096216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 963857190132301854) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 1130517868027969592) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1941713) (lf 8781623046772594769956) (lf 1941713) (lf 1941713))) (node (node (lf 119309428007061) (lf 918821190502998046) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575901) (lf 7527172402059630149686) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509721) (lf 1108015258960576620) (lf 123709622509721) (lf 123709622509721)) (lf 13872483031964266987576))) (node (node (node (lf 1543577607) (lf 3244321) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981531652258) (lf 138549069316126) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 1044920335097200652) (lf 57729796874309) (lf 57729796874309)) (node (lf 843877) (lf 738668406630514702) (lf 843877) (lf 843877))) (node (node (lf 7527046286980775231620) (lf 3539285) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1581231) (lf 963853888912687128) (lf 1581231) (lf 1581231)) (node (lf 8707800064226900869260) (lf 138001997414432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7047258185) (lf 972878680487821344) (lf 7047258185) (lf 7047258185))) (node (node (lf 84023517546408279848181766) (lf 12886237248) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7010591510958326464662) (lf 1135012667535654952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9002984002601856041108) (lf 1130531062973005892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 7674737355146901635140) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 18143888187405) (lf 900818886352986164) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1008911878103760960) (lf 1564735) (lf 1564735)) (node (lf 778315) (lf 828737101985218568) (lf 778315) (lf 778315)) (lf 8523800687))) (node (node (node (lf 11208417415) (lf 3522857) (lf 11208417415) (lf 11208417415)) (node (lf 10920940896786378424328) (lf 11543756844) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912455614601) (lf 1130517865209397262) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 936830091722489876) (lf 1990819) (lf 1990819))) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 918820090991149084) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071971074081079438) (lf 891802896575283236) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68726792478765) (lf 7231871364596804927524) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7896026205551489900678) (lf 1032227) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 117656200593448) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 1130537660177088582) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 9076861061328427384936) (lf 2023543) (lf 2023543))) (node (node (lf 52228882882575) (lf 1135019264605519939) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953559225) (lf 1008923972731666518) (lf 12953559225) (lf 12953559225)) (node (lf 1663131) (lf 7969876220142187741192) (lf 1663131) (lf 1663131)) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p32104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x439679790e51e4d43a6202822f0d82096421c833721cf15943c850e59d9a018c0d290dea1773c9c79780631e72436445b8931101e42ea871c8bf2182095a870c6ef1e69437e04990dd9032436e45288c12085436620286bd0ace10e286bc2cd1fc54356854848f1e6e1ecc78890d383820292823d0471262242c37250d18026008c353854d085d0a8615682a10771433e7df88b8a19b1eac79b50cb84b6406e80d8876a193229446050c78026007c862c551064a050a439c22f031e0ce4137815910e60962861c79f1e71430647c8874a17f060c0e081bb1e5e3a3c2b480ff02b51fe63fc88aa8afb0abc26c80da8af315f42bc8600a17b0d6479c50bb812642e60d28ecc83d30ab40f4906ca16f19ec3ba50b588061a4c29a841ca037229446090408b23103423c901a8b1f163c2f78590a16716ec294858ca163002c07450af8a6e1072856c40300da11342b690aba13e42840ae50a98d4e153480e4f9588163e52853c18d1d99429619f9088a14700dc0198e3882b7101421c815b2143421c45e509f8d7a15b421c509d8122426e47c8816a01f06dc80743678da201dc222436586ca0ea41b35099808e416a84bc06503f2056a84ac69b0dd5400e1169002a11308bc844509390e24246495882ca11f1604222508d802e004c0bb508ba06a0242844c6b500d60962439c873210f2484422433589320292198c33507420cc2842c63f087a1622841c6170c7219527dec0831f79420628f907f8c76196276fcedf0fe61fb45c24edf97021f9c5c14e81808e026c00e80da9cfb05fc73e819f1dbd05fe0ce81a91d0105ee0bf801f02f541f611a8051048d41ee25484fc8efb185c2e186548ef31df43368778a0f300940678f98a0ef195c24a86588a47186c2918658a0eb24dc442c927110902e628184fb017203ea839c281058541c6355824ea0df1524300506d8162035a32ec65d200941ae079802ea0d304140bc5067914a2442832c3f10801418e3fc890a848708b401e8293048541860828142a0bf02c407d505d8c7e180282dc0b101b51e4e3a6877a8f1f1e3c33a879292cf075c4b3860084cb08dc3698264a0b317942f484fa8cbb102c30b86190861082e321820a8cb719742f2865a91470e7445488a2912b24bc44a40f987ee03e282bc78d0f160d742c5505586b2162a0f9c1d503e5414e05880d8a0a3076c0ea80d8a09f286c50c8215145940ae031902aa09b0cec12c504b80c600dc8155049901e1fe63fc9047916e4102822c0210d01410e3609041880a10da81fc40500de10e281ec2eb077140ee02b813ea07308dc3678680900721d440188bf087540de12c90359f22203a819c08f10cb2194818c933102140be7c8890aa02f405c812808ea05b404c467502b880a10dc814c08f204f22dc812c931101d408e6c787991b2140862368453184d407e3b18cae91b724bc46d501d8816123c80dc04d085d40660fc8a548ea71a043e487530c01405e202822f10da22dc12c878508714056201841aa02724c445b5011845a090a807c0730139403604184fc8e9f1f243a7500b99e233843d28ce2a013100c344845f08352bd60cd853715e9401e25484dca00b18ec32a474f8e9e1802801c2fd0d16010412250018ee61f62070c105027d037606e801501c105961fa81649fff07441f2814d04013ff63b7876b0d013fee0eb820a9ff315cc404885a9fef18943ed41478f8e1f643ed874d0d421a020a0c141002e051a7fac23500961aa4191824c814b029400980a29fe701cc0514ff180ae10aa3fec0110ffa1fea265c0b50996036a424c92f10913fbe34e84289fdb1a2c1214feb846e3faa435c40d10d53fae1aa82629fd315442e74fe790d2047441ec80310793f962bf84449fc708dc36482609fc30d747e44fdf8da21d341ac879085e30bc41dc4fdd8c3e13827edc05702853f66082817c9fab102c7ea4fd7881608d402c802e9fab10c428a842e9fa724cc41b491b9262246a7e8cfcb12193f3e355805908593f3647c88b29f9724cc4324fc98e9a1e42435c58108f61112403c80710d502ee0ed80ba858b0b2416283b891d7248447548578c3212a428b84dc827304e442b4fc78da6098a106c10502ed04e649d88fa825b04e4096802e83e3188c0f840f98c86075c07c820c9f6f07547db4fc5846e1b541324fc3915e208649588209f6b07547da4917916220ee490883a912324ac48b480d901a22427e0c7c70fb53efe49988ac9f7b1b541314fbb922e24ac45748e1927623827dcc84d11f9202640488e49f5b07547d64fb78c4e3ed61e781f29f6722cc47c886890a7189c4294fb1911a24bc4274fad8c523eb27d7c8ad126624327d6c3dd03e53bb6334878c9dc33b843d887b31dbd3b8677087b51dd93eae7718eef0f7a3bca49cc80b12713ea606981f29f4f08e411d83b89f4b229c426c9351099259e086820a911724d44454411881e1044300496592ce25940174fa38e9a1de27d0c59b0a4e15027cfc2eb05070a0c1e983b89f3b14b43004f9b87aa04c47c44f9983e607bc1ea81429f2f0b9c1a1416583ae05941054f958d4e10ba7c9c8631f2324c443649018ff224043334889924e22227c7c105005d3e360eb820c9f1724ec42b485383aa03541ec81f29017202c42941f183aa04cc0f84f8983aa07c27c3c6f9076618027c2c4ab09f5) (ReplayFast.packedGroup 6 0x1a0c11b8fbd0dd60d5c2409016a2af198c32f915586720962895c40b00a644aa86cc54f0aa2436478f5153864a15443bd49239246454615b8726a29f0c7418883b8a1bb4374048514d89521402826c22f2099452e3778708a1c308bc39b8f350d760afc870825b066e1e328a4c3590f1d451e2b2878e8417082c82f514581fe05728a1c6c7081a1204847514185963f8a89fc6770cf200ba896c34b0771430686088bea25713642164fe5881a1b142408fe4a1cb435c21bcf35012b1ae482040879e62021c04a873d086d0a8e16382a3016e0a2221bcf390d063414799868d0d1e3cdc78f84370cea44ac2c2c40b091a15343bd8fef0eea0f5c7fb44378dd6123489540958b0a0254781826d1e221a0c32f86c50e7a1bac799868d0d1e3cdc78f874d091a11dc7978f27225a1e3204ac5850d0608dc36482630dd60cdc8728f39012a3c447f58eb5086e3c7c34790e98e7a3cca21bc48d08ee3cbc35e8f26812b02547978481086d439636482370b0a098c39e83571e663c44347843722723c7a86cc6931e6d42ee03190d8a02f444479746618ea20ee22c2c73d1e661a3c78f91390cbe3c9c03185850d921b147818f39217643bc80b458580c63ccc3478f1f0d1a3cdc34186610cbe161479790e91032229446090d91e721d3487250e9a172024a872c6610cbe206440b88a511f2230443a843921d215942b490e51e051616031840b21de12342a6808f085e3fbc40c8053114a230421c85650b96186427085f10cb1021e79880870b091af60ca86bd2249021e39e8086a2571e8479750e79266240c3334087810e439c797911122723c7c01c8f2f22563c0c030826d1e22428c4568933102242e4046512b8d8e08dc8958262a2731b1c23b9118a2570d5c8815123a0620232881d0f51e21439e04387078d8e10342408445212a15fc89c40879e4e018c79984371e22448c78190e70cea19a436186c51e6a1bbc895808722061c1c89ed0b91e5d440e0c18f39071e3b340cb8e8f064a1e5c79b47079e661b0c79a86ef0d8a3ce433486770cea1b041178405066e410c45c88bf126623e448a8903115a21d4333825b0e8e0adc79b913b1e3e107429791030eea0e143e682e305161c1a89dc7471e6e3414246854d22061dd47f7831f1fed44ae79c86c1045e018c202912b1e5e436445c88b7126624c4481880f0cce02343a38039006a3cdc78f8e8f226b155c192877aa257018c88bd0ef224d439e799912b1e5e42e488891231e061b04896822f00c61014873808d006a3a3c88b8439117224cc48190e10f19439e2028811103224cc4528903118243848738438a25b42e419b91251d6a0d64888512580c610142b48439116e22f44988921101e2114892512ba256060c896838f1d9a06340cb8eb51d1e0c940828f3702fa160c89b512da25644b489a869b22733cdc89bc7971e7144d68918f0300c644d44568933225d44d679987371e6a1bbc8918f03225644b479c86eb091a3c7c87786c1045e018c202841d0a5e44bc49989030cce1d1c8818f37064a44ce7479131832e3b32897c8b9208544b61ac90a71d6944ae87791231e0644a60319127a1ba0232870c7450cce1cdc870512380c6101411b86c91fd6098c75a833706ae3ce484f856d116e22f44988921101e21148918f2f032a4496046800502b9448e03190ef214e023221bcf2700c610141368f03046e1b2413090d705960adc79a8e6b0d7210dc45b88bb126224ac407882d01d6000c875808c8b0b3cc439e8584a24308bc030904d8d7e413204ac7a91e71024e04980010129447e1ab8262a237100c01c841ca22f15942b48eb5221b06c47ec50ed881643b287bc74d21ed441e360902aa1e31e8c79c50e58f220d7475a45859e623ccc87290f11e5e44347818061220e3c442c28811126622b488b911b08ee3c7c2018039083a106c85a8537214614bc2608f371d1e3ce471c8325067e013c75a81b120c1446e363911b223b3ce43cd90951e6d446e8518f1f22331a7437551098f5a3cda851c40322111616363840d1a0a340c049808f032a067c018803921463ad47478f1f08ee1a74217842d088a14a42a984cd0b0a180288bc061045e205c47c887504b2445635d91138e6e3cd2884c039083a42d429b91091e6e0c94747510d9e6643c479786c7046e4434788826306ae44463d08f38a21f213442c510da20e3cca818d0311159442e01c90b4a21300e420e90b50a5e3cdc34d8792a20f43c487ac7bb1e5d43c6363840d090211142c0857f1d6a3ce402f90f11032205c45288f9124a21d487a8f03045e1afc19f8258a1eb1b1c2068481088a15fc87a8f38a20b07e476651038e8a1d1c79b869b0ef543d611b8261056e1cb479a86ef0d6e1c9a872cf311e4e4394798806321de023c40b88f910ea43d419b90ff1e06440c35c90d71e69440e79890ef205543b602b90eca1ef1dec297854d21ed43fe11786c104b143d603190ef011e206445288c121ea43fa880c6c91fd543fe8218f02a1fb1e443a690fb8f5e3cda87cc52f0a9e43de20e8f1ea1eb1b24879c23704c543be0188039006a43ba878c093011e061c018803921df3a3c78f854f08161a74876c48d085d40de1178193067240dc04950eb83463b32872cf2700c63cbc3dd8f1121ca3c0c11b86c91fd6098c75a8357032a3ce4049902721b1)) (q (ReplayFast.packedGroup 6 0x3cbc89c8f1f2222100c39e8f330d1e428c45988ad126623e4437890721c1193636384810dd642543368f37226e0b4e2bf878a844b020403b80831bd6016c7818f111d6a44540b4c26d206d057e043805b1e623c9c202822502d201cc03a80711d6a3c0c73586c105a60cd47978569087222f449088451d9a07e40c8815b02be03fc19b87911d1d0bbe07f818b0a6e010c09142d3a20a42fa0b4cf31010e37ac326913d1e62021c1128deb05a63c0c793816905de193403c805b1d9a065c74790c71e6e1af489b85830f1d1af619b86c1045e432c73582bf22251936177816905a63c0c6f5822500b6193435e88b71262203c7978deb011a00d474791111e5e0d643c8c38f064a442235ecf27012a444a326d1171e4d0bbe6f58eb5214e0b4c75a8f03044a016c1778f270d8210147978569087222dc49888e9101e37ac892808d067e00d479c8e8f0c9a3b32177cdeb21de0b4c7938f0300b6449a0e2c74d0f1505a60c18f2705a63c0c3608deb044a101402d81c5037205a40d88f2f1d1e00d40468819114a230421c916b221107160c18f2705a63c0c3608deb044a101402d8eb505de3cbc2b48439116e24c44748ecd038a4444326cf2f0c9a16d43d6852f1e6e1a6c192879285df060c88b42d39bd6089402d802100fe211c03f8eb50f223cbc03d8e6b044a1b24793805b004215a40ca8d051a060bbc86480031d1e1af41c7839104be0c4418e83ef056e0ee41698f35124743c404a46bd866e0d5c35e8f388f2301fc75a90a7044a43bc03f8eb50d923c9c02d802105df10146828d03011a206445288c1213e025479c8f3506ae0e3c1c8825f07960fbc16983b906220bbc74787910aca4322423cf271d6a37ac4238f2f0306248a864c0352163437c0464847830643bc04690df0aca15b479c83570f1d089679382251e2243d419a807500e601c4735805b1e2243d40c18f031e223ad419c81bd1d9a3a3c0fc873701fe056479a88472192025243dc569216120fe4528846844b3c9c6f5883f22063c4402d822500fe3c0c87790eb04da4372112d0ef1e22016c75a887b044a3c0a43dc19322d108967888eb5032643bc202805b0026007c03d8e6b1d9a07e40468811102621ec499892b115a217c86c813f03ba0fe411250d9a1b243e243dc6c9080a016c40888191266229445688c1213e3ce443d848d1e3e437c2b2916d0a5e1074874c65f2081437e40c88a5118210d6202843490f71b2484a887a907f3c9c02d883f00fe3c0c7888deb04da060c86f50b1880a43a241fcf27107e0722491c5690d92101439e87371e663cd435c86ef224a10e419b88bf04be23e4491483f80b63c446f58eb522c23c0c03d8e6b0d92060c01090ef011a203c4988829107e3b340fc916f00f639ac02d8337216205628b7c25f056e03ba8b6ce8f22da3cdc349853b083945b634d874d0ef61dd43c882eb07ae0caa874c26d21d145a61368091206a43928b0c26d0d8240da874c6c121d2439619c90fe95cb06f4383c0490139028e0378ae521fd021e0438deb1e621c1c05150db846e3ef285ed09301d51c1e363840d090a111438391430b0e447479750ab835e0282383c6c7090a3ad4855909522723c7c85e80a10092011c74787071e5e062c8b450bd9e3e3cdc0e081bb1e5e157c29a8aa8a1573c4436384850dd61a6c79b90ab0f6a3cba855cf371e223f948b045638092026a2afc55f0bce158a572d0db10ed2b7e0fc8e6a90f73a3c7888f3706620c0457140a3810e37ac79880a303062b7c24c8f2f0136012443d8e8e95bf060c052487b83363b3208fc63d0cb1040674781851d99028e79880871bd6439479380a3093212447978f1f020206d404d801700923a3c29b8a29023e28ac294855b0c42185c51787ef1459047e2b28567217a05f2080cf2f010e37ac79384051d6a01b42b48101045e1b0421c88b9126622b43fd883710f6026c0188049008e3a3c71c80ff0a6e004408f80bf083121ee2b4840500da10e445b893111d222e44998837037642fc7478ecd01fe010c29b811f042a16d2080cf271e5e3ad42b4806d1e62021c6f584051e06040411b86c904c606ec19b83571d1e3ce407f90aa861700fc07f853703be047a080cf271e5e3ad42b4806d1e62021c1b584051e0608dc3648263066e0d5c79c858f213e2b7c45e827d0f36248443d8f37108a249c0ae888f020203fc1858e8f064a2b928b5c5650ace3ce43628fc88147340c04f80a3009a012402381c11e3e3a3c71c8f2f1d9a14dc0ef8aa922ce28fa8b4ce8f1c72340c766916903be3cbc567853703de188c57551699d1e38e46818ecd03be2b3c0f786230c3a17528afc40b085d43a68608438a1cb3c44872868322be43a2878c0eb212222ea874cf110dd61b1487850e59e2243948748eb4a2cf188c0f750e9a2be028c0db90f4a1cb459c71c8f111e4e101403690e51e061b0419c9169093212447978f1f0ad200fc21c88b9126622b420d84c121d145a6788809f14ce2a64024837d07022a3454f82eb07960caa872cf2700da459c71c8f1122be457478f803f0d92101437586991e66130420d88ab126222dc872512f915a24cc037912ea2cf458c24c9102a2cb1eec7885163808e027a8b0c79d1e71457e24c90f4a2bb1b2488cc4912231456e021853701fe10740ae88ab22b324c441f50178d8e) (ReplayFast.packedGroup 6 0x17366f58f27006a061c2e685851e7117360438deb030e116c2b690c88b0b021c6f5845b04b209c4781823704f23c441ab86d304be10dc217c8b71262203c046427f846e22ca12ccdeb010e1ac4223846708b611bc78f8f271e5e102c12c805b00c2017c7818eb50daa423a12ccdeb010e1ac42338f1f081611bc797845b1e4e111c6828d0321d609640df854f00ae3fc4217866d0cd21a9c79b827f0afe231213fcf9d0b9909668758deb010e1ac42338f1f081611bc797845b1e4e111c12c81b90b02020422286d11e7223a432642599bd63a3c01a80870d6211bc797845b1e4e3ad407f818704b215942bf8f39102e05744228921102a022a12ccdeb0d62021c2338f1f08b63c9c22386db04fe102c368844500fa020c7358f0304b221b4498880f01150966117825904ae0cdc15f85851e6943ae35884471bd6021c2338f1f08b63c9c2378f2f21d63c4287ac8fd11b324d446c50eb8816021c3d987a71e6e3ce4868857f0da21112857c4030d1242ba7d2cfa507f51ac6358906fa1de3cba812c40521d53f2636983571f9114b63a78601021a14b2488c55320dd230e16590fa902f0cdc19f90db1e051ac604386b1204a230a358c8c31bd643e480b808721861ac446189111d6a020487c8deb06b243d488a46b19186244475a808121f237ac0438811102e1ac449988f91e0622b443a822f0d6a096419b910d1d1e00d413f8081221a3a3c04386d10f263f2423a8f371e3e1a1c852c53b083b100c20e49119bd6244485391149223230c0438819102e229447c891110ea1ac478186b5214a422479c83370da23f2479b86870dc91ac640c88a5122243e4461840d010e08dc04186d5088a3ef423a83571e3e3ce434486b10dc944560498deaa22708bc12c5103845e1ad48aa48c3810e440c46191098b06430a461c0871186430a151c6f5054544167f5825d0d9e0b2c27f510384fe230c8a490f8a1eb443489950e3845e025415f90e291873c9c75a8deb214e43d487c8deb00c6021c0488039006a3c7c74788c32199161604386cb0b0943ee16684fea0931acc82450f990fe3c4221bc2cd086d43d66f5806310322294460808721e31acc82050ef8f6e021a798c2371e6143b601a819f012143ae2b484389f3b1864222801f095218ec7ce501780c2405c11b8f02a1c308dc1ae8fbca0cf15bc472c5e311ca24bc47850258afe430a80bc06100be3c0c75a8f3186aa3ef24a6c04f005d247e3d38f3892071abc37248c58f323ce2461c74d0d4e44d2459c6d3223d21fe3dc808690534094414487d81221e4640c90670dc919363cc8f368b0b3f248664471a062024213fcf3904fb1e7c043cf310b0a021c22386c7212a231413e80870c9a1e442c2836b0866165423888c311fe21f413f427d9e62021c22385850d8e1e446f58077212a3cdc13e8eb50f26450c79c879b1e5d09f67988087088e161436390951e6e22cc13e806b1e62021c22385850d8e1e446f586eb0d323ccc89c8f1f080619b434190951e6e01dc43f8fe521c1231679b88b38f5a3cba383c1bb0e0d1e4613e822f1e6216143638087088e425489c86eb1e6e3c7c341866d0d321cdc20184651e663cd479786bb0dde0b4c79c87470fbe1e4243fc27d045e3cc42c286c70e6e3cd416986bb0dde3ce412c874710ee199c4528908908702048a144f789ee18023c9c40d0102161c222427d8b0a3cc43638087088e3c0c041864d046e098c1ab84330f2622cc1b5827d10fe22a4462911d08e11e4e4598087011216140418f310d8e19347f58eb500be111c84a8f37046e098c1ab8f390e8e0cdc13082b7081a11142b291390dd63c7c39686830d32100c79a8f330d6e1bbc393891d123e24cc495890310861e4a459c58501063cc4363864d010e111c84a8f37046e098c1ab8f390e8e098415b91390dd6405c78f872d0d32100c79a8f330d6e1bbc393891d1266240c4a686669007002c07547938cce003c0ae45858f26016c79384051e6216146f5807300ea01c475a8f031cd608bc36088b30d861b1479a8f39057e15b419f88029167021c79885851bd622cc79391191e3e112c797833583820cd2870c33f1e7143660fc80ee91671e4c2c28deb00e63ad403a8f031e220ce479387930b0a37ac03a8f030d8208bc0388e6b00b63cc439b873d1e6a3ccc15f86ef1166096a2c2cf27010e113c78f84591e5e161486c49159266245286cc7931e4e021c2278f1f088e116479790d11e6e1ebc78848039006096a865c73709fd140e254860089ff13fc2f88502a17f07dc0bc47939e4e101404384471e62193485f8f2f08b2112c3c98deb1e3e3c0c026911900de1b0405086c5030606d40dd8f391d6a3a3c2b380ff067e05744228921117a10ea85fc087088e161478f844f21a637aa851c0eb206f24c441445859e62021c22387371e6a1cf479986ef0d721014682840b0d3a1bac33a86c90d8a16147818f391e6e08bc3ef913b0d1a1e4633389050e4a24ac48f464d9e22021c2238f310c9a1b143c848e98a9a1742459c72710ee229449246bd8d3a1af244cc4470dd5029e05380ea908f002c0ac4793810e3cc422c844b1bd6457478f4791a12a43ea326c64d1e711af62a790ec8c9b1e8c7884225927622641ce415f908a248440a40879e62021c0af822500fa39ac03b8deb01063c0c363805b0c9a))) (q (q (ReplayFast.packedGroup 6 0x22aa13ec15f010e0c4c13e8f2e8b0f06d47f943138626021c3de87a50f623c4479c8f370b0e3f7a189c3131e22057c75a80870ff601b43268f2691d301d411b82cb04c121162f485008ff700ac0af83131e22021c326c64d0ff63cba326d16506271934797831302be193479781c11d6a01b47938483014919360af864d04c64442326ceb51e061934422906e906f178c1ce883711e921fe23190ae908b01ac0af802b0906434a326c0871e22193475a8f031e22021c035802b02be1fee080891e8fb702a4075435d808642ba189c15f0056021c13ed0c30203120c206857f06cd00ae0af80871e4e00ac22b844d06263cba015c0870ff600ac7888845020100ae080802b010e3c9c359838306f209f4781901b21fd09f604387bd06ba3cba080c02b1d6a04048778f2f0056060c43f8f1104fa3ce404387ab0fb6154479b47db810e34143d58f370e9a0c948a983931f46050435083ff0c521f6a462c87f1e22098c86148c38bca22de2f484fc91671a8c89548ad8c7a174a43bc3f31f3d20de47f88a0905b0bd40a1402b810e00ac3fdc7b71e5d098e03a827e8057098c043887f1e2209f479c802b219900b645288768057057c0de80490aa20c943a690c502823e8c8a9802d00560f7431486690cd6051a1aec7a71e721b4c2c1835d21f9179e13791028adb179c2c4441b83f20d4e05480e8869b0d241dc431f917624ac41680e884c7021c3db8f2702be021c7978263089a0c4e86a8f1e858f12a42704263a1f23cbc1318f031d1e021c79388b31d6a433407f815f0382021c3598d051a0615b41a68337067e094c1c783911e720c7c18983fd07723b341a9815b03f239ac1638a1e86a70cdc8a3434d82be42a478f80ff0382021c8568f3914460d341a9822f083516160fb90412142056220dc08702be42a478f80ff215a3ce4021868903821acc2028585208222e449988ad083643dc45b86a11e65161604380ff00861a24359840502be341468182f5208222e449988ad0ff620dc20d8011023a12bc05f8584916f057c6828d03095e13042c2c5851c7115b60af90a91e3e021c34486b30ada1b92459cf2f108b021c459815f0382021c884884491670d64861484582be01cc0be80170135205e81786e48adb211404342d1809a123c8074263a1f2021c0af807504fe3ce440b815f21f201d479380870382098c223844d0142013478f426382be43e40e0807504fe3ce411b8e8f010e3c9c3598d051a061e6479b90a91e3e098c75a80ff0ada056c856833704ba0e3c1c883cb06260fbc1dc8ecd05a22b7a131c08702be01d413f8f390f323cdc0e082371a0a340c1aa825d04c60e3c1c886cf07960c4c1f783b905a213fa422c6b320c519363de8f2e8b0b0a847404437846e0d747e343118ffa22e212cc33d2159057e0438deb04b209e4788815f00c6405c793415f84b237ac04382791e2209c47818311010609fc79c88171bd6021c12c82791e2209c478183111e623ad485380871bd609641388f030622020c36a82791e22340c68286b107fe057c18e81bf0725057e0438deb04b209c478182370622020c36a8261059639ac16682b704f23c447de8349066e3cc475a840d1a063a3c07f815f088e119c2228f1f0aca15ec2bb815d0a02043c42284ad124200bc417805301d602a471c415f9bd6021c12c82791e2209c478183111e623ad411b80830daa09841658e6b1f7a0cdc76680ff006a07e40ac815f01190c466f584371e5e42e421b80871e4e1acc2028deb08b60c442b28439117624ac41688b71262203c12c82711e0609e4788858500fe01ec2c78e6b011a21b400185cd856e03aa2c2c0871bd609641388f03046e09e4788827f0b1e0d5488244378b9a3a3c0438f270d6610146f5845b0622159421c88bb125620b412c82711e0608dc13c8f11037e10dc75a835500fe083412e81f7056e0b2c0778e6a886f37ac85380871e4e1acc2028deb08b60c442b28439117a248442288b71262203c12c82711e06161403d8e6b011a001421b4585810e3c9c35984051bd6116c1888565087222f44908845117624ac416825904e23c0c11b8585000600140ae833704ba0adc16580eb1cd517366f580352262161679380870d6610146f5845b062215942178438886f425c7664311810e37ac793845b04b209c4781823704f23c44188835500fe443412e8e8f086e00d445b88bb126224ac407882d0b0a060c0464585810e37ac12c82711e0601fc11b82791e220d5412e82cb1cd60adc0bd81f701dd0c460438deb1e4e116c359840504b209c47818eb50c9a01ec73583111e5e06542b48439116e3b3449881f9101e056c002808c862337ac75a90a7010e3ad42e68e8f1bd6096413c8f110c9a06fc8638f37003e09c47818d051a0616142a78fdb06220c7416288c510db08dc1ab86d304bd16166f5808704b209e47888eb50b9a3a3c0df8f2708b61b6478f849f00722bb42c2856d1e71193675a80871bd609641388f0304f23c4413f8f390c9a205e3d28f2e8c9b37ac853864c8db712a427d46b1846e098c1308349058919366f5808704b209e478885cd1d1e06fc793840508b609c4781827f1e72427c45e8921108a15b411b86d91a062654576849f0a9e015c326826104ba19a419b843102ba03f4017813f0c4e41e2326c0871bd6096413888c31e05) (ReplayFast.packedGroup 6 0x2c4e03b8e8e850f1b0c27f4133850e01dc09984ff0d864462143c1331d1e013434e915f085a187c27f872f058d04ce2cb802b026601dc03a9063050e3f12099c02b02662bf67379003038242a473287b31ce504ce2cb802b02663f1479b828695f733fc68086008b3f3ae42298eb2850f3b340e0906f037a060c143840508a601a475c8e3d1e0e3a4c19c80ff03f202a401d822f02b200468438010826701342cb802b088a0d9c75a90710cea19a48af842d0c3e12a428084e10bde190c31d813303821c1c8008ed51c72157449390c5202e07e42cf833f1e9211a47a1459f964e2bec59481df0b3e38ea493c3870e2e1dda099c365026606f48548e390662249c57e8b131d5e3b1c7198e891e363bf40ef833f15f52c4e1bb8b2295fb2c5458e8b1316321e24861492786ca420c85d902f218e2d6457e8b5516ae1e0410a8ed882670d948008ff7038e40bc09981350aae249c58a8b2386fa2c8a493c927218f09bc540ceb903f23b42493cafd16ae085449343a38c860822143cecd1e5641bc85487b31e5902ee01780bb07460a1c5408f0aa18b3adc2348eb8950307cc5404f0b86ca296c5288a610f123c6c8178f0aa1870dc478d4ed59d2611a47484a8186ca420c85d902f15022a6c51d82bf042a3b5285dcead03f23b12841ceaf03f23b1a817c33906763afa49dc4bd202922b687490148b2f40bc456807312763a3c8418049008e01342cb48ad80e624ec7479083009a005c0158f2f036e05e40be83f5115a3e3285cce690892399a857c7f7115524ee49d902f80e6420c00b8f029fd70c4c074493b927600ac8418017009a011c85780490b2f06dc55588c31f8e22dc0f7855b155a28fc55485971c763b3c0ef8e909277420c00b80731e0601cc8388eb50f2600ac8418017009a42bc0da81b712763ce47fb902f1fd542be03990931fde1e4c75a8f03127706d40db8f1312763cea853ce31097a3bfa850cfaf20f1427e78684bd1c653fbe7f78f2b08be3c7284bce3d08be38d2849c46908ba3c8a847d0790d12010c4868fbf0839420e039809ea0f31a2437250718d9a1112837cf1508a63c3a831ce6f08a639a282bc5010bd21962826ce6f08be399a821cf0708be3bfa817c64b1559406e7688ecf0f4a3b6280bced108d23b3a801ce6d08d239ba800cf0508d23c1a7fbcf131e361e9478a4ff3a182340a7f8c4bd20113fbe22984491e453fb601d87fc9fd73b3c7efc7bd1da13f3e0828f028eaf1d5c3404fc78bde17dc27e4fc59da2114c7654fbd820a41a40be83f51f5718f47c64fa9a2be1a9c7394fa38c3a07ba7cfc0eb2126095a766cecd1e52114c79d472d8e5a09827cec8c1005a095a7ccca2311763e1e46985109e73401431d88449e6f13fc79ac2cd1e671b3c1304f2f9e5e3ca42248f209e5f11742288f1c92773c14137893a9e4f18ec83d4f1f823a3c4641d8010927739b479d8f051e86019c49d904c9e0705e40be83f51dc3190c7c6493b8d6a019c43a88bf12763ca422990409d9b11a42288f2a9d6b1b542224e8f8d8e1112735c0e50ff922de802863b116d24ee3c989358f4e3d0a499c18b22b514b6208852c92631b4c82b415b80da056a439c6b510e524be0ea8f9892571ae4871430b83360c2a43dc06f10f524a63e58f86924f3b847d540878816021a490c07b013d2426023809a920f01c404d4905837e431247cc06b22ad23de202909e91e701bc87248f1845a3fb20bfc1a302fd22a63e3900083c7073c0f1420383a2080a452c6271f511f463e087d0848308b41204245845a09120f2c1cf03c9079e0e781e683c3073c0f044178806105a20cc4030831107e201841e84030744100425b845e096a12ac22f04a910e6202843884af08bc12b47e18f861f8221dc40508750d76231835c820722a408148979152225a42ec8a910b921564548854900b22944024831914a20c2413c8a5104d20664528818917f23e445f482591f22092057c927015d233649388cc911b24bc4464879925e21e244dc9351135200649a8800919324d4464489d92762272430c92110c1234e49588d290bf24ac42f481f9266207a3fbc9310fed1d2e494874a8ccf242433348ef920e199a476c9050ccd178e47b85e2914323c42f1489f91e6178a44ec8ed0bc5226e47785e2873b22841ce4833913a0e7240dc89f0739200644d839c820720cc08140af903602ba008c80100211ffe3ff80108fef1fdc0084805900a004271cc1d522cd025603480949bd706fc8634d058b6e420a681c06f21fd0d9e206836695db116485d4adf846a41c2121c6910485288e0379042943f1f1c7fb499584ea400a48fc40b1fe123fe2058fee91eb01fc7f5486b810221aa087c1d9021d1d5e3e48756851308e41444261846e098212fc23704bd07b60ea81ec83df07540f741f583aa07d2127c235049d093611a824c849308d4124424b846a092a12ec23704b910ae205842a8863102c21846f98f961be23ecc7c70fb11f5e3e387d68fab1f1c3ea4445881a1112179c23b05e5091e11a82468413075c104420f83ae083a103c1d7040d1f763e387dc885b102c2164429881610a221bc07f086d1e4e3688792918b01fc88042a384720a8a3fdc07b228119360418fc484fb102c7e7415f80d201bc731408789a610b2015c08704fa3c9c015806f1e0623140af4313a06e)) (q (ReplayFast.packedGroup 6 0x3c2e3258ec49dab44bc5964ecda026288a73ac6b31c434104809890b20f1340620c84bb0e663d125f6d0cf16592cf67948f051c76019c0548a23014622ec19b909102f607dc0744b2d807e3fc2591c69308392c760a984389613153c8af40bb8176029257ec6450a211ffe3ff80ea907f013434e842c831f063c0fc88318746286a2cfc6b50d823caa2cbc075014107be36286ea826720c446a40bb8b3e20fc0f78597026602ec02383131cba398c73481c11cca24d48658e6e907f167c0f781330176165c8658047062620fa555c20707ea0fdc12e483f837a070441f8331163924d619c826f014520fe75288c30746295441f907f155920fe10a821b147e2a7c415c3cf1f111cb61f882068b3f07bc2cf8e690b2e3974736856902662fb22e5c64b1f31167e0f781330b2e2aac0154331a10642ec19c833086cf0fd41034331a1062a0485d826f0d6a019c8898875117e288c75981f91d9507be05d807722c504ce015859703de04cc0de81c106623fbc27f86c306ce01d43964367805607bc2cb8133037a0704198802b1fde0e8c7e388c3200642e41b381f90b3e158483f85ca8b3f096478543679d921124765433180ee0d9c7478eb506ca413473a90430746218422f8a811e2a0c7e19c8a5083df00ac0f7831f2196418a18fc0771d1e2bf2189c075013d096636281c483df07bc12c81bd0056432c766425984b207bc865425984b207bc2cb802b1f8a167c0fc80bb008e0c4c215907b0c76172a189c5c50b2e0e8c0158fc504cb193c52e425983de02ec023802b1d9a1a748af842d0c3e13fc7e386c3212a15720f7c0bb1166011c2cb802b00ee0d9c7478eb520e211141d186ad0cd210b426685010c7607bc0de81bb202e43140fc8f0a83df060c0f781c121520cc47859083150207e480d41ef9daa405c862900101fe07e40f78f3b1e92192c2b58b3c83df01942348f3d1e863cfc377833f057e1c9c0ac883f124902ee0c18597005602ec18981bd038220ac49a82591c2a399c72c8e5f097a077c46181ef200e2c2212cc59701760c4c0de81c10056060c4158935219600ac2cb80bb062606f40c181c1105624d45918065063e2cb471e8e371c36388c71986b301fe07e4820825910e622ec45e8e411c624244843807501de056415b833704c92cb601580bb0626165c0c181bd038220ac49a8b23063e12f44619007154d0c7e0328e351e463b2478e80a90d6607e418f9040964738847598eb1164602a401f84bd00d2031c40e8821202622bc456493580ee0d9c7478eb506ca0e8c49a8e5d1cca106c731493586ca0cc403288611a022cb459281551e1a24d471e4f0d880602a401f89ba9a03420c20d90ba937703a44dd87fe90c33c3477f482b9056413458990b890573fdc80180651a02112471a8e8b1d9202a401d81df03f203a4415882f103e21840638509044d34060328f1d1c6e3b2c680803f097a02a40fc80c7103a40dc07450039d6611247584ff780ee3a3c75a9097208602a411780671cea3c34201845f007e3a4c54080ff01d21ffe84887fe9e1b019c7458f231d923c3407f81f910e539d675c845f1d610c4e05d8597005604cc1898e151cce39747368e751cd201b42b48ff71cde00ac09990029fef00fc3598ff11fbf433c21c4e7580ee3a3c73a8e6e96af14dc5f1431396ae0c4a3fcc03f1fe21acc3fc4fc380ea3cd27d4ce211d723acc75886b300d200fc3fc8ff0862700ac18980bb0266165c555c8b715553cbe01f8ff10a1a3afe46988ae862700ac05d81330b2e01dc1b38eb520e20c4a49ace330f4e390220dc33915310cc675c8eaf0f4e3afa189c02b1e720e8c18981bb06ca3fdc198841b126a3cea20dcf2f1fbd0cc67528eb71d7e3ab4325833b17850c4e19880651f523c8479d8e3b1d9e106c01f83131fe13ea60328f2f1da239ec7648e231d8a0d7407f803b080602a411790ae9e5f07e43258b2e8663388475b8eb91cf22c8c75880a906ba00ec25e8fc3018d04ce79780771d1e424c790845f1e7502ee0268133017638547d481bd038242a472c8e5f1cca39cc19881df06022c1471c81ef0c4e10aa7d4c597017604cc0158e6d1f5239bc801ce6d0b2e39745898e690ad22fb60158e5f0c9622dc5f64fa99cba01340c18e751cd201b42b486b3087222f44758fa90c96397a7d4c5b50f6214bc7d44e7586ce1e9473a40bb81762d5e58990ca817704cc2cb80bb16ae01340de81c12152230c0f783a32006171431d907b0855406e3d98ed6a0070cc45468a3f155a295484182151cf60c0476b4b239c422c8c7524b57817622dc5ab4f958c7a0822680ce371d96077c7464b57805604cc2cb8aaa9647077c73c441b9c76106c75b4b1980ce08bc73d8e231d4a03fc01d80a90ff92aae5558aad16322c761d18a5496332c5458c81f90c963ada58ccecf0ad23a9258acf290c963b2a493ced10f7a3b1a33ccf131e7609bc78241298aae3e5205dc133009a165c03b83671d6a41c42228669085a12a428086430176070409440bb8b2e04cc03b83671d6a41c422286750cf219a4026842d0952457c30f84e10a0217bc321863b017504a61b28f0b15562a6455881570f123afa05dc04d22be10b430f80bb0e0e15744938129165e2c945998b2d0f1216847a1412982523adc3db8eb8825307e480d40bb809a102c0e381290175) (ReplayFast.packedGroup 6 0xac05d8f3502be05e427f80bb001601d479a8595090a1b5413080f91e72297454081b5202d05e62ca8b150c961214768415f805602ec00580751e6a057c032817900021b642ca84471e7214445618a6d11a23efc2cd90070dc210720bcc6d90c963a940da892682bf00ac00580751e6a057c27f80bb001601d479a859504a2111c042802b0daa098415b8f390a2229b446782df05ba40dc5508a7b01d60ef405580a9052a220c43c87bd04f5057e36c864b124e1e941318ed881df00ac58a80ef1f7a41a407c8ae081df3c747948ecb00562c5474688b701de2bd2051c3f11dc1002e0058e630176111c015815f1cda1264241848f1cde39a473381791c36063c34480a31445063e25784bb1d020abc7384179836e070472e89351cc9057e0058e5f1cc602ec01585950c9604cc734815f0f7639940bc818f1cba15a40c8865b15ed063e72f864b088e01cc4848e150f6e39bc2488e67097a400a0bcc6c1088e060c04c81b50376397472c8569087222ec45e88d311d616d429785370a72399c73986a7086212bc2854133817612143db8e6e81df230c7e3855a8017002c05d8485219503961d188b714b9028e45d88d311723efc20b850b0a5e19142e7400b8176111c015813301ca063c034800b01463c1c78290bb0d66123c8208eff117222ec7f58fbf212238c40748003201212bc25d8e81055e3c22051c069005602ec2238a23117222ec7df909111a60cc424780a31e462a0407780e9057e000c7a38d010e6614bc7a285cf0976191480140a38176111c0158a2311723efc219806911764244469848f04ca1a2420280a30b3e05e43be8049013637ac3fc81f90cf11fe63d58ed68efb3efc015877d03f203a44188003030a13fc804873309763a523becfbf163239ec0219009095e12ec75d41799f52011c484801f02f2010c73c89050f563af20bcc1790b9712ec804459f944622ec84888b91f7e01a484180ef01d20afc0018f1920121ccc25d8f16814709bc0518379143909961328ec88663111c0158ecf04cb193c288400b80d2111c0c1800b1e0e3c1475690bb0d6606f40e090411d0e3bf41d188bd01fe292c843837702b1002e0c180690866111c3608a23117622f446090132122421c016890b0016123c0de81c10b3e099475c8a811d263c5407f833902b109962e585e706623a2407780ff04c9172e757826f20f1167e4308eb08017060c7678eb703f203a4077800b04cb05641298f3c831f039409980bb0056172c46a806704ca167c2418f2b1d663b2c0fc802b1fd638dc0238909031e20c400f8f0f030a3a3448287ab1e59167e79d8ecf1e523adc0fc807712123fac71d426581ca02ec223806704ca120c0de81c11e563b2c7598e8d06623c3c07f887284cb04cc072802b1d9e3adc0fc83a30cb609921a9cebf0a1d039609980bb088e00ac039859f12121df4034835301ca3c1c3fc8e3081cb02ec2198413093601a4015840500e62424223822f0d82288c45c88bb11823efc84888d3005a3fdc07286890cf303a4001841d0a5e2bf42e7435386a63c142478efe86a701a4219840500e62424223822f0d82288c45c88bb118242440168ff70cf2123c71a80e506a519e659e8e910cf11df63be88d59e02120c782477d8b96167c039822f00ce1df42418fed1e551df6033822f1e76235471d45cb8b96120c78645cb9e5211e4790459f836e06d479d87b91e2504ce05d8447005616542cf90070826126c03b85cb0efa2b5401580bb0b2a104c24d80771212111c03387b702651df605d87b715021df40dd901694b33ce452e477d80563b443258e930a6e0e8c52e877d14b1207630b8a6a8b9702ec2ca859f200e104c24d8077088e00ac2e5881d15ab3c2c783481d80ce08bc48487b71039172e05d859f200e111c01581b5035e249c32590170f7a3a241ae8f87115d167e797859f0b963b1475690bb0ad206441d18ad48b9702ec2238a231176234c7cc459f8b3e3ab485d90008b3f02ec0c1802b088e167c0dd85cb124d167e219859f0f6e40b27ccc02b1f321442816ceb915023a4c2b480ff02b53e66324802a9e5f3e6479787b71e0d3cbe01580731212101405d8447144622e445d909111a63cbc80dc64b0a213e6601580bb088e06d4493864b1f323c1c3de8efca02f1eec78a5007a00e1edc7915007817611e43db8f2aa007288c816850ca00315a41d18a5a9da714dc20c4ebb9da63a2e1578e809c373b5470a41799d623aec80482af095e3a02072cfbf00ce08bc0fb817902f641a407e833704b603943fe8e8b1c6a010c70d4e8b965a00ec7454feb81523fac5964fed91aa38da748c073036a242471d80a901d207dc0bc906901fa3fb47484ff780e6242471e80a901d207dc0bc906901fa3a4c7f6c03b10092b5e2ca8ecb1d6607e40c883a3116e2b5a797c067045e388c05480e903ee05e483480fd1fda39ea785c9091e163bfc71890a71e5d0d2e1a5817c9f8b01ac2f341339c7a2a0476880a9097a192c07481330a193d261928558903b207471e48d5880602a4596803f1e9222aa413c50d018e209c46a481d897a00fc05484031f8a3d242978537103a3a4c063804903ba03827e2c403015212f47a48fc49fe338cc84f8f2e9fdf0fbc2004fc5915610627a4d0370fee03a407e90be9e7b0e8c525477d8c761df2786c48f1e39)))) (q (q (q (ReplayFast.packedGroup 6 0x27a185c64b02b239dc28381f90292165402480e51ee601dc0ac809f08f21bd47ab8fc315562962072c64b0a0e07e40a48595086603920acc07106163dbc0268921013e026c7bf848f1efa05644568ea082b301c41858f6f12423dfc0ac8e57009a027c23c8f7309163de42478f7d06b63b0c2c785691dee044432581df15863e8c521435b822201c420d830b1ede24847bf81591cae013404f848b1ef2123c7be809b036a3d7477b88cf0c96077c7a586ab04960a9c0f6865d14890c2e038882d088e0d6c7ae89271eae2ad404d81bb038206d477b8ea11efa3b0c46a88b911d622c441d830b1cae05647bf84851ee61b041de48eb86b63d740388ab5013606ec75081c11efa14dc021882d088e0d7420e8f7f0d2e23ac7a548d586b63d740388ab5013606d476181c11efa06ec7508ef7105a111c7df8fd311aa0c2c72b4ab5924e3d5c4168447083600c402580491e963a8434b826b1efe12642428f7d1ee614dc897841c924f0d6c7ae882d088e01c43fd88e905963dfc36a825d0d123dcc19b8355069e3b0c493809b002a03ec540c6431ff5249e0368403037607047508f7d0ad224ca1adc82d088e106c0388dc11b7a233c7a5804b11d63dfc0ac892704de395c7ab88e9059619a436a825d049609347b982eb054e0a7c1dc835b1d8601b428e904117da3de2475c0710096026c41684470826126424284970d3e3df47b98f790496093415482f51cae137c25e88eb1d4206bc761858f0ad22ad2475c03f030614dc2cf88eb116120b620d8071014a027c018804b0092011c7a58ea11cae1a5c41688611eba233e13a82671efe1fec7ab48618382161c7be8ec31dee14dc1858917083920b6038841b013e012c7a580a510c23dfc3fd8f5704ce3d740e08f7d08ba112c416486184ea118c7ae81c11ef920b64678f78883701c4416841b1ede0134247809e883720b420d8031009601240238f4b1d42395c34b8867088e120c24c84951ee63dfc7bc86b310c1219e05290d3030606dc7ae8ef71d860bf40ef80ff1fce091241ec83b10cd20b60388f7d105a3a8443c8f7f0ff63d5c4908f6f008614dc20d804b008e3d2c72b8697150202940c1883d1eba0bf4122886711d720ec4758124907b1a5c29b8043080608bc2c38ec31dee03fc035830b106a20f441d87f710d222c480880c1083d2a062238485083a44bc7b9441b80e2027c223841a92430134248809e90f31edc7be482d80e2012404f809b088e06ec20d8f5d1ede12443de8f7e883701c4483841b1efe1fec7ab809f090a125c24c8f731efa20b476688ab11aa3a840d78ec30b1e15a443c836b06ca0ce45aa48d5808614dc20c841d095e1a5c84c82a91e9520b67bc84131cae1df626f84bd14d1106e48381591cae249c4168f7d038206dc7ae8ec30efa3d5c1b288d508351df6493882d1efa0564490877d092a3de2493c6ad0d6a23a47ab482d82b220b43be8f78905b20b47b98071116f11fc04f482d920e1acc45b9013077a3b0c0da882c91d7077c77b48d5892a120c7bc8ed51ee521ce854850b8f663e0a0acc1590162011c038809f088e23547a5868b0a163dbc205848f08f23df47b986b30dca242c8098ecd077a3d5c7618237059604cc12e450b91aa3d2c0388047013e111c0ac850b1ef221cc33b8f570d5a23a246ac071008e027c22381590a163de405882a901b6092c334842311d23dbc4398f5682b302c4023807102b2026c7a582a920fa036c06b88d182620f543138f8882b301c4023809b1b7a09d41358f5d1eae06d416581588a1701c4023850b013d233e2778f728cef011434586e5121a3efc7e59015202212bc14590988a1701c40238dbd088e11fc24584951ee63dbc7be88b71d9a3d5c47482cb0cee142a45bc07111560d74750809b115b1ef443cc1bb1eb921ce35a8861013e026c83c890d12163efc7c88ecd1ee6120c7be835d1d4206ec0d78f5d1f8a3b0a430c0470efb03b472b46f59efa1bd43be882d8f7a3d723fcc045083a0914297882c8efb39dc7be8f790efa3bdc0da864b1d8629b40fc8f9514951df67b78f7d1ef2242477b8e5709be192c25e865b16e51bd6135826f1e963d747fa87b11f051b86223847520f23dba33cc6b504e2095a2f4c811101e3f2c7c882452022095c88983c105f20a041f188010b6b224c1a144e580c209c487644df89be17a4272459f80863b4a285c25d046e02c4099815885af0b5c799415984ba417c1fa820a826700bc0b680fa81db428459640bb81fe06240ac400b817603b40058e69090604cc73643bd80da4092198c6d31fc10a9615286f501f109ee01f84bd0a1e23444678fbf202622b2132c5f50bfe13f20c7d0cf012903b6076800b8866002c0bcc0751e6d057e2ab843081f302cc14440ef80ca4362076c0ed001601d479b80bb001601d401584830daa3b3c1308f3501f23ce479f864f159629743ef81f91e86438475b40ed805602ec005859500ea057c484818f02f203b47658f2b09223f8c56b82b7118a03bc0d38f0e81db01d4223848508f21b547688e3d1e460984054803f097a0adc07c850d104e233c0ef90371d2603b48348a80831f002c03a89091e6a13fc01580bb0016063c36c844708f214444688fbf0f7a1e948038ff1165a098c720418f8b2a111c58a864b08f23b247118b2d097a0d4a0afc00b00ea) (ReplayFast.packedGroup 6 0x9dc7bf87fb1cee09cc7ae88c51d8600dc2c38ef7031a07e441882c9040e004470982771efe1a747b782731eba09a47ab8a1b149a08fc527838721b61ba47b9844f14a9161e0088e130ff639dc02e88c51d861b2477b818d03f220c415b858721e60cdc073880f11320232418c8c51d860044709818d0ff61b24418825e9a03231476187fb0d9237046de86b10b0e097c5f688319cee3b0c77b81f905c60e244184bed8022384c59ec18d1ded161e7c087fb1cee020c7b980111c26231476182b70e823de422a8095117642442c34b278022384c5f68f5d164e3d5c1388b3c97db00447098279167b3dfc1548a96964f37046de82b185620aa4125907d0cd219ac18786b1058a007412f8289069e0ee2592c42f01290ac618d82b09633114c3724827904e405258ac04305fa091257ec4990096403a57ac06b0672444a570c8db11412b5e354824c95ab1a7c2428ab58d8e1baa555c04b00ea0b4254bc69f04952966294905c908f187c16340e780ca40dc8ac884701cd2946022869714860bf445a88070489290e29b841c904f3efc41342b18562091a4ddc4d31ef121e67bc8f6f0d3a021a43bc68b0dc921ce34b90111f661072413c90d0dc90b46364869f02b343cc130824d10ee092a072c6ab049900461688f5700ea004441388791ede03947be8463137503960ac8e770022111c1688f5700ea209c04f80471cae02a40258f4b045a21e47b78403014a060c01880e51d42434c0db8f5d1dee3b0c17e81df00ca03fc78f48278022111c1688f5700ea056473b8f79104e3df404f80a5009a011c0db8f6f09be395c77b8ec3155612f40fc8a56904f00441688f5700ea11a422e8f7f12423dba008c2d11eae3f0c7c0807502b239dc0088f7300d2025445c88bb1f7e424446988271cae02a45218f7901d60adc7f182611efe19a4596850f1ede12bc026842d091e21cc7be4a4385a23d5c03a81591cee290c7be8495014a06dc77b8aab20323b0a521c2d11eae01d443c8f6f01ca3a844138e570076056473b8fc31f0200447b9809511723efc43f89bb8e823dfa43cc04d0916027a413c1591cee0b447ab8fc31f0200447b9809511723efc03a80e51d42011c04f8827092e12542458f7f1efa0d747b74873a0363bda430c6ab0495209e008815905a205e47ab401185a23d5c03a80e51d42056473b86d521b6098415b80111cae011c04f8479090612147b78f7d1efe0d7445590370f7a3d741aa8ec30b0f03bc77b401185a23d5c86d833700ea039475081591cee02a401d858708fe3ad404f80a50aca0134025818302d63dbc7a58ec3080608b403280ff002205722c3c1591cee3de41688f5701ca3a8401d80a900ea3bdc2c3864b1efa120c75a858107463b0c03280ff03f226f44dd458781ca3a8477b81df02b239dc7bc82d11eae00ec05480bd00ea209c25784bd1ede013423c842b1d6a38e46828b0c85a321cc7be82d101ca3a8443c8f7f10c201cc4908f6f008614dc2c38497090a3de47b98a2311723efc20e84190d061a5c25e8f4b1cae012c49ac2a90495161e430807305a2027c2c3804b1eba3d2c1338a6690c321e47bf88731efa0b440728ea11d8624d47b980770d8e12144908445014a027c7b7863f0062012c02385370b1a3d2c72b85290d2e2d9443082671eb924d60728ea110e63df40c580ff05a2056473b86c10ad2056c0fc8ef6862303fc054803b0621249e03981b501350c462028311077921e643c887385a203947508873091e120c24a84991ede3dcc7bc8f7f0086288c45c8fbf1f96402459684af1cae249c49a8e80947709147a54935838206dc7ae89351d85249e14582a91e9609ac47848d58096091a439c2d104a2056473b90d31eba02940db8ef71d860d940fc833910cf0e8c592441b8f723dfa168c447014a106c7a582d11ede1a5c22388d521a63d7413380e51d42010c17e824510c645640ac8e7700ce06dc77b8ec303f20ce405d441b81ca3a841688f6f0086100c22388d521a63d740ac8e7700ce08bc025809f201e01dc7618ef71ee603fc19c81f9089a02ec7bf88410d3e1ff412580a90552395a168c44708363de446a90d31eba09440728ea110ce3d2c13e86ab09a60b4480e8e571d860d9471c8ef70672077c51d486781ca3a84223841b1ef223548698f5d21523e0c02680410d2a099c4398f7f0d3a219c0438e5691ab111c7be88d51efe115c2318f731ede01dc475c04d013d235620d88cf8e823de245bc043080603fc78882ee900b2014460843a8837111c0ac850708363df4234845108ba3dfc7b98f6f00ee3a3c41f87370c7e453220dc44704a2056473b841b1efe0cd40528f5d036e3bdc761836507f207e419c8a970e5a294220dc44708a6117c7b98f6f00ee013485480a11f0607043d98f5c81cb106c7b9807701ca3df42418ae4915b1af47b7482d9f960dc4122441b81ca3df40de80490dea3d5c20d80a48deb01d404d441b81ca3df424c8f7f02b239dc03486b3088e4104460802d083601cc76185e71eba37ac32ec7ab1f05106e0728f7d037a158a072c04901ca3b0c185c073035e026a072cef70292165402481591cee07e40728f7906163dcc2c785690f6e3dfc24b8313014a3d5c0dd8f5d06ca0ce41d18b26861703947bc804900ee22da072c04902b239dc1858f7f01ca3dcc03b835b890a)) (q (ReplayFast.packedGroup 6 0x7ac28784af20a538f60088e1300ba0eec062808f1c730044709805d00a202ac7bf8f81101e3e4471c8f571c770afc33c43bb8022384c01b80391e963dbc35582a9077538c623980869c43004470980631f0202ac7bf86af018a38c40298e211edd38e60558f7f1b8236f4154824b05621aa42858f5c9c63004470980631f0202ac7bf80c51c361a0c34589351e95386e35790469a031a74244808697db01641684b2780ae04a2043c053010d2876466889e915b0044709846b08c222b47be494d8d3a37aa27bc4f309ed233e34f8879864209323bec2ff0ef914463248510907b1a5c80a477d8d2a09122e6c697127502ae46785cd1ede02ac72b80c50a0e1df22e6c5cd0156395c0628f810022384c53384771ee620a635c86e9806640aa327c2eb06c502ae3a080aa8b0b20f40914533820a3fea25cc6bb04ad0ffe7be8241834a3bda0b4cecd101d02ae7bc80ab1eba05a47ab824107fe1eec7be43ff8022384c3fd8e7700ba1b240628f81071a3dbc01c808f101e404c04a8f730902299a1c6c69d05f3123437542418022090470941699eba03147c080111c26018435d81691cee0afc12b887110ea424484d80eb0006039c045846108d606747b78f7d0d7a3a820b4cf810d7603140b48ef6855b0d9419c8b5082d33d740088e13034605a4120c4551c6105a650e8951129e02c40088e1300c23d740b48a6701263b0c40780791f223b3412b8f73056e120407d81cb02c22532055cf79018a02ac1ff8ef70c9e29c453687e314de02b630d8fc081573de42e68f810022384c6e08dbd01560aa41568f4b006e02b47ab86c90ff623141038e771d8621e47b940ad8022384c7bc85cd01560aa47a58037051603147c080610d76023c0088e1300c200dc408880f1f963e44120911305ea0cdc1c640ab81560be41dd8d01015a3d5a1ddc0111c2600c401b824b1e9502b67c086bb0022384c03080c505c60adc05643a1a136023a17cc5cd0156031434d86e90fae2d6c3f88b6a840f020c35840ab818a004470980ab1c2a3d2c01b82071ee60be47ab87fb118a020c73b8ec31fc6161402e8ef7056e024441480ee85f3081c7b980c51f02004470980610d76039c73b81e905c63a8415b8e1b2116095a073c6bb00c20afc056c08f206a095a055c3bb073e0e841b580c51f0200447098dbb1b7e004c018805300a2013c7b78f4b1d421a5c1038f730d8e386c0558f5700c21aec04888110bd23f2c0a4824506d20bd41c640ab8d2e08b420180111c2636ec6df87fb1fc643cc4628e77056e0cdc761805d01fe0244408880f1f7e3f2c3fe915901ce405420e8245015a02ac0ae863503fa12e429982f9106d081e0628f810022384c35c902a818b3e040088e13018a00c41038f7f0b9a2c9c72b805300a2013c7b78f4b1d4209a413986971eae3d7436487fb118a39dc761805d17da02342c388111ee63efc20e8a430a763df47c18481212934162328f7c964f081c7bf8031002600447098b271eae09a47a5805900aa3dbc7508d051ee620c471bc1971ded341670d80111c260184682808c9c6b1b1c24086ea9c3700447098187033e3b0c4218f7c9a0b203c409903711a6341473b84ef1ef212f42874d058022384c03080a9057e03aa593c0111c261fec7f18e77056e017405489231ee6161404690a3101d16160088e131a0a004470988c510863d740d48f7c840f00c400980150022384c13886af04f209dc7ab8f5d1e96016402a80511ede3a8472b8467040e3dcc03185851d860d5412e82b7059639dc05489228b0b00447098063030e03fc44c8e770596097407d83370b09081e34480111c26119c13b8f4b04f23d741388f571b8236f45938f310daa39dc76186b100ba061c153831b011a092440886a91f7e42947c140c59f0200447098dc11b7a081c72b80c51c6a3d2c2e68f7f04e209e422d8f571eba386c7b94e358022384c13b8f7f0b9b1734718cf730022384c89c87411ede11847bc45cd8022384c22a88ce818b004470985cd018a3dfc1a88f4b04d209cc7ab8f5d118a341659e8ec286a300447098dc11b7a1a7c126824b07a6341476183911eae09b47ae829f06a10e4603f82d086a3341476181831b8236f418783b907fa0d441c84d058022384c0c981871eba0c8475040c58022384c2e68183006637046de827104f209dc7ab8f5d1e96293c00f808300fe01ec7b98ec31cee061c05480951d4222e4190881f048e04f414581dd0189293e70a86b10cd20934125830f053e0b141dc834f04b917360088e13006637046de8a4f1ee6341473b805d011a2044407881f206e17347bf827104f209dc7ab8f5d1e96386e04186d50d623856153831b048d17360088e130152017470a8f4b04d23d5c04185cd1fc538560088e1300661a7c125828b019212bc6f58f6f097a233a6f5c477085934160088e1300662c9c7bf87fb1eae09a4030826d1e9602347ae869f102209347df83231f061b1c375913909023dbc85a8f7c964f01f40088e1304e23d5c1658b258daa0982527c0111062384a44cc0330b0d20c635c8063006610bc82042079f0200447098dc11b7a2c9c7a5827704d209cc01b8f7f1eae3d743fd88c50d9239dc7618207055a1ac40418f73106221e65f6858690630044709844708aa113c43c458780ba2c92103c0111c262c9c7a582691eae) (ReplayFast.packedGroup 6 0x37ac8af84cd09ea2442094c3bb00ae0d447bf858502523e0c2a387b11ef9151e1a88f7f0776015c2c281291f061a1c0628f570022384c1388e77015200cc02e80ab0a9e457c21586ab095e3d2c33288110a8e023a332c0111c2600cc40f8fcb018e1df412281dd1eba0bd40df81408b0b03147ab80111c260d447bf82711cee111c374880f202616147be84751cc516161a8841b8f6e3dfa1a8ce770022384c01983bb00ae03147ab805d0d7a3df420d8f730d8211643328585118240ac40c8269011a0d447a5466587761a7405580bd00ae457c21685530cca1cd427046658d3a0eec02b84a90859106e34e83bb00ae37ac25483bb0d3a015c23b915f0aa637ac05580bd09da138212ac03508ca290a05dc80f22b23e44408822f15ea0ce407f866504aa39ac05d43bb87763d74055873708350eee7508e5f1efe03147ab86b50022384c13880351cee01741dd808f2136243c83c8f6f0dca1a0c34586871e9638dc7c148158d562052732c7351ef1398e5118f729cbf1cdc0554e5d90ca091272cc055119d1fe634b87f89c8319047c64d058022384c01c852f0aa2341420e4e3d8ea20bca2c2c0111c26017423b84470b090566355805902b10eee0088e1308b60eec7b94e3191c615ba59ec05308552c2623a8b08877702ac00883bb1c251bde355805908610d2634584c8818b02ac36780111c2637046de82cd018a098412f801d00261cdc7bf827904ee3d747a5834f069238541dc829f0af71bdc14440c581560314158c7371efd03160558e770022384c06282b10a8f11b422d8f7909da3dca158c0111c2601743748e5705623d2c01b808e856302ac16686cf0022384c6e08dbd05520144130824b056201fc3558f5d1d863dbc0c983ff807202421ddc46d01fb13b47bc40c58022384c73b805d0022384c407901301560b34367826101063dcc22d90f0815715ec2a38ec3077603f472b8f8101563dfc35780c50022384c487909b0dd239dc03c83ff0022384c06280fd1cae0eec4878903a13621f22bdcf81018a0eec0558f7f0af63d2c345890290fb00cc04746e98066017404746e1820a0c840a1457b90fa3df42bd909b121e0eec07e8e571f0202ac7bf86af018a004470990790dca3dbc341868700b23e0c374854d1ee61b848af487d8af6426c48783bb1f0202ac7bf86af018a38c47b786ab00b21b9434387bd167915ee2a38ec3077603f472b8f8101563dfc35780c50022384c2bd805b07ff01840318f5701263dcc43e8f7901da3dbc1ff8e398b0211d475a487d8daa0044709886b07fd15ee1dd80111c2603f472b8033018a023a2a3c3bb0022384c07e8e570066031402f85470af63d2c0088e1300be0eec07e8e571f0202ac7bf86af018a204484d8fbf121e21f47bc86e909d62cb47b986830d0e3dbc7c180591c723d743de8f7d0dc215348af4e398af63d2c0558f7f10223efc07e8e5710fa3de45968f6f00b200447098f81018a0eec02f84eb0d0e3e0c3418ade90fb426c487857b1e960eec7c080ab1efe1abc062887d1efa1b9483c86830d0e1ef47b78f831eba38de02c8ade9c6320447df83bb0022384c07e8e57006602ac7bf8689148642d47508f831c4301541948ad6967b3d747c18adf8646093243ed09b121e15ec7a583bb1f0202ac7bf86af018a1b9483c86830d0e3dbc7c184870a9a205602c915e8b0b41047b9457b8022384c02f83bb01fa395c7c080ab1efe031434584ea8a8f2cf404844eb80661abc264c791011d0eee0558f7f0af63b0c2648f4b0d160eea264c0111c26111c0558f7f08da3de422d8f7308de3df42338f6f1b8236f4355827d00b21324267915f0a8e13ac300457b81fa395c0558f7f0022384c2368f7908b63dcc2378f7d1f0221ac36a84ef1eae39dc03082bf015242f471d43bb81fa395c0088e130066031402f83bb167a022a279c4c9099e04ca1ddc0111c2602ac7bf84671ede11bc7be845b1ee611b47bc844701fa395c01980c51b8236f4408880f1f963e4412283bb09e615ec27381328af7133c2a58429123e1a9c75083031f050eee0558f7f1f020044709808300fa0eea279c0111c2602ac7bf845b1ee611b47bc84471f023ad427783bb9eae38ec73b41338af615dc30040fd81563dfc06280111c2603f4223846d08b611bc2338f791ee63df47b7805309a638c413e842b0d0619a43538f4b0a5e153c4358f83006e3a847618303030e03fc08ec585048903f60088e131c423dcc08e805f00c23b0c7ab8f311eba0044709811d00ba39dc05880611eae08dc02f8ec300b602ac7bf80fd1e961a2c7108f73081a3e0435780c5059619340998053009e3dbc75090791fa22c5208ec11d01563dfc07e8f4b0d160eec7c086af018a004443e8e12823b02ac7bf80fd1e961a2c7c086af018a13cc3c8811c89e738847b980111c26017c0308ec31eae3bdc0d18f311eb904761dd80c50022023c70940fd877603140088e1301fa39dc02e808f01fa38e473b410d802238dc70940fd80a238847b9840d046a01f4058802f01fa38f475083bb018a00447098dc11b7a13bc27982a920b641b40ee862709b613dc56f810d05ea3b0c02f81870122047441d88149c7b004470980511c423dcc20682351c7a39dc03e80b1005e0414761805f07760314047881311a604247108f731b8236f427784f71ef2))) (q (q (ReplayFast.packedGroup 6 0xf447e04e9387960e2c2004e9180f60972746c7931d6a0d82744c88d060d0c361e0823f06fa0c3273bc13103d9289e352824a91030d5403f820c852f2cbc73b8b2f126e2ab410c8a26844b089444082969d0f01fc12e4e7b87820b9c1b6823f060a1c5414e4e798d4a092273bca27042228fa739c3cb08352cce30b9080965f2cbc59887e3166524e6732893903cd199630b86649ce30b9c1b88306910f221c40581e69cdf1aa435287dc9cdb0f44734c717143d2cbe7348b2f1cd7186c8404e698fd22cca733c5ab0a81399638186110fa1398e1ee8fc09cbf1c4426588ce9caf12a426d488387ba07c238ac88d110515ce293859b0ae50f661ec8a548e1f1c5438786809c6f147c32d4e138c5237061e689ba87b30b841ec8a9e943b0f6c50e45f18be213826dfc6a322bd203640688de9b77225442d43d98426086c51f8aad07b218744dd8d058fe22aba5e0c85511bd2c8e5568215147d2c4e7d68629055e3f02584c4430d010d06129834095cf1e0c5e04ad9826a0cba569c63b0cad28ee3b187651765287630d89bb8e323f0249bc61d2101206e31e816485830b9c129881b11120b02488c6cb0f15233e3a7877a915b04540f1487f91b614f2433c61d1055199631c866490bf287426146798782182c061811b03cd19962db86568cbb1aa412445e7926e2334263458580aa091a2a3c69f0491142e30e8fb489eb18740f9441b87da0e2420043f980c211643608091204e10e21ddc69f0096092a1b9c351090a05ac0504351890a2c4a16bc19d162a0b0e432809283d7013c0a281d503d6180215cc0791f1d0436360825681571a2c01b8811101e3f2c7c888f1048a19e41e0828100231ad40308679021a444a001c003015613e4008410d85ce0f8c161888910350316360904a80233dcc0868f4b0156000c07e8f570d820ae40088e13006e031481542b9800602ac00882b91c25043600180ab0022384c08682b989f23dcc22d84551cca3dfa086c0ab0006043427c8f72856300e40d4822b88e242d2114c03521da40c443f410d821a08a2113c53b164504360088e130156000c07e8f5700c20314086822b044e3a8402a8e2106423e0c12686870d563dbc01c809110221ec47df8f7d083a06fc3b38ad8844f0434055800301fa3d5c0088e1300c20314113422b821a02ac00180fd1eae00447098061018a3d741158e210a150436158810d1d410ac6710865c84573a84113c03521b904a63558487010d031600180ab01fa03147ab40fd80f60b5a062c0ab0022384c13882b08007004470980c51eae0eec001826906a201547a540038022384c0018f6f00720eec0628f571cee01740558dbb1b7e03f404788111f7e3f2c094822b030606fc0d88f7d1dee3b0c85a81f91f060ae420e90151c423d2c80882b11026217c07485ab0186089a115c12901fa00447098e7700ba000c7b78039011e203c7c880c51eae08ac889833706e63dfc344838f025203f40088e131cee01740018f6f0072023c4088fcb07760bd41908a3a86e703147ab80111c2639dc02e80fd00063dbc01c808f101e3e441159113066e04a44088fcb077639647a5838f0d2e090617a8244845703147ab86b50453397c7bf41299eba00447098e77018a3d5c1158ef7034609040948ec3067207e41d18ad2825303f40088e1300063dbc01c80c51eae04a48838f72825308ac0088e131eba3bdc0d1824109ea0fe40fb83bb020a03f473b805d00063dbc01c808f1026217c040817d0b023df4094837304510fe61dd810501fa00447098e7700ba000c7b78039011e203c7c880c51eae340c5738f73010210f40be42418022384c07e8e7700ba000c7b78039011e203c7c880c51eae02ac19b91130d6a0ac2115cf5d01fa00447098e7700ba000c7b78039011e203c7c880c51eae08ac761836511e60ce42f38f731efe3bdc0fc81c90902219a115c1831eba03f40088e131cee01740018f6f0072023c409885f10223efc1dd810503663bdc7be90b51f060ae41208d050252106c1fc822a88370eec0ee841b028904a60088e1300063dbc01c80fd1cee0174047880f202603140948f5689eb0eec08280fd0022384c73b805d00063dbc01c808f101e404c0628f5702ee05ec04085651ee61b0421c4241857203f40088e131cee01740018f6f0072023c4088fcb07760bd4120441b8022384c0018f6f007203f473b805d011e20447df90151f960eec02a804f1e96395c06190108253192c0948f788573000c7b783bb0d2e38847a54241848a0ca47a54129815613b473140fd8156004470980031ede113c7b9846101f9000e1dd80c51eae00447098e7700ba36ec6df80570252395c1a882411efa1af42a78f7f00063d2c01b80e9011e111c23689bb123d03a634580370d6a0174408880f1f963e4447882450cf2444c17383c105720aec11288810535000e0628f570776015c1a882411efa1af47bf86b50a9e04a472b80111c2639dc02e86ab0dee2c248af84af09a63dcc2238f79144622ec460902b2006424440c800301d2024c10c8ef686a30eec0628f570022384c134826d04e23d2c7ae88cf1efd09060948e5707760d447bf8d011ef222b412043518022384c237824186a20044709824101250d4620d880f202604a472b83bb00ae03147ab80ab1b8236f434e8d011ef222b45118f7308ee) (ReplayFast.packedGroup 6 0x61c4188fea82ab13ac72c8ca90d3e03b4619803303b2076c7eb8d61097a339c0ef8197011a20447df881f044e032c6db828b1dad02fe275823501da30cc1a48c870a0e17fc2f680bd09c207640ea81db017e3f5c6b084bd139a2bfc01780550cbe339a05fc03300c2023c40790131f22204411785ff0bda02f427081d503ae01f403c8d79198a10143608d030872055c0aa8b1715f202fc3fe44eb81da30cc01983491806073468687571b4611b413b868b127634b403084eb0156023a49dc349190e141c494c2cb00f63cd47de47578692321c3ab87fb1a591d5e686893b1ac21d5c0768c3304d227ca3abc69d081603b461985070bfe17b405e84e10bea0ebc2fd844708aa11ac7f8842d11fe35e46cb8929002600643638fe50a9a1d5a4f9c0ed1866018401981d7011e203c8098f0b08ee288c6bc493b81da30cc0198349190e11842e688b50ff62064696806106b709a404740ed8692321c28385ff0bda02f427083b3074a07542fa80711fc20b3c1658db31a5a13ec206893b1ac212f428682b51a1a03b46d18f7304ce352419a8d9708ba0d6c6cb893b1ac217b42fd8049195227cc2ad8b5681db1aec22f826b01d927ce0248ca9127635842f685fb090a120c6d18d970ab609ac788450d83b2076c7b84349869230cc07185070bfe17b405e84e1076607641d285f503b613f4280840d00ee24ec6b084bd0a1a27cc7cf802f00960ad2286c5070bfe17b405e84e1069230cc2fa80e309fa24ec6b084bd088e12142418da31b2e2cb445788d30a1a192c6734f9f8a0e17fc2f680bd09c20d2461985f501c613f449d8d610a020754796845f14ed27ce4f9873708be368a49dc077009a2a9c23c86710859197e0ef8ca886930d2407185070bfe17d432f85008fff0d5412e465f81c6141c2ff85f5059a3e5427e43498066017405485070bfe17b405e84e11a5a08bc32f8cc5069209b47f382691a92343472c8ca91fda03fc3ff8405080635e449d8d60869334b402e80a91f3e36cc7f886e9206a0d227f8c46d1e590d26054805d1a5a3e7c6d9865f198a1ba4408880f1f7e404c5118d7906924224796c7371b450d2601985070bfe17b405e84e10672352439b8da3165a358449d83491a1924ee2f685fb04fa016435586f708ea1afe56f824d0642157232fcd2d006601747f88ff70dd220444078fbf2026288c6bc865f1f22444c19b8f2c8cbf197c35a86bf1b4636f43c98477127635827fbc45508da11ac6bc8da31086365a796c80f202607640eb8a231af202040c08f2d19cd3e7e15f86bb1f3d3fc607185070bfe17d47f387370a013fb615f8feb8e6e36ca1a4c26908da1ad41a44fe79a5a09c46d14fe183b6075c03880fa9d7f3afc80a4fd38d0a09c43724fbd8bfe17d47ca84fa9f1f1cfc7de4d5383aa075c7c781d503ae354a7e8ca5d042229127dec5f50bda19647dacfa915423ece3f58aca9f531fa43fa8aa49f473c8c03b80a50382112a7ccc46708de35627cac08316493e4e236868b04ee13aa687cd0f04ee369a7c7cf8f1466086c5224f8f8442084c52e4f878bfe17d4280482988aa20a27c1c72f0e7613ea7c0c1f918293dfe2ca84330bea17ec0eb8c110b1607e42b48a5a90f7116443d4d71832a15a41fc494b83aa075c4a2894b0426258a6a9ca531541112e6a9844b089a118c6b84d539aa6357422b8d588897112c6ba4f238d4601342458f228897112c6c94f7d8d6641e27bcc40d09f52a9e0ec81db081601340174a77954e28fc0618a769ee728d453480c314c53dc611a804b005d3dbe39784fa9ebb3efc3fe811308313d5e0f7858c827b07640ea8055064206fc09e4f37890e3cda7a5c5ff0bea14127a4c227221632827a3cf9304ad3b0e02a8ec29e8b006c3404f3f80c640a45764f3d890e134479bc54d08513cce14b8ccc8cf719ec3904f2f80c610e2194c32902893cb621e82969e5707640ea85ed0bf604fc7a4813c9e531a8c791c4d108593c7e22f80ec9e33018c1398f189e3b09b478cc1a901213c5e0ec81db227d2f9e3ef8be69e2719cc3904f118a6e2dba161c2c304853c3e0eb8f0a9e1b13bc6434f0b852e339a784c1df19c530866108059009a305a610cc21009633f2780c35521193bfe2b2833700be061c8a24ef783b6075c07d4ee18afe0d8a454c62107ae22a20acc6d50106056276bc32304911c4e06181e48e1b1c3438986809dab3eb40278bd2844708841118a1882e705bc0b9802e9da714a42dc855a9d870ca47614ecf8eda1dc4340467587ea19040ba8ffa872b19d4334877a841319040b38208853b19040b38ffa85330a741ca829894a728f410a8a52953f3d9c705844f1ee10a5e7598297153d3b2e09984fc9ccb149c2ce85408bcf18442f38e6497a718a45e94ec98c520f743ec4e638c52398a761c6a9049d3abe3148eae9d7b1784258853e9cef0f5473b4ebb80fa111275cc28105353ade30e86589d671fac55845738f0215ca758c61d1f353abe0988bd387ba3e2226ac3dd1f5a135450f4b2f97a61f8c5ea4b238eca1d9c5f44a998b8a38da1ecc5bf1c6d0a5e558829707b22cbc54c90810c361f8c5574a9994ee2c8c5568a6715321fbc5574a99879e18a47d68f89017a106c74a811102622a6437d8e7b151914ae369825e821f14ac0874ead8df63a52752c3d108353a8628b86549d2b)) (q (ReplayFast.packedGroup 6 0x3a46b0808b013a362403182b51b2e124c6d186b305f2072e0e5880e85f3022c04e8d89056a365c2498da30226012c619806300aa32a4018844703ae023c0468fe704f2060c0c38d491e02331215ac09d1b12044c045804b086603a42ca8741094104f63a68fc10ee9044e04e8d89022602746c4808b027a30cc24a8d97056a022c04e8d89027a30cc24a8d971fea03b209ec0e91ac21a2436c82350116111c04e8d8903b207540ed8039027a35e4206847b162e00bc6cb8fe700b602041148cc51952065404888111f7e1074885852f065236da09ec0e91ac200e404286d90116111c21984a105f23f9c13c8d49027a32a417e8db3062236dc11388ab20260254643842780f60c7e1658ef686231aa456f42fd81d2358479a86cf059a01fc12f886d198a0cdc00180ff030e42b217cc6b300c603a46b080390116111c17c880f011d0be603180e91ac2072e80984ea81d302746c482f9013a362404584731af2122c61980630912368c35984871b2e111c0ec85f50bda17ec0ed80e91a1a3f5c02c86ab05fa32a40e58fe704f201ec03f8d49190e33142c58adf0ad20c446db855d0a7228120e5c09d1b12022c2458c33090e365c17e8ca9033e03a468686ab00b2076c0ec8fd7006611cc6bc80630912368c359844703ae02444078f9120263cbc1de87b10aca33146db807f1a5a340c19b8adf039605ea17ec0e91a1a016404e8d890116121c6cb84891b4607640ea87b11b6e05162ab832881d302746c4808b091630cc01980e91952015c04e8d890116122c61980330912368c2438d97028a0ad63d88db6828b03a4654809d1b12022c2448da3090e365c0ec81d50aae051419280ed8f7a3522074c09d1b12022c2458c330912368c13b868b08e635e403186b3090e365c2238c03039a43b440787b10f7a1e948098db71a9236f479783bd0aca17a47e48d2c811702746c4808b1e1e03a4643807d00e203b208ec69506060472074cf0f011602746c480e9198a01cc04080ed986635e422d811281d303b46198149056a34b40748d61013a36240ea83ab075e075c32f80a518c6339c0fc8a3303be32a40dd8d4906be0c7a17cc65f18c503b615a809d1b1203b43a08fe681db075c0768a4a856b3c3c0748d610116020c03a8d791866116c22c8da31b2e1a7436482f881d3075c785809d1b1203a4619846702271d046d140e9811601dc6bc844d01d2368a045c3a503aa0ebc0748da31276318c0458d6102263c3c23384631866365c024804b21a632a46868ce71a920cac0ef82fd1471044e0458d6101d2368c04e8d8903b6075c08984ef01f635e416586b3089a34b40378a7504e2027c6194113811635840748da3013a36240ec81db1e1e11346bc840d09da00bc64382371a5a0ecc1d5811281170ad4619808b013d0ad60748da303b607647eb8d0d0816022c01782371a5a09ac35a809d1b12018415a8c8709de35e422d8a74856b076c0ec840b011600bc11b8d2d01d2368c04e8d8907660eac071896508b635e427681139b660b6415f8958811724ec63181db03b23f5c686803d01d2368c04e8d89009a015c6198ca904ee0ad42578427022635e42778c8701520174673819703be022c0638821102521964328994822703a46d182771276318c01e822d03aa1014359845b00c629d464380a90dd228fc554881102261ff253ac1db03ae03ec15b82cb20823e7469642b580ae32a40268c33076624ec1d281db03b23f5c15a8d0d18c603a46d181d5075e29dc2378d9715fe1a9c6db8333060628e453a80c3151d2bfe0ed81d91fae343402b8ca91276318c04e8d89074a07541d78f371b6e0ccc1818ce703be28e24f9c6a71e6d24ee0748da3013a36240eb865f1ac224ec0238c3308ce3c2a49dc0e91b4602746c489f31af213b46d986af081a197c6b0868903b207540ed80d7162e00bc277828b1a5a08d46438d0d00ce0afc022826b127527ce0748da303ae27cc785465f80a6197a4f9c09d1b12116c2268c331ac2011c32fc4d320a113ae227904081d302743a08d88817f15343bd409d8bfe17d4283865f09fa27cc27580bf18c6014c074847903b607642058077005e19c48af85070cbe17d42ff8f170a02111439b809d1b4616ec2348d9693e713ac07484791e1d03a657f8c3309d603a4236846b1b46365c1a4c6c7071903a6275840b017e318c0298aff162e34b461989f30cbe321c02e83491a1a00dc60181cd011e039c0748f2d1b652bfe32f8afe962f07640ed8237010600ba57fc5f50bfe141c27e49f38cbe0d2468685070bfe17d41348d2d01062be2275c5070bda17fc26d8d610cbe321c1a48d0d017e318c2fa84eb20a20a2c00980471866118402e89f304d234b457ccf350a0127ce34b80450eaf40cc808465f8cbe1d5a49dcf4720211d5e1a48d0d0a0e0b3c0388c3300f634b41348d790a0e0b3c0388c3308aa0d240628d0c859f17fc2fa81db03ae03ec16784fa8cbf02fc631850709d6076c0eb807d05ba03ea275c5ff03aa17b40ed80dd01ae014c26d4349817e318c02881d503b60aa406b415581c613f2076c1f919cd024e13c8193012502fe2838349190e03b405f89291a5903b627580ed1866141c2ff85ed017a1384223846104fa358205fc0ed1866018412884eb0692321c05f826d1fce352472c8ca902aa01f403c8d79198a) (q (ReplayFast.packedGroup 6 0x4c3998f8f05be03ec7c341918bfe17d404e892915f217d42ff900d0139062e71a8f6e822717d42ff89290a010276089809d185d0616641827718e103b66608277196d026604c80ec82d705ac139826d19ed05ae68a826919f5056e6a2827719f500ae13c802a8227044c69482691a15044e138827719ed03b66a282711a29027660c826b182d026613c826d1a51025e13a8279182d00ae61782731a15002e2ff85f5012e01d47e1800b0daa0c7c282400b8016025c03a802b013a075c14b873d01323f0c2ff85f511d243cc282807507560ebc0e58184813308dc03a8aa70896103486d8185162e0124052816b038d025e0ad80c1001603b439e81128057056c060809d001607642fa85ed03b6062c0768113092e126432a809904ce341c015864b034e025a04cc5ed0bea19546928d210c96069c0ec81db012f25cc0ff8097013225dc017418b82b602742fa85ed03161034241847f162e1954024809903fe069c0cc8ca083173f0c03a831f1e95056e04e800b0bfe17d40eb818b1f861cf40ad8297032207ac39f84fa83d717d42f6848308fe19546a9415b9a8a01d411b8aa71a6e0eac1d7815b08c6436c0c28d4103971604770419187560e94200418b8182002c076873d1a89056e6a28d3b089a34da09ec6a50566092a04ec73d0139044e68582671a5103b6076827504de33da076ccfb04d6345204ec00b19a6338c13a82f8801717d42fd81d7013a07040da8191001608dc13f8aa70b1a03b40898eb508960a5c8054113846e09fc0e081d903b6026478b802f21e60e244a5900a81db07042fa81b50bf609fc2c685ff06a23e0a005c09d036a07042fa85fb001603b434c84851eae0d42076c19100161034286809d038206ec1d983ab0bda17ec0eb818b022604f42ad80ed02b611fc277829709da118c16c8da71a52329464182bf0a6e2a120adc50d022607642fa85ed03b6075c32a815b052e026401789730c9607ea0adc45d08c6361209ec191009a03a623c809e8017064400580e91e460b3a074c191013a070439e818b01d2147424d41138396341a076c0ed1a3103a60eb809f052e0134225400b8bfe17d4146809d036a07040dd81830316002c223809904ca3c8c06285ff0bea17b42fd80e9196e31c46858afb1926341c67b80ff03f215a435a815a81d317ec2f6855b0bea162c0f581cb01d234a465c8d1d192a1acc07f81f90ad2056a074c1d7022603a413580ed198214dc0fc85691669002e04e818b036a17d42fd81c10b1606440ec81db03ae0ad414b844b1e463f5c00581130396114409e4191813a075c04b807100ea01dc0c8818b05d20a5a0c5c18b05f3030466642e9813a025c038807703223e8c13242b583ae333c6948d1d1a4a115c14b41918bea17fc146409d813a07640eb80c1032232dc039817706b2344c39e879f1a1506462ff85f503b6075c15a873f03210ad604e85ff0bea01c403a807700e632e41358cc1051b1cbc28241859f8617fc2fa8b251d6a0b2c23f85008183012c062409d8182004c024804d0bfe17d40ed81d7030a02740c8c7331f1e0b7c07d8500813b029424a847f013906162fa85ed030a41dc0524185814a004c02485ff0bea07fc0c28483092a0b3c27e41858322061465041ff83ae0754827409d8bea17ec0a4858b0bda156c66e8ce119b2027464740c18182026a0fdc13d005507ae641826b18e5030603b8907018209920e5cd9304d634920c5cccf04d6338a09ecd2104d63612060cf23014a026c24a849708fe01d479580c1018a17ec2f6855b0bea05242c580e901da044c04e8d0704d6364a089cd7504d633fa076ccfd04d63572074cca504d6324a062c2ab144d03062fd85ed0ab617d40a4858b1a4a347468c8c95013b15a429b818b15e5022e045809d1b120304619847f1af2125c6d186b3092a365c22381d903ae03144559013077a1e946628dbd0f7a01cc6a48359036a05da062c08b013a36240608c33092e368c24a8d9701d235840898d0d0d2e011422381d903aa1074521852f1952012409f81bb01d903060608d7900c603a46b081131a1a01140458447013a36240628d970926368c13b808f011602746c480c51b2e124c6d180c11af21acc03180e903963582062c0c11af2018c0748d6102263434022808b088e03146628195011a022c04280c101d216542508d791ac2044c6868697008a111c1d285ed1022203c7df9013221610745768db70a5e36f434d813c818b022c04280c101d216542508d791ac2044c6868045088e07ac0628f3f1a5a10dc6de41eb8226343413482731a5a23146a44103a06243b2060c0e91ac2044c68680450116111c04e8d8908f611f46cb8da304ee0ad40608091034a339a060c2b505f232a40898d0d013a3624045847d1b4609dc23d8d9701d2358434b8045045a100c2238c03076e17fc0ec81cd03aa17d42fd81d710223efc7e5841d202a0914478852f0c1614c417a83c103d6318c14684b7018603043fe82e909de321c51981ff0206178c0fd8ce683ff07f40ff8836856b027415a8d8885f3044c686809d1b12022c23e8da304ee11ec6cb80e91ac2111c11482b580ba3c32089c0e91ac2022c223809d1b12044c0098031009601546198ca9056a35e423d847d1b2e368c0cf835d116a2064272808d1a5a017459282cb190d0ad6089804b1866) (ReplayFast.packedGroup 6 0x2b7e0a481aa86b31e14293863506b11c76307871c87472f4c1928ec882c7058c1d143bf8c1e0efc38ec11703c50f4e1e987710e3a1f5a553c0f507452a3e21f84fe8df31c3c37c8680907f17ac41f4a758f022f2252dc44d1c09292e3f18ba894873fec03c8f8c81ab188c06a4a3f80e2026c00a80fa82c3190c7fd81611f1928e603d807f1cb5288600b817c943f01d48794a118fd63002452c6231149281631b8ffe93b703d47c649c18c7e11420b0c16101e910be2088146824b0efc217412183723fea002c125000a04824d6c071013d03d607b906a81e303d40784965910a21424acc07f04c104de7dd8708825704ac09b802e929714ec84740f181e200ba49dc32d065e015412546f989561be249ac2ed005d24a67c4892903e524ae0288a969253013c06d492383e63e24027905a881f103c7bc491780a610c247bc02502f923a603a825c916f02dc14448ad861e0ee2452c13b03e904b6311812c91330fd41dc48818fe22f7a439c051126921b60ab8635040103561e9813b01aa07d23afc75f21cd2186394872b0d0120fe1ea8f88817718fc280406b80d602ea13dc44904f50ba622682e8907b125c18942338d8208ca0fec45303f920de35a8fd28bb7176c75e483580c23c72418c4591e31205e3028e668453118c11442078daa081a401c06912451fe62298e1a896f1acc58c427f896e09fa112c695044913ae03184ea8fef0f6c58947c5878622b2272c46f09c91d2e22a88308b9b018471d403d807a173238fc04510e50d2e0218a428217042c1a5457d80a615f20e9c7c50e9502be0e980ae886f0f1421b47138c760e920f2c3c903c90ca630c83288cbf19146a945ff808a20f2086c06f021917ee3548ed68bd3119488542278086089a2afc1b111010cc62c183308aaf020471c41e9809e07a229cc06d11ed14c61f88faa8a1b07544524503879e07c2159c6a50565041e18c810682bf1a9c0af44b7881a2c5a23ec05910c102b61e880ac88a3020c75a444b87e20a7221bc6130e2510be3098fa50e25109e31e85c50cad0ece0f98ed501b504b67c481f3016204b21d7c60d022e0f240f143ab98ba3164300436782ea0d9a1d2c6191d410d667fc8200868f18d40a78200868b3e3414b41e58c2a0792194c4a90a2e138218fc5170cb10bf617e850086071c7c50f42fda0be01f427d42b380a20acc12742f989521804267850085d300e434486b305d20244408880f1f7e404c20e859b1e5d0ba635980390d1216c42d38fdf08390b5e1a383990689041e0838e3c859f3efc7e587f882bf015c0af42b586a218fc242869d0b2220fc30f85290a050a360228697083909fe34e84771bd6020c8af8e8f04cb187c2548a58847b01cc08281af02f908ce1de90c115e908c6108821914890896181824483ff1a8c79e41fd80de386a0fdc81704ad07ae03c80fa83b701bc49541d9808a1a5c80841cd804641120e5c4891e5106460c2819d213a21a20c5c69705ad061634b8b1482b7056c51081171471056e08d8119143104f6431915902b9044e344901481db11cc794409d88e60266268827c8117014409e400b81161cf4005409780aa0312015c0590189002e045818b001600ac04b86a5018a0aac02a80511dae00c402c824905ea026404e8c2f18561ec461c409d813a03b46528c5f1b5635740cf85370d260954458883b1e120492076c2711f32312464a8d331a32442c0cf8537116220ec09281df199d02766c982711a49026604580970d4a0aac12482f500563b5c0c580c500b201542af80310026014411e800b0bea17ec04c842704fe163404e815b01da320c6408c6f191631e47cc81132215056e6608cbf0f4a332a076c05d01da364c6ac8ca11b3a3e640c391231e9103b6076856b1b5e35ac658868904aa044e48b82ee81db07340ea81d701da08c411989db135a270450883c503fa1f0c11240ed822632c40768c6a8227044c3d28ca4822703b43d28c5e81db017405488b71aba1ec46b3409d8bea17ec2c68031184230ac6068c051822302461e840305de14dc07f80a900ca15ac41a8a050fed025e015800b013a025c005818b0132109c6048c2b01da020c6128f7f182903b600584271812062c6158099182217d42fd81d704fe30f42c6856b1f02296a04bc18b0056002c04e809901da025c6c98113010635d42b484591a1600dc0ca805f2161044e0c5802b0016027404c80ed012e342c01b8d93032a017c2fa85fb04fe36bc2c68113101e023422384591d6a35d2089c56b032a017c809903722b22bb46ba8f9521b60adc1658337030a200c0ae409983b217d42fd81d700fe10dc1aa8f310b12060204bc18b04ee341c005809d0056025c04c8c93033e11bc2ff85f50bf60524089801300a609fc79a8c470b1a343c0ad8cff1f2a3ad416584730a01056e44c831f18e1044e02f818b04ee341c005809d0056025c04c8c93033e00d4205846f0bfe17d42f685fb162e2bec359842f07790266351840b1a0e015c58b80991b7e10c426884a28133155c3d88d10812f09dc683846f013a025c041827f0f4a344a04bc1d709423cca015c00b0132025c015815a812f307404b8c2e8133002c062873f0132004c79a8112813302646178c1904de30720b5c16b182e30641338c1c83171cfc00585ff0bea072c0c886990315072e0ed81d7018a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f243c5878d0aca0cdc6d34dab8f4636026d3cff319a530f63e587c9081a30f26d1c0510552416a6cec7cb0bfa0edc2f985eb1ada3554206875288e311c488d4d97868a336a6c9c7b31b3d36263e487c70ee936160198035188535e63d98d8e9ab31aac3e487c71ab1051602c81449aeb1e9c0014d6b898240526acc54d0ee934ee3668d211a751e562768c3687ff119c1ff458d80c210343e587c9046a348434086a91ad635643ca857f0f9217cc2fc878d0b1935ae6b587c9198636c46af8dad03261e5401c80910afe20446ca8fbf0bd135ae3e48d6b1b62357c3ca84650afe36526b5c7c908de119c6b68d5b1acf15fc3ca4d6188b6119c6aa4d5d9b2a116c6164d539aa6356c22f8d829ab31ecc6e44d5388c611a46ab4d499b221e9c69f4d45843629745508213148935063dc879f1aa134ee2768d569a27344c6a14d378d521dd2699ccf719a134b63de8d729a5334f40378d169a4b0d146684d218f961f2411a840b0d561a0268ec7a71b8934663d98db89a2b1ef43d28d509a271e9c6d04d119aee357c2278c309a1f1a243438d688a2712ec3478ebf0a2534361e887d891ef01d447b4d0b879e07b2683c44909761a3c820800120291c2637782930e1133fe190907c83f71ad40fd4cfd97f209dc1388ec48af7045c2bd871c99f718648404cf79ff60a5a673c63d07e23fea5abc14d1ffe0dbc5ab42dba1b63e542c283f305b60e4c1b14ce380721a3c20e4c1d86463072119c2670465338603980492155337619b8f911a050d6e01b835a99b30aa423e492b855224aa669c6c1207d26b64d68504865b0f2c1968400999f3ee43284ccd87a21f5a302c6050c5a399487a86509997443c1004cc58a36401256cc2eb070e2b62418c7e9149102ee05d84fe85d3018c17443e1806e20c210bc21707c133061e79064884f185c213422580820892008c271002102ae13880aa997f100c7ae42c187c60b0265cc63f1d9524ce2018932915b0204746483f83aa0c8441f88ac995316046544b3f9bfe117c707462f8c5e18c43168b3e996f15341974cb18c5e18c453043e187c20d1a280c5f30bfa14022fbc63f0b1517be2f785f6995302042224ca594de1f8c53846f98daa1a0205dc0bb088913662368a668667136419942858d020a1437c4ca18cd2111264ac7031c9d0cb61d4839f06590096012801701b5324e31487dc8b8f171c2514c8f8be617f427d48a587aa2292118c6450461322e2338f649133075c44c4c878d4a1c82641cabb0a122ac250dc6291f5a02c41d94a198d4242dc39042318462286c10f8a32846308c410a8a1895e7298410c8a308cf70f5c76787dc8cdb19b433d461f8952187c89c84fa95db19a478940fb802a004c07d49178d4610a2199c6a3122d0bb617683328b4316cc2d04a5380ee23de025809e827304e410045a18b4223da456c31b115928f651e8af314a609ac13b8aec95e728f413c826f15d9294e6f482711df928f651e8a5304ce09cc5764a539e9a09a46fc4a3d9e2a3c1c1368dee944b289451e826b04ee37ca51ecded04e23c12512cf3b1c1e09a47a94223844628f410f8a248437294c110821b1465139e2948a5909ce162a49acfa7126a0ee21a0c3e3068117de2fb850491ef16ac57945e7803a23da1e3c703078e179a2f6c66d0f19002e2f68ead001532063108ffd0fb130963b38c2497fb41f42c281ec8e2b1c5418247778d521dda5dbcbb717fa2ee25dbc765176d064601c81908a2b12a428a84da82ef31cc0bb4c798096026a639c025003e03ea3aac3110d523d12179c75505e530be1f28c2e98e30fc45404bb78ec62eda637c65d1cf21f5a635ce2720fa3b1a0b1c0f502c600ba3a9c6d10ea5318e08c8e6498bf0a041e0880098bb2f4c76a814298b3190c0ea8fa70c4e14342548967082130961e18c2503c50d0e1b7834297fb1d9c5fe48458bca2112181c3db0605309608d8c2495bf165456f4c498e2e1f52623ce8910652eee3f58bba8613046c3b38308987b1b1c34042c78c4a1c5c25482c6966b0f44200457b966a213a16ac2d50af530e63f18bba91171a7c126430791160c1a0f1c3c30c1e046c0f1486d87ca21b2072c05901c930ce427888d060930be0ab8635068636ec1004c2b8d361dda612cfb10611308600b801f013530760288ad697ff0f5c1d1840094eb2ffc53a8bcc97ff1e0c3c28bfe983338ac3db8e289443305c51080da982f007400980da982b18dc1f5820098230f5c3b986210fb93036023831298071474373843f093d0cae601804b065530261e58c05870a10021f7c3ef1d2512ae2558a5898070cac592824a97f3378c6ee826b1bb522061eb8e688af702dc2bd45e1910217825efc5b117f1276e3ad890091031f8c440474d8e9a3bb43ba44118c8610444ed4bc98d4a0cb25abc85b166b21240d54b098a0213fc2558b08964b0cac354832e8e5302040be470d8952146428087290e191f461e3829b20ea1f4244cc2eb113117865088bdc8b5f16bc20a853d0bc2130a4b2c9650535211e28c884682ef01e40bb42c7858e136c58cc05320d92c5e1f88e92962b1fac5ee4aff8c1e2bfa589c4bb0bfd2bfe08b85b10a892bee1f88f8c8c3f187c26d4af98da21e320b2c64302c92bb66f88de704ea37d2386c5190a021cac340870d0d4e136a525ca4b174d156e2fc85eb0ab5) (ReplayFast.packedGroup 6 0x1b9256ccad11a6a01bc3598f91202610e42b2878f066e340c35bc2710d6e30ea341c61f0e821a0c3d58db095a31f2436983570f191a0e49280090e821a0c3d589d59abe329c11388ab202627543698a231a5527563e4878b0f1a15941ab8cd31a551a0e3a080090f921cec19081bf0b0a1a0c33486a5071e1e2c1ab856513aa1eac6af8c311b4a34ac01c8cd311723efc1549015098231824eac4950149249630f843300121f242f985f91ab636843bb8d9f124a328c39d86690f1641543c6492588661f242fc85f31262349c489d12f044d23b65b58b650ed22d2a43cc04b064206ec0a1cc2102850eae6cc8873075521c66cf80998d5202623f2c7e516c1208e24a86df1bf11f965ae87e516bd1b7e0258495201d1ade24a90d28c3f1b7c35b861e8e77015443c471b9a9609e461a46df8e8213743bb86de8d6f1ddc3bf8d408c3f1d0426e4505892a13860de80a489bb1e7c3cb8dac89b709b489040998f921f1c7108098875713041d544578fbe000a226cb6d0fc62daa04cc55b0ee900262828447089a09f400480990e82115c22a844f1aad115e6148449184500262828447089a09f40048099184e355423087411add113604c84470be6113423e8d21102a1b0c065871b1a02187a226c099025303bc2fe85eb0e7e24ac27140ef8bfa17ac26e808b09b5032e2fe85eb019611f426e873b09c5032e2fe85eb0e361d0427040998132141400484471a2230c46bb847d01ca09f440a845908aa0a2c17a84af0a5e35746c381290a9e31846538d85000b33940ef81970196001441d882281ab36b41d385bb15b21e3c33340998a0a002422383a7089a039440a809901aa116c2378d730a9a16ec6bf8ad90f1e378a06ac44d074e309c22b8c2d0a9a16ec61d8ad90f1e03ba04cc0090a0a113423e844704fa039440a80d50d6e134c04c8871184e115c616854d1bd921c63e3845b08de35ec6298d730a9a153c6bf8c9d19be077c0cb87cf15a111366b08c27089a308a118c2311fa228b2111c223145a2a8410e8a448d6f4084614845b1add141635b80710be600242fe850509f920be2bf827c8a0b1adc03880090e7217cc2fe85048d6f012c006c447013d0026223800d14a600222bfc5fd0bd600ac66c84e0801b15fc075800d1abe17cc20682350bd61f2c2fe83b70d561d4c6d880e50d6e3654417879b1b5920be19186df8f46351a35bc57f01d600346af86ab088e08d42f9840d0bd61f2c2fe83b70ea620542a68dad0ccf1e5c6d8457f801a111c237836985a620543cf85f3081a08d42f587cb0bfa0edc35587531b42153416dc7ab1b910b4e3e48d5b013a0b4c6b6409d8f4e1e6469c87771ad100260758c310dbe003461185f3081a08d42f587cb0bfa0edc3558753187e111c40a80eb186200241b48c28801302740068c231a4217cc20682350bd61f2c2fe83b70d561d4c61f86f91836111c35680eb18620b6c4898f910dc60024889878313a9027611a800d18461aac37c8c1b045e34843668c370be610342f587cb0bfa0edc3a98c3f0d5a111c02c80eb186215fc614809d05b630d444886ef11da1d1c61d83110f4e307a2bfc447102a0da62348c2d0a9a1e6461d42db9a421b3461b827d095e11f4145809d229630d2006c2350f921f2c20682db0d021b3435685f30bd617f41db87530df2003422f84670d12100c2238a531852306c61f8c3709de302c15f8067045e1cfc61a86ef0e4e247449290e7005a1d1c12b8c3b04de1ddc60f42db801a117c23184670826111c35481f91852354c6c7804b00ee02840e082d98f6634fa0fcc6a90d4a1a2420184ef03f2016c040808300ee304c60d8c2d186a30ec60586b509da30dc37782bf05b237bc61f42d9845e1d1c19f866704b700b412d41f98cd211143548a53185a30ec2bf80ef8f3230fa006c0eb088e00345298c3081d708d434f8c3c801b119423084030826111c6c38d9515b61ddc6d686930fb600346618def1b62436c695833f076a17cc1d684ed09de36a416c8c85041e0afc59081f919c900366f783ad07620cdc1b4845109de13b42b28da9046a1be43528da50dde37bc6d886b7190a3e5415b8cc30eee36b43a3800d11da4244077400d990a3e5415b8cc300be0ec4006800f01d620bc843815d0306061c653832105b51f6e6f78db10eee36b43a386930806020443585811e6241c435684ef1a5636a4642822f00c20afc5a3833704b621bc43890e721221bbc6d2808b0fb631825a3c1b90be60eb47c6817a95b7021422383b5075a0ec46a3879d1b6e020443585811b6241c436a88ad09de36a469582d9190a09b419d82bf168d1e766a387c90be60eb43e383b11986064c6ff8d2b06be09b419c8adb16b2359c6d8879d0f0236b45aa86a921661dd26b3c7c90da2359a6ffd0db1dc211426fcccf719c937d66a38d391a9e252c64c49158072172a37cc7cb0f92103437c475f922a1d7c3824cb7902a153c65b4df3a1be02426f8c7c90da61e2a370c0550dc137be3e482d295f31f2457c4ded8f5630ea169c6d105a537ae6b487b11ab537a634484672235379e3d88d729bc71e646c04ddd8f5635a26e2c7991b891dde3e487c70eed376e4079013228e334a6dec0791fb136ee3e487c71b021e646bf877786461dda077c0ef19c905a60b490ec9b6f111c3c98d109b6702440d18ce49b5f)) (q (ReplayFast.packedGroup 6 0x162c29d8b65139e126c25b85ba84b3000400780ef0012096417783610942162c29d8b65139e12dc2dd8da4896f1f2c3e4823501161a941268c60894312f45b7853b1b720cec3978dac86c31acc78f800104b20bbc35980091296162a177c7c90f8e34da12cc0010222003c07780090bd617e42b082ef046a17cc3e485fd0f96002421986a904b216e44e586810e5613ea12cc7770d5210cc3e585fd0f9217cc1d683b104b21dfc25089d116fe1e0c5aa8361207213ea250c77f0f961f241d683b10f021e144eb8b5906c240e464742598d521f2c3e3825906630aac39042599b4a096400142ef8a5e1acc8474001801e03bc3e384a1000212f4438424d8dce1a02000c4a1049a0bbc00780ef0f8e000425d88708003388419885050a5e0024271873b0d4a369400084b689c738842c583311046022c2718c4c9047352c3d98da48b1736e40458c688a0b1a243498dac8663388402a8e590a0a1f1c25d8b750f9e0cc2250c24d1c42003c6c7858b0942361a2c5c24d001e162c17747e58f9e2dd23c6c2a91d01162e29786b31c42363c34980090dca0006486890b1f7e404c00042ef849a3884007843300121f1c1778d8f0b161f9424f878c8fcb38846c784a19cb212823d7c7c70f1b2d943b4c76316d51d9600780ef086600243e3887305521a7c24f8b6b16c61c0c5a1458b85de093402a800f01de162c62a82a90d07091c740813101b9162e177800f01de09342c58d8b1c42363c3e384c116ea1d8c5b7461f807e35aa2c5ce211b1e1a9439d84a18f5e34fa177c24d05de12ec25e858b094116ee34f887318c9162e02a85058d3e21cc0628c64894312f425d8e2109421414710808b1a9634646d24505989a31a4271c7b318c11286710800f086600243e3873b06421a946dc88ed10f2127a21cc52715c2399219dc433191d0cc66a789cd0f961f241d683b1046a1a7c34086c90d8a0d8469a8dc906762d4a177c00f01de1f1c438424d801e03bc64f843905de09345b787c716ea1ddc80f42ef801e327c21c80ef001217ac2fc85610ab61aa419882ef194d10e625d84bd1956022c621433196c62ddc2dc8b7104b21e0465942ef8d6621cc78f8c42849b003c0778c9f05de1f243e38775001e327c21980090f961f241d387c7076208d4657832f11da093400d804b00a21a04607849f188620a43618cac85df0e9c2f587c7076217e435286a9164a32ac657856109762dbc5ba87691699003e00787b705dd0c063d8843885df0cc400785950e8210cc00485f30bd617e46af85050ab236b429a8b6509420bbc18084e30b16330c2b48b788603351c6d683a70762329c1978301169d1416007859501310cc63a085051abe003c2ca84330662128400485eb0f8e17e404c85591b5a2c8c3da85350f362ecc6a38db106422752282c331001e165421987c90be617e43d887a5013230ec6e48271126234d2198c00f0b2a026400785950e8217ac2fc85590662357c6d682ef0f6a351a271c073035e31e2177c5350d26165421980090be61f1c2fc8879194e0d2c458883b09c6162c661856905de1d945fd44e38096249a198c00f0b2a17e42f58559009600243598d0f066235a427183bd1992249c1988439001d138e00488b91f7e0d2c657887908731ef46a743318f62003a11ec3370aca08f2007c00f0f560cc216ecedf0fc9073600485f3075a208a007c61f0e8236c46ca8d5f06621a0c00487c90be60eb40e686690d4a1e2c3c68da50aca160c19b8cc3001e30c424a8df8801f003c39c8da8801f351c0c9803900da1a4c20280090d721bbc21c88b9117a22fc7df9087083a0574007875d11dd073630f87411b621a0c6ca8d5f06621f2c3e484e300aa092c28286d3039a0b7413045059a8e002469585bb0a0a30c22ddc06f007209b46d786cb1b52076c64285bb101e36ca2ddcf91202623cc6818cd319860cdc2b281b31b79138e6a38d5f0eb21f2c3e483a70bd60ec42fc8235065e1584653824d060214ec00d804b169e1a0461886d304da34aa198c6830c3e1d0400487c9075a1f1c1d883311abe36546a38dad1b621aa47108ca70eea010c297873f1b4a1a3c20e88ab2026138c2dd8d2b04da334c618856515b516ee3e386a90f921dd400487cb046a1b4c6f888f70d0216ec2dc819d1319138e19887411b5a1f1c354873f1b4a357c2fe85eb10e6318427184c110e32ddc3f18b7486631a0c19886890f7234e2198c0090be60eb4492890d1216243c7df9013213621c41988d69164230ec24a86df19ee33b2590c6b309d50cc680986830c3e002411a86a91c420cc45908d6d1a72326c5a3849518462d86031803516bf06740484b47a0261f2c3e489cb0d021b4c5118d1a96431aa400487c90f8e1dd42978001883a000487843ab8bfa17cc2f585f90e7e0eaa492c8710d661a0c00489250dca0cc671086a90d661a0c30f80090f921f1c56c8d511a72326402187750a5e1074455901316420cc46f88cbb0aca01b421c4b218d6610cc00483ad076234a468b843904e2159460f8adb8f1e1b7c1af4ad9801217cc1d6827904de23dc60d84950dbe34ca47bce210d5200243e587c90f8e08d447b8c3f181e0cc436987751be2304c34085b90b7606244c648f7892a23da492c7b91a9d1a0e30f8741001224943bb86831b5a37243598d0f15a234d456c890b0d6e) (ReplayFast.packedGroup 6 0x353c1ae8e211931138e0aa8685001217cc1d68d390072187c0898c4d095e368c1a28cd489bb1abc37786850012243448e86e5106e09e427e8d1683f305543428009183e07e448686e50f661e9c3de8c3b15b230b20fccc2302aa1a140048fbf0c3e301c43987bd03f1098e23f84570d5e0554377868500121374486890b1f7e3e4448d877709fa098c6118c3b0c3e089c60384e3181d13f68a88f9484c71ddc7df81550d0a002413185cd1a3634d430f82271896325c271c2a919fd098e0aa86af0dde098c117827100c2444c19b8fbf02aa1a1400484b70eee2be46b68dc90806338c3ae90e689bb1ddc0aa8009096e1eac61d8dc9106e2b4469a44b78eee1b6426e447f88ae0554342800100123554613847f096e3efc48688371a3e2b446dd44b78012187c62982a9183a41f46bf8321044e327223fc0390d5e1a140048d3d04f241e4486890f1f7e426c30f811318a612bc6d18c7d00ba337c0d183fe88af000409b83b5092a35cc22b87bd1a79115e0008ff50f6235fa1dac04b0e4617f42f989ac83f330b423d81f884c713bc63a42598df2325a0aac00102aa1cfc6bd415581d6055439f8da482ab13b4004873f1b6a055412c847b16da098c16ccdb90f3237bc00142638e7e10343e585fd076e17cc2f582350d521d4c22b42599b321ec404c8db882ab1cfc09b8c3500121f2c3e482350e3609c469786d521b61d541ab8db90006055423d879b1b31055636a88f50be60eb467b8ce8826f11fc529409d9ac61a9404e8d9c801f00046b780eb1b0e003c0008d6f01d6361c20687cb0bfa0edc2f985eb046a1aa43a987771a9100fe3e587c7190d003e6c787990f6236446f78d828003003c07781550002315421985fd0be6138a000c00f01de00041318155076a361c21984b71b1e0cc401f8d8b0d66101400481370b0a0c8416c41378d12187c7e684c11b1e17ac3e385f9193e158429d8b9513f62fdc37f875b11dd00fe1458263001e05541da8d870d1200246c5803f1b1a1bbc1548c55098204dc30f403f82aa003c01f82a918a900fe0aa800f1b160a2c13183b51b0e1a240008433001217f42f9803f0982187c457841d1042348c138826f185234fc12c8c7f0152032225bc689001217f42f986a9066221cc6c58c550982187c457889109fa0a2c8a58d8d083a348c138826f096d13f6354824b0bf6012c69f8279185112de6148ff51a7d0ed600784330e6e323a177c7cf141505561778737096e0bbc000800f01de10cc2fe85f3083a13f40aa83b51b46312c138826f180e096462643b5876a0eb463a8c4104de0aa463b907d107e03720aac4330bfa17cc0aa44fd886617f42f98c6109c70144154905b09f912de1778263001e10cc00485fd0be612dc20e84e31b4a34ac347912f0c3d138e2f985fd0866003c177841d04c6113459688ab202600243e4849b19a6159427189111a81138e000849b04e2003c219877709c609646f644e38f56323225bc00f094303bc198449b9a561eac3dc8d350eee345a226c06904f50d8650187e314010cee154878d048e3e6c06e426384c60bbe219800f191d098e13187371abd098e0078d57000203bc004826318f6077c45d88d30662358c04e8d6d0676313c43986a91ad21ecc69c82ef15a2308c1388d1a867712fc28743318f961f1c352833085df3fd46ee42638002003c21982ef1a7209bc13142ef8db20004007843304b2308c13882639a3603f46474259809601c4483809f0382126a0efc06921e100060008259189e022c6b181df1936015400780ef05521a0c3b242598002077c64d8e211ad201540078d5701de1f1c0628d63097e1f920efc001074e17ac08882591ac6022c62781f50f8e098c3f181df1601098e58181df83be336a12cc00f0002355c07780090f8e09645b58b630e0612fc5a182a9189d096600082591abe1acc004800f0866127c17786690d520cec6b682631b5e346a131cd691abe044413187b31be90cee00082591abe1a143598009001e1b9448580ef086617f42f987c706c20cec68d841d81fa13f2177c2590002357c177809d1ad90d868098f91080a08bc6818cd30f0e1e244808b850dfa2dda177c00104b2357c342800f1aae1f2c3e4823505de1a0436986cb1a3607f46b242ef801e00046ab80ef139a12fc4398c4e84b3002411a869f05dd09363618c8e8003003c07780090f961f2411a825906c21a7c00084bb16c62734126400186c21a7c12c868f0002010c088800f001208d42268d890a5e156c20e8777115622d469f901310321284614804b0932403c0f78cbd0a723642250c06316bd113608887cb0f9217ac2fc85611b1e1ebc29d89cf04990d8612c80010086044400780ef001217ac2fc83610d52158422686b30942252c6c744a18b963ebc7be444d9b0e36b425d853b16dd0d8612c868f0002010c00780090f921f1c22686b30dca423c486852f0a763efc2e58360889b096434780010086003c077843300121f2411a8d8709762d8c4e69015093e22bc025889104960a2c8a588611b510966000800f00121f243e3823504b2362c35282ef1b0e1acc847852f0a760d863ba8d8e85df1f2c3e487c7089a1b9c34089d30fc6275a12cc2590132000408882590ab6003c219800905de1b6424d8b650a6e14ec6cf42ef8002044412c855b001e03bc21980090942))) (q (q (ReplayFast.packedGroup 6 0x243441b800101d6126a04cc00101d6103401f800f00121f2c3e48235013a02646b18da5007212f46328051017636d436686810d5236e40948d2f04e201841548247011e20447df82270f6632ac1908d4a8253026400080bb1b6a04060418f34817702640078001017634bc7ca87230a0e0ac205dc099001e02746b184bd18ca00040758da5007e00e428380ef001209c40738da319110276007850701de02741988d62813b0004075800f0a0e03bc09b803f0072021400080eb001e141c04e84a501de40244558f9101762ddc04c80bb000200fc0808d2f0d6a018488983370f06359c0014101800208d437c86a905b102ee000803f001e141c07782790662352c3bb82d8813b0004075803f001e141c07780090bfa2d8c1988da504e234bc7ca86d501063cd416580ba8003003c28380ef000202741988d7a813b00046aa809d1aee1a240078507007e021424f840301de00242fe85f30f8e12ec48a8be513e22d8c455827904e234f468f8777083a35fc6be86ef0d5e276a04ec03f0002355401c800f0a0e03bc00482350d3e02746bd868f09764054457889102520a2c8a581011af904a60008d55001e02746bd84bb007e00e4004868f202a22ac7c8869f08061f2c3e482350a8e2a5c00d86810d8a1b240f78d811a3e35fc26d83231a7900fe007850701de000411a803f0d3e03ac6aa809d1af612ec64781018f961f2436186810f8e0d8204ec00101d6355434f800f0a0e03bc00487cb0f921f1c11a808b0e5e314c6be84bd06c21a0436286e717ce360201fc00f0002002401f8d55184e35dc04c8d7b09760274629835316590276025800f0a0e03bc2f5833a807f003c28380ef0252055401f8331186902660078507094100fe0008235013a0404206800f0a0e03bc3e48235013209643d887a51b72372401f86d10e1d096620687cb0bfa0edc2f985eb046a36646cf86a50f321d4c6d041018096003c28380ef001217cc1d683b10906040412c833d201e33dc86d84bd196a2efc668833f19e90cf602580090be60eb4241900f19ee33a40458c4482ab04a4007850701de04de1988da482531034007850701de00243e587c90bd617e411a8129026e05546af8da909761b3434086a91b5a0cf46ca85590a6a365428385f30bd6339432a864b17e90cf62f983ad090613e41a28ce482ab00242f983ad02aa359419e848309f2365a19ec2350f921f2c20686cd0d021aa46f54155801e01dc28381551f2a0bbe79a82b18596140212cc07709060404050900f03820d8a0fcc1c10141055600784bb0096141c077800902aa34c40fc8d9b001e141c07785f30bd633ac32a864b156d07e603b848316c6028413781c11a99055600784bb081a141c07780090f961f242f983ad046a1b3434086a902aa07e424184f91a4907e669a85eb0f8e17e42ac8d270a6a1f3c5fb4155846a1f243e5840d0d9a1a04354800f0a0e03bc00485f30bd61f1c2fc815504de2d8c5ba84830ab2194c5b78b730ec616ac6cf4155846a1f243e5840d0d9a1a043548077009600242f983ad02aa120c27c80a1068a070466a41558f6e1eac6cf4137825210343e587c9046a30c461b86cd0d021aa461d87990f6230fc6f78c2c8253003c28387230df61d0a007c001001e07e409481551aee04dc618415581d6309c24b8735076a35f2094c1f9001e055400080090f961f242f587c70bf208d412c8d551aee100c347869f025239643bb8c9d0ac235fc113853b115607bc177868083df1ab436186c50d9235f46c08d1f0dde1d1c117890082531a7c0008d3d03de35cc09486c50f523602094c155046a1f243e5869f0d0200046aa812910e6314c260896c83df124c0f78daa84b307e400780eb1abe0ac419e8d4704da34ac36a825901d63e541658c8500ba08d437c86a91b5a351c01c80090352448c2f4433d801e03ac0fc8d5f0eee36b419e87ad1b290cf607580090be60eb423d87db1bf10ac60fc80eb1abe003c0aa82b10eee36b419e8def0ccd0cf66d68d5f0bd61f1c2fc8d950ab214d43e78b7a856300e434780eb0012351c19e8d2b00c20d5c6ca8835056220446d68fbf0d52388430f834b10e6387a1abc0eb00120eb41d8847b0f3a2db42c0879316ce22b46d8878916a10cf60758d47001208d47ca86d50df20b2c3548c851b5a017415882599b2a11ec435879c83f300040fc82591aaa34ec6b2425983f2003c12c800106ae0d746138d3d067a34b21abc35706bb04dc3ca43578eee00046138d7f1bce0cf600485f3075a1b7c24a8cf719bd09660008259067a1ddc3d58d7e867b00043dc8d3c84b307e40078155001209643bb84ed1b861f1c19e8d3104e220dc3d8890d1b363efc23d876919c50cf686d83571b89098e138806103f509660fc800f04c613b423d86d900120eb41d88d4d04f209644358dff06be331c6988b51067a1632131c1f9001e13b46cd87bd1a9909663688d1c83f3003c131847f08ae1abc0aa80090f8e07e426e8fbf0f5609642ca847b09c609e45b58b6d06d200e4089870316860b843f38b5a84b305543428001001208d428282790dca242c4878f91213609646b486a90df2367426d8d1a84b31a1400480390c3e044c12c8d9f0d520eaa12cc0090072044c257827903520d7441a83ff00ba09646348da31919096611a86a91c420962282cd391a86) (ReplayFast.packedGroup 6 0x26600d8098850b006c142447f803619ea23ec01b126911ce00d8c808257006c09541638036058a22bc01b154d107e00d870c883b006c5844413803621820b0c01b02c103d600d80f481e3006c0784173803605ca207c01b1d9d103600d8ffc828f006c0a3440b80361a02017c01b005d0ede2308b12876b1ad40308273006e0ed488983b706f202421dbc68b105a20421dac0610d1609cc01b886f10ea3f2c84d824506fe0242157c2af20b502ae03080ab057d0ece254827c85a301541684103820609521d8c54f1fb50eae03687f8873f01342154369806e017c04841af820a06bc02482ce86c301d4572435b807a40c443e42bf80c20d6a0fdc2cb0ffd019e15f806703f50d7e5918a3b176904260848967073e3e220f0c11703c1002e3e3800b07710d761e480c312710a6611f8298869f236c465434d8b9238da0c8c27303210486090906481bf0fb406f433f9dba3be415f8e6082ab0f1438e40df870a193a06cc3eb068d00a608583b88037006c19f89768047114c2368dfa8037147c0aa833f12ee24dc19f897719f61ce44b6834f05c20d3401187371e6a006c337824b0cfa1c8401480df081603644be895712a21c0c1ae434f869e258a1aec35d06be09ac79284bd1c7d0d7e7b684bd1ca90d767a884bd1c890d5e3e887ab1ca90d3e3f587f1142e0d3619f8e6b12ed0d1629381170bb6227206cc9450052006c06c897d12da19f433789570e42030c64a433f8fd2261219ecec90aa22f4a19dcccf03c50cc622d8dfc865f1c5c731430182322d5a177c60f0ece3e8216cc62907ba398c73482d885bb0f6c38c87d685b70f6c4dd42d98e320eca169c1e3178215020fac3dd03e909361e5824c85630b9c1b88785185d09661bb82531e9d09361758385065d088e175838507da0d7a0f7c51b0cb5027604e8296839b0fc472041558c76103a09bc46714b504d642788db0a7d04b629d841e82530d3c1a640ef80ea1c1a075c05d08da023a072cf9120262c7488940d580c600dc3ab40cb8152200a04ec63d0cad02661e7812c807f1a3c30f402b80563a9c2b58ee8805715a42b38eaa801f185c32a4009889244bc58940058c363432000c005001e00246c180011a42039401f8d3f0646363c3d8879b005500fe3d487bd005736443628d868013000407286ab00560c8c01f800904fa021c065809880130004015803f01ca0c8c7108d210012122c2448473013a1eec01f409d9932351c60f8d3d1a2a1b4c68b84e504e204da04cc7bb0f6e351a01fc02b0002039400283231a8634843d187b91b421b146ca402b8002001401586ab0e7617ac2fc855d00b23f52015c001005601643558fd480570014000803f09120264000803f0912001404e8005005502763d983011b3d00ae0158dac807f000407283a707620cbc09a80050e8200fc04c80a5000a00246f6827915ba06a46c94099807e1eac6a7403f9b5a351c015c7b51b29001600080e5074e0ec4002802b090e32da015c03f001e361c002800f1a7e35e46ac8000800b00040028d2100561b4c072832305b612dc002c0011a4200ac3648004805700040728323005600fc0028099090e16546908413013a0da436b409d80020394191802b007e001439c8099801e408a01fc001091a1d0441740058002039423e8cd90d561cec00782f50516361c6538c61090e073401d827d102a30c4257852f000900ae00080e50646003c690847d0d8a33640158d87090e073413e88151862035429080988057000469086c50da200ac24d8001090e03941918009013a1f8c01f8b6c813b000424380e5064600243e38b6b007f1eac35b402b8002336400780e508fa20bc2bf848f0dee30a42e385c30131003e000850701d6003c247882e801f0004690800f0da2141c0aa400f801e00ac68a800f1a2600ae01580eb00021aac2f585f91fea03ba015c50700021aac0758591191e0274000400f81d600040078491007e00ac6d240eb800207bc01f80eb005635ea075c0eb0a0e0004417857f08ea04a437b40eb83de00fc00086ab08161f2c2fe83b70be617ac11a802b1af6352c0758753044507be01f80011a4233640158c3518ca07bc6a5824d1b6a20a438d826d1b4a1b24697424d9a961b0c36582239aea36920f7c03f000233640158c650066141c2bf86f7105e34843568009025212346d281ef1b6a1b3c6978271205507be000802b007e1aac39d8cab19b231943a5819719d104de4078cdd1bb500fe28380011a4200fc075824c807f00fc28386fb0bfa17cc09b841d0e8504de2838001007e348409b81558d96323a09bc001007e3484355840b0f9208d443086d6807f0004283857f0dee20bc01f86ab08161f2c2fe83b70be617ac11a875308ea11e461681291a2a30c201fc6fb0a0e00046908085007e20bc37384a30d9a1d0a094c0010d5601642f585f90d7d03be39d855c817717cc2f58658807f000401f809d8d56102c3e4823510c102663e388a505c2088c6688ce504e20b7201fc001001e11d42838c8e801f141c4178001801e141c000803f1f2a020c177403f81320004075803f001e002404e8d5f00721a3c25d83532029027604c803f001e1f1c04e8d1b04e202ec25f8c4f10e61aa46b487cf14dd02ee00080eb007e0214007850701de00245b184a50b2a0b4a04ec009007e026400789151f7e)) (q (ReplayFast.packedGroup 6 0x7fc6f28e850082098c0558e2f06223bec353854d22be11d424382428623018401d8ef504d63a14112890310d102ae1438ed900763bd40ff8de5015600ec77a826b1d0a010413186a70a9a10c48af84d308ea090e77580691dd107fe131848f21a504ce1438ed904c6021c1488de4810f111c01d8ef504d60944030845b08da3ba4775808700a613b471780ed10c63e44188825681db098c742822504863bec0ff8002810f098c6788cf501da000c1a4828b052638bc04384d30cd22cf460b84cb0a9604cc222434980763bd41358e850082094447888631f22095c276831189de0cfa148c44721a50a1e02c83111df609f601d87ab1de9040635a86af1dba040477c4265a0922d82131cef100761edc77a420d94463b72105c7b11df508163dc8ee481571eac77d403b815600ec3a08349050e0e32039c5871df101a622a902a807702ac7308e8519e233d477882051bca0ad402684910e6e3ba477c840500d21ae41058d01107a38bc76e809f007602a411780731d5600ac07f8804841733d467882b52195081677880ab1d0a00d40cf81fd8e82398402e8eeb08d6023440988d30a2107a602e808d101e404c51185871dba435c77c41699cc201740418ee900561164858412380263bc4091858f005628aa091c92b018a11dc4a68741102a0ecc7ee40ab9d0a02ac03c807100fa01ec7558de51dd23b740c380ff006a05a476c81231de217e422c81e9204e334a091c01311160bd454b828b018a000c24690d1102a09f439b8efb0a5e12bc77c868d0246452c4488838815702ac76c805903fa3bc4246881504fa0314495884683fb33d467880ab1db206d477483bf1dba3a140088de5006a067c22c912883d3018404641b580b211dc747894d04ca2052055c0ab0ff63b72055c0ab02fb1d0477541698022379413480370d3a004c03c807d1d563ba46b88ef1091a1af4868915f1d0a3bec297818701fe04720a9c73d000503a67668ee88157003477a80111bca09a401b80610d3a33d405580e908ee12347748ef11ae23aac0a98e8500ae04140b485651b4e334c1fc83371182060c1068819040a190443e85891c5e14a40f4843118b204fa0b4c00d1dea00446f28269006e03a423b8ee9091a3bc46b88eab0156054c742810500c233c467a8169101e21f40488e2f030617dc0f4906902fa0fd47d34169801a3bd40088de501d211dc77480ab1d99054e0068ef5002237941348ef100c205a2074c00d1dea00446f282690156299a058c2251df502ae34e845508d63ba471a8ef0802301c4490400d815638bc02980111bca01c4006807100a609ac35a868b0dca242c76680e91dd100460558e2f016215f4001805304d61ad434580e319de33c467a8cf300c200dc23683b5106e098c772890d1216243c15b8fcb1f22426c4788245222602441458291051e0b9c1f1905b1066200400884cd09ae225445381fd06860fec7748149032a054c03e820b1de20ff423a8133179d02ae0718cef19e606d46f2806108da3e4c05541b580e2013422f88eb091e241c778826b0a0e1ef477281b50b1e00ac32d864916f9192e85484fd8f663bea22fc04d00e203a2193c72f000508f6360806f035e21bc45c9113047a334a18bc45f09fa3bec2fd865d064e0c5c772832b0b0b09e46f244fd8d5e1a24201875b11de08bc27e8edc88bf38842c28efb06421ecc772400789761bbc357845f0d12100c3258d070b9617fc20b88b9000e010c76c875f1d0a193e7108efa8c971bbc45588af1236224439287e30e09114e7e18ef91dca09d476c804b0182000c325848f092a3b9c77584bb0f663bec7108ad7064e0c5c742832b00860a2c2e58fbb08a5192e3de8ef08c3f01d402585c68bfb1edc778435389760d4c58945f980f201f401545f7833e065474284b71d5511c61ee8c9287cb0e243c7422b807211c20acc03908ca08aa00bc017002605f20abc3e502ad0006000815883c3183c0f0435d8c260d72168c00105a10bbe08d82ee825b010c09644538d0a452a09bc45f026d0efe0008bec872300041c841a78c2e069a185c0490615087610e83be86c312641b041b183621b820efc45303bd17ce0008aaa885f1f1c217441183ae10422f8c043197d17362f38a20883b18fc20e428588260a120c5c2730315171e0008a4e8b7714a42dc85008ad739b41e886291b8224a226fc61b0ce219fc38b85210ad6137c05f87d48337075c3e3819a8427084c4a343598b7a196a0abc15706b116be0a485708b23189462441f58c5207d22c6c21503c5069e2e18cc4834b117c413419b87e20f447d341998e7e196a0bfc17f033606940d38dd682ff05fc6fb81991bb105fe0bf81971d2d162e67e8bf91db609a4768457f8032009c50e8e6901b515ae30d83a50a421c5c2f84569846e08d47118e2504ce389a1a1c2e70685159e5658783153500a61f8863d1486339c29881d70f8e0f440568401054600a22adc15706e21e141f28f9686b3166c1ac45478f82183444d45398c1616ba29bc50720fd14161e7861d09ea3e2467384b70a61140621e85f689cb186c32b44e387ae1f62169c60f02360b4a26ec46106b5136e1aa88e8896f02c4027801a828f1b2c7e086f1028d12862e287128937061c1b441398c6204e432844938d9e0b34094825e8573014c19984310d4e1f7200dc01b0571) (q (ReplayFast.packedGroup 6 0x3ba43598001077a0c2c75540358002193c01d801f1bca123c0434033803e37946788cf5056a11e401d8ef4803f33c467a801f1dea00d476c80371d5600cc7748081036900ce01a8ed9003e3bd4678800100ae00dc75583911dba1b0472c8ee504da24ac3a08e2f1dd600cc03440378002007c77a86bd1de200d476c8e591dca06a40428cf10292072401b8ee910f63b7409182d0806f000400f8ef50d7a00d476c8e591de23b9423b8b270f6a3bea01ac001003e3bd434e805719e233d401a8ee908ee457c2a9854909ee398400f8ef502fa000402b801f1dea33d401a8ee904fe3b7413480370d7a3bc423580e70e6e3be201ac0370002007c77a86bd1de2116401a826904e63b7477287fb118a3984755819502d207a201ac001003e3bd435e8ef108b2018c2198037006a3aac01581951be500d60298edd0002007c77a86bd1de2116402684af118a3b941f0803510263bec4698b270912143c77540538002007c77a86bd1de2116402b80531dd634040e58e2f00061a4414980d480a700dc029404d806e000400f8ef50d3a015c4a6842d1dd21224775804d1dba09a4029c6c100d10136000801f1dea1af47788057129a3ba40af8efb006a3b9401b88c51d5606543fd81fc806b1a5401b83e105fe09cc72e401f800200ec00f815f1df600d42438086806b007c026803b0db202140008eeb0946014c2a786f71db1007e01a8edd009a3ba401d84470002108c00f8eeb00a63b64039873b00f601fc7728e611d56077c813809280a7013477486b304ee014a00fc03b088e000424384d309a23bc47178003003e3b6413b82c3030606540588eaa803f133c269803b090e108c21080351dba0214000805700e61cec00f807f039224bc09f40358076016421180ab000200d439d8ed8806b00d484d890f04e21ad401d844710ed0166138803b0002057c77d87b11de2153c23a84870dee3ba477580591db100d601d8447006a0afc76c40b1820a015c21084d3099e24bc0704035815600d400040ab84e200ec22380011dca0ed476c80b1015638bc1548ec309f902c6000880f1f223f143d98eab1df604140af8ec310a60512055c061088e21f2039c00100ae33c4039827904ee3b942e38ed880e701cc79a8ef880e7013477486b3010a00ec22386d90002015c67880731de2128c3de8ee50b8e3b640558e2f01623aac0ca83bd204e0da2058c2370002015c082855f06aa097415b80f101963982055c0731de20004269815f041501ce031803b0002153c2438eeb0ff220a43428e2f0666000a026c03b08ea17f201dc001164e3bec3d98001164e3bec01d8ed9102a153c043403b9dca00046788cf5009a37940398edd007611bc22d846d1de23ba4775854f138211442bb84ef09da0be448f403b80e63b7411b803b00022c9c77d8057015602c42a7891f22be36fc5b286690cd6175430c87630ece2dac23f8b4a8163000459380871df501ce0008b271df601cc055c1bf010d01ce0008b271df601cc043c7b11de101ce039804d1bca000402b8cf119ea153c48f915f0cd2021c22d846d1dd23bac2798444810f01346f280610d6a00dc01d8001164e3bec34384c880e701346f2803b0002007c0398ee901023aac0558ef1010e136477540ab88de065456e408780ae153c1d8891f027e0c7426984cf03e501ce00f80610d6a00dc01d8001164e3bec343845b15ba016477580731cc201e4755819501ca3bc44318241076101ce0ed87391df1016635a8053806e01a2026c0010376029201dc001009a3b9401a8ed904ee09ac6f280ef1db900d6355873a800300ec77a80351dca014c000804d84f209bc6f28edd009a0c4a000c0351dca00ec77a84fd00a6000477480351dca098c01d8ef51d0a42a42a68de5102a116c5b088651db1014e0008ee9006a3b94131803b1dea3a14223848f1bca09e40318264800300d4772826300763bd423a80011db220542a684fc8003098c01a8ee500763bd4000864b1bc9000600080351dca00ec77a80531dba021c1da4053806a3b94742819d00763bd44ca886322b2098c23a855708a23aac2b2805f01fe057419b90da800300d4772826300763bd47428cf10d661ad43578ee91dba3be423a80010aae11447e182cd1db23aac2b28de50c9a265402f818701fe0cdc09e403580763bd401a80418d660404774403584c600ec77a8e8519e233d40298edd0266379402080351db201643558e150002171c1258ee900f601fc14f845b1cc23aac249818700e5010613180531dba04cc6f2803b1dea1a2c13b80ed1c5e02c479a8ef90156010423a84871dd23bac03187f8815700ec77a82630266379413b8e85015611b44208eeb1f96134c11289f31df501060298edd04c604cc6f280b11e6a3be401d8ef504ee03b471788b300061bbc3458e85008208b44e48877121a3f2c8738225048a1d1477d82f50d4e02fa058c03b1dea09dc742804104c6020c03f8ee91d56116c034849b1dd620442438fcb21a202c2099c04d091e07042cb40ed80a63b741318e8504fa3bec8548de501da090c24d86e91d56398451c81fa81db00ec77a8e85015611b44208eeb1f9603b2055c44708b63ba479890db08a23bfc75540538156014c71782871db200ec77a826b026607fc6f2806110fa090e01d8ef50d161e42055c2871db200ec77a826b0266) (ReplayFast.packedGroup 6 0x7e0008ee700561cdc016801f1dca003476e806100023b9c39e8003006600d472c86710d363b6477d82690a6a17a40ac871f115606541498f911d5638bc25b8036806b3be439e80030dde0004773868f001a3b7435d802d003e3b940308039045e100c6778cf30066396476c8269006a3bec29a85e902b21c7c45588b5032a3e44480880704ae444c3a48245057a317c4498342806b003476e801f1dca00cc72c8ed904d23be439e80030dde0004773868f0d7601841178403006a1d14480874111560edc7754035864a30ac3bd852f0aaa08ac0c18e95072500ce0068edd005a0004773873d00061a3c742825500c200e40cf9122805b003476e80011dce3bc40168ed90e823bac39b8ef9006638d4774800902a500ce0068edd0d7609a40008ee70d2e00e411784030d321a6c0018efb076e12ec37788ab115e22d44808891100e1c143b08244805b3bc434f8e351dd2003476e806100023b9c49587411c5e09ec775401f801a3b7403080011dce00e4136802d003e21d484d88bf106a024477881931d56210c026401f801a3b74136806100023b9c01c801f115622d440c883501223bc40c98eab108603a200fc01f1dd200cc76c800d1dba09b403080011dce00e401a8e61006e13b4775808f00763aac47c806b202a3a1425d8097000500ee0068edd00c209b40008ee7006a007c774803700663b644218ef10bd23bec7108e8502061a3c1934035803e3ba40198ed9001a3b7413680011dce13bc27c8eeb1df21aec57a8eab1256210c7178ef1097a00fc2cf8003012e3a1200fc0331db208d40068edd04da01840008ee7007223cc0868d031d560adc19b80351182206400f80911d0a060c02a8105007603d40bb403b801a3b7413680610e6e00da01ac00d041900ce0068edd04da01840008ee700721a5c01681911d0a00cc408880f1f7e3f2c80981d9048a1df417b82fb006a3bac01d84ef009b288c774403b80023b9c2ff828d20263e440068edd0d2e08bc2018cef19e6398401b873100060a3c38084ed1dd21b040868cd312020aec29388a303a500de76e8ef9067e12e201ac0011dce17fc257800d1dba018401c835b076e38bc001804f0e5e0abc77c80e71cc100ce0068edd00c20004773802d04da00e4047402d80023b9c015c46102f9007e2278b60801b1d040068e8500023b9c00f8de51dd611840168ee503163b6401580430ff624ac7308e2f00ba02a425e808d10223efc40f9015018e198c2f8402d803e37944628eab00be00047738461005600347428043011a20447df82271df600b47178c1d006e3b62016c0011dce12f401e803f08323b64001852f064617ec38c87788057007c6f2800d1d0a06740c38ee5118a3aaa00fc0011dce0034742804319e217cc76c801f1c5e1fec73080a90e823bac25e8fc31df200ac064829302a500ae25e8697104a24643848152803f01d401587fb003d00ae24b9162803f39840238eeb003e00ac7748485181900ae755806500023b9c67885f31db21a5c3648a1f066e01d40068e85086611240158ef1093207e401680a0805700ac499402d801a3a1436481c7005a126484a8efa803f011c0008ee719e217cc76c86970d92287c03a800d1d0a0dcc7748449121206dc778801f069500b60008ee70892089c00fc8ab20260254008cfc31df100360068565002237941b083511de20c2c01540118e823bac0008ee7007211840088eab00be007c76c8e591c423b9477d81930d2602344088fbf202a12ec25e8003011638ba00fc0011dce1d040198eea80231d0477586c9046e33c408288c500fe256477282d1056e00b476c80111dd2210c77881a9003e000477384610072017426e80911c5e203c0279037014e00ba008ccf100fe0b4476c88c51dca1b244ac802d020a000477387411dd6118401c80850866018c26e8e2f009e0044047849d102206cc167400d8e820004773800d1cb23b6477580351fc63e5402d80751dd23794227843511723efc01bc3b702a500d60008ee7001a396476c8045118a3aac01a8de506c203bc0dd8ef1088e1214774806d086a22e47df90b51df60c9416f8392806b003472c8ed91dd60004773803388c21cf41a9800280233bac0008ee708c2299a006c6c900023b9c772800d1bca00443fd8e610e823bac2308033005a299a019c0011dce118402e80391f2a25640198ee880233b940088ee909021eec7784011888e0004773800d1bca00e477286c900c600444ac80339d56064c85840119dca00346f2802d088e0042016ccf119ea09cc76c8055152e222c1648315050500466f2806300023b9c01c90df011d00361858cf10be63b64755800d088e125c2428eeb1dd201b4008401f8ff63982008c0011dce10d445c8fbf1626054a006c0490625000600f8de5001a3bd4000915d1db90006000800d1dea1af4778801f1bca12440198ee904a201bc3608ce11d5600ac0088737067e02940dd843b1dca230419c825a801b007c6f280010616007c6f2803b091600cc006802d02f23b72016c033003e379401d848f1de200ac7558037118200b401a8ed9088e3ba4000826b1f8a369c3d88ee5066e3bec0dd8325071d003601a8ed900663ba400f8de50076122c775868b0002015c038800d1dba026c1858fc303763aac77c8453075500de00f8de50076123c77884470066))))) (q (q (q (ReplayFast.packedGroup 6 0x35c4ad894106f608fc7638e330442030c4b984df12d1001e00387c7001a3e9a003c009129e08dc00c8021046a17d40b580070a46027a006c00d000f002c003400d87be002c4af894f143a15fc73482e312a613d41c0896907ee25041098124801700244a78019004e0b840cd8e6d0ad6254c06b894712d225040618569042a39ac4b94009929e08e411d800907a20ff400540099cd6001e4b987f512bd000e3f68acc8003002477a820500123bd40008ee70006119c6f2846305223bc2001c0091dea0814004801f0002000c006849f1dce379401c8007006e00441d0890e80230024000802d1dce001c83c8ef4801b000c6f28007003e000477380091dea146c0068811101e3efc8098de916423ba423d843d1de216ac2cd8b7c801b000c6f28007003e002477a80011dce003423d84ef087a11047788e6100ba08a41ff8e85030606547e78eaa801b000477380031bca001c0048ef51dd2018c73a4003800e000477380091dea1a2400a8003001a3bac25d80110dca069478f890d121600c402180451c5e3efc7c88e851db20aa420b8ec311aa3bec18583210a6a3aac7728ef11f8a06f437a8edc8023002477a86b50d5e004476e4015802a1ccc77c401580023b9c0608ed9008a001c00f80091dea1a2435788270dca12bc486890b1f7e3f2c809891b03b20a2c0068eeb1e3e38bc0238677182e036c7308027012a019c7748edd09061b5450f86f51de209841f987b106960adc77d8e850e4e1a840dd81af0dda102c3a88362801b007c004802b1de9001e0038003002a00346f2402b892a17f200ac02b1dba002477a8cf119ea09e413b8ee5002a3b62006c007000600ac76e801f00123bd40008ee700ea003476c82751dca17f4241849503823ba477589091c5e00f422688ab1cc2404c16590f109b601b4755400d800e0032015c0091dea09c41358de501823b62003c01f00023b9c0048ef50d12001c76e827104d609bc6f28ed91dca17f40258ff50382120c24a89071df63ba47758e610976077c22688b91c5e3efc154907d025a0c847424007803e000477380091dea00ac76c82771bca17f47e18483092a3be477480071dd500ae00f803500023b9c0048ef50d1233c40158f351df21abc377861f0b8e37940288e2f007e130445588af1f9a404c48d889122961c141458317006500d60048ef51dca114c2c2402b80123bd40008ee719e233d400e801300f601d40418e611bca3ba413c8ee51c2a00ac154829f1c5e124c029803e80573854123824b061e19a433582c504be0a2409440158d4a0aac0628249002a004c18d830f0d620b1433982890252097200fc02b003e002477a87b900b23b92015c73f003f010477480091dea0004773801f1bca00e401a8fbf022637a42978fcb0d1233c467a8eeb097a172c717800300761edc3dc87ab1de23b9477d804d1db2091401582f50fa60e546548eab00be132435a86af1dba3be422884f909e232e2026c323056500ee004803b1de901060048ef500023b9c00f8de5006a3efc6f4852f0d66010476e827105d23bc483c86b300c6242c487901321363cbc1ff856503061742020c0091dea081400f8de500c6002477a80011dce00e401a8fbf02261a240268ef900b63bac3fc84bd0b96010202dc73f00b3141c0048ef500023b9c00f8de5007200d47df8113095e3f2c00184b5007e38bc3d58efb183a3b6413b81d905160f1c06e8e6316d5013600f8de500c6002477a80011dce00e401a8fbf022603f473090f11182206402687391dd501360008ee70072002477a84bd0b9603ac020ce2f000600ee13b808b1db100d600f8de500123bd40008ee71172247401a827904e209dc36e8ee51dba3b640198cf119ea3e5410382b7059a0a9c18d8ef91cf21c9c3778002806f018402f8edd1e623aaa01ac90d00023b9c0048ef5005a41e2019c4eb1dd100b600480411de900ae7df8fcb0bfe0a340ec84af0a5e0a2c50c401f80123bd42fe80091dea434c102400d8182000a004c01f1bca00ac742802d037602940068edd006a3b6400f8de500563a1401681bb006600047738497090a3bac7748a23117200247df80030bfe00f42578e8b1c5d00b60158e85006a3b64019801f1bca003476e80011dce3b9413380371de200b42428ee9046608f4755402d806a3b640068edd1dca099c0158e850066007c6f28ce1005900de01a8ed9001a3b747728267003e37940158e85009200cc24c900f005b0ab4755402b801a3b7401a8ed90066007c6f280011dce00ac7728267030a29444318ef120261264016804c805700ac77880351db20004773804500661d0439e8eeb0006192428940358066007c6f280011dce1a7c0258ad51dd200d47788499006e3a1401d81c11fea02843758efb00e21b0c1138e6100a7063c77c403b803e379401a8ef115fa3aac24c83bb0066003476e8ee506ca0ce45a882e107022ef201bc01f1bca00d4778849909c100d600f8de515aa3ba4019800d1dba000477380371cb23fd401a8e84806f1eec772403592263bea019c0011dce00cc778845d02f900ce22380351db21a7c0198ab51dd100ce00080331dcd00d60158ee5088e0004773802d1dd200ce224817c805b00047738045001a3b74133801f1bca01dc363884315ca42547558e851df6062407f853b023900ae00f83351bc9) (ReplayFast.packedGroup 6 0x2b437d863300e6100c2048405080e14f446b88dd11c20254466857103a2130c0a48ce7137d0176004809f00e6100c20286030c16183403d8cfb135227fc415800502221d6403488d711c2017203dc0730c1a182c03685950b32196c4fc89a709aa27d2004c7c3013e01cc0498009135e01ec055860b015102ae049809f008e270c0e8850b017a02642018409080e227c46684c5015333ec4fe400980e6183c0e7809300da27dc3e1809f0806102420385ad0fc6283c30d80050eb214f446b889d0c56002204cc0990c0614da04cc507013241fa04dc09f00e6100c204840510560f3c088841b0a7e235c47080950ade07443c489b68133024c30d8983017e141c32d85951306187404c80b0812b102420387c30c662272039c073130502062048405012901ce49b808100e6027c03d809300da102420289ab134e26bc4cd85a50f0215bc47388e10fc6225c49689b1000a22a43ac89a10ab6268c752898706fe1efc371899c810301cc04f8093008e26ac3f18427005226c203dc0930c6618dc4d78047138501ce03d81dd039e02042d280b119f639ac039408180da020467d89f4812f08441a3407b8102024c4fe8a070942024c04089fd140e024c04b89eb00f6270c01480be80f71c4c049809713d617144c9807b0c2a39b4507407b84220fac31b81cf0f86102420385e300f621540a687c513ca2784041c3ed181102060e786130182026c05483cd01560304049806d016202042d285a70292262c67382970106106c4f140a9812601b44ee80a913b10306049809700da279c4f580a98b4a02c204dc613039e024c04d80a90c7a339c2728149010202fe3f18a0e81031f0c20484070c66239404040a98c26073c3e1806d0812101c05586330162178c2d28855052e10da04dc613039e1f0c0498409080e165405480b1140e270c2e286371326178c108809a81631f0c2048405080e18cc3c090668157024c4b840a98b2a184c0e7809319ce05244b880878f8618cc04340a78ec60d72050c3ed1809024e05080a90c26073c71b85bf0b6e16542018409080e25bc49f80a7022e252429f821111ae237c42a871d072e024c4c140a9814238dc2df85b70b2a100c204896b12de24fc30781170a7e237c42a80a7129208441d7815512f60c0c4aa40a79c6e16dc4b780a10b7e24fc08b81dd013e100c2028ce70cea16042c1816f12ba260c3c18f6320763a62050c0a10a0e18e475b8942814302844a1809f1c6e16dc2ca84030812101c30e850b105602f4088896f0c1613141a7853e8143250c4b5861d0c720c7a04fc09712c1026e42a84368133073c4a1407380e626c430989fe810f10242028086812f1fac3f88e6b142902560318e30812718dc44e4083866e020a048c42b0852004c650408f95c214fa03bc127007901b628d806c80df1094769406d8cb601b42ca85c30b9201bc3f58077133102363b382d280ef01b450684030812183c08b8135043901be0378077138e00344d940838f1e1e2400040778fd601b64c1806d00ee020c3f1897a810f018c471857080ef01bc4a4406d93de021c4f6851b00da0d644f5406d8a3601bc4dc800d134a073c03686330c1a166c03b40878a36021a045c61b0cb1021e30d907e81070f4430d83f119ce18f42008657037216f40144081881210143c0857480eb18d40e88409080e16742a3807480fb102420287890ae901ee0e88409080e178c42e820080eb238c03a40738c2a18444d4406f83de07442ca85bd0b86172403d8993132218d403789970c1a01da037c63503a2102420280730ade238c037860b0c1e263c197898680f7170c2de859500fa236403d863500ea239c42e82170102020c043840313de00143ac806915fe044443389b2810f18d403a88e710ba085c0a788d903a2102420387c3182a226c108860b12c2100c002875900d204444338e6d1351020e2e1896e810316f42e1807d11b201ec31a808114121f8c506408183a21024203854712f501ee2ca84030812281c03d8a0f0ec6183429e407b80f6182c30789fd065e26ba03ec5c30b7a1654471807d0bae01d4503860b0c1a27f45078e6d13d61fac509407d8b8616f403e86370c6a284a03ec8e30b2a0744204840700ea281c03b8a0f00f6235c44e87c3142501ee2ca8403081214fc088811717a626ba03bc4030812101c3e0876310fe228203ac409080a053c2b840738f022662037c4070812151c4cb861b11b2100c29e87590ece138c4c4406d834e27a2035c3cb207901a62a185d90a89019e2f087f50bc201963f787e917c1018e20384091135017e28b8f2680bb17642eb87810add016e03e8e8e805b190c2548627005a016c1d683a71ff6006c7c4405b83aa0424300405987ba286a029c63b0a2e1b6a026c04d00a62b3c08d8aea80a7045408c8b0a809b2c1457181171765001e00384b68097001c0a34047800e141200dc0070035011600380988087001c1424041800e11ca01fc007025500f600381628077001c22b4039800e107a01bc007083900d600384128067001c0b0402f800e1042016c00701e900ae003842e804f001c0b94021800e103a00fc00708190066003802e802b19843ec40118bca3fea006c63d1d6d002e39e8e628013147c32c4007800e26043f18978800f00244a78019046a009c005895f000e0f6c1eb83dd12a6)) (q (ReplayFast.packedGroup 6 0x398c388805100fa168c3178ec90eb21c2c3038645019601bc54a81d1029e0f041bf8a71047e025c2838071003e015c2e78ac11e42342408c84b10871007e3b5801f006a1b9c21f82df151e28fc02084a2812f194409c88fd07320c1a01bc037043e20c201bc00900861fa403e8fa90b460024063864501fa037401b88a90b9e316c62b8a490b4618b430380971096213c42688db11fa19441a28ac0806f03f45248607006e2144427888511b601bc54a80bf1582188474a8a710df60a62060c23f1c45010e07087191cc6010c10f82e10181010e00480e901c20b6c31085a105ba1d6438c8e6305c21fa45838bd90a4e045c16980f1175e14240218bd481d30b8404e40e18c8a0b8403340d1948210dc53c40bf8ece318a057c5cf1d51026e1cd8304805f1f1c3148ed5005e2f4a04bc43701d207844548b9680133ea416f800880e31fa4641406f8fd229fa034c7e90fea2caa01bc7c5086e2e2a004c0091f52031c01b806d017d00863e3863f01de1d3c3008021006a110c2f74037801200c63f48af280130024015c7e9151500260048607004f1fa455d40098fd22aec7d487e9018e03fc1e880e7146200ac28385091906191c324800914920754314806d1cc63b24034870b0e2203bc2568289004e025c07540278b7607ac01b4009887a18fc283897f05020f443e38565039e07740618437078a03744258851109e202c7c588db009629840eb83f1004e2b0408b85db00e22a7404d83e306f215ec0a481510296083c07180f701e601bc057847d077200c41728009073a22e421a8c5080e3075c31f836700de22641dc8a9505ca0dfc61240278b72009a025c43d07ce080c10080e3029213fc070804b01a100ae7d487e9018e03fc0808a4900da29841f38e630e221bec7d4806d19622984764862903aa28c41e887c701da194409c88fb11fa05240a68f8b1192236454e820301c600ac0fa80bd054a131c03584a701dd00ae31f8ec90eb2398c388870b0df618a40ea87c701ce04440af80f5158214e440b8ab10a4a10f428e80710c0203441ca802a81eb1f1c01b855101e90406061843710a2213c42688cd11b623f451880ed0ca2177c2ee84c70df63a5466686210eb22b0408b881681ff039c53f40e983ca10dc5cd40e5886e030c4b240d58a12035202ec37500b901be16a8f85116d009e29490850b7618841e887c703ae0fc40b7817501ca03a42568289004e0ee4212806f05e60c642ac4097812e1dea07eca49018629fa037c62100dd010e28e804280ef04bc03b40db82fe036a035c3ed00d503d631f84e681e3168c30240378ed61dbc01b40d18c7e0342034ce630e161c4431482db1d9218fc034805700e100861eb80210fb100de01a803680ab0f5c3b887d680a3093c02a805103e903be31f80e5119d03b62d98a3081372b0454a8a4901362a72075ca3114c22b0454a8301153903a63e584aa812f0fb404b40e785c23ea2072c7c70c422962070c43d1185036e73e8dd51bbe06846f040d78b82140206ac6090b520cea03ac46f08c637f2015c0750055034e0ad8a411452045454840d19f8e164a067c5ab1581033654f813706623d7a00cc0cd0031032e3f48a6081930ddc1a040c78fd21fbc56640c58fd21fbc5a040658fd22ba2001c0650fe6000a01ec29d075208240b380f3007a01dc08740c18fd22c1a05fc831043e02c63f48a308083173c2e9854d18060102055c049028502a62d08bdf15ed00be3218533005d027e58c8e5680e31db4010803518062a3c21f909900e213ec0fa84ad007d00e6254874f007102763f48bda8033034400c409b85ce0dc4612400f8b8a003a039c0731f6d02662f28922812f1f24178400980121ff204acae717e1024e30a87c4810f1de4777407f9d22097403f872c81032f4c0038fac80fb2b1c3f18ac51cd62b1c3f48ac2805318f41f883d100520484272407b8c32148408f404385ba1c641e9876d006a010c373874280830f4402040758de63f02039c0cf01a60062016c0f30059002600487e9130501a6294862300d21dcc608813b114a22cc2b0406d8c8207341f88fad17a6001c7fd40698c5214a43b9813b0b721572019c3f10065015e1ee8629057207d402b815f08621a8c2384009801225d2031c3f1002220aa02ec25305ad00264c1809f00e6100c20487c3001218cc02e81cf0c1e025446b806900c6166404380810a7e14f40a487890222046c3ac8ce7136e09344da40638c661f0c03188e3013e01cc03689bd19ce0524043807d0b3a278c40d898a80d3002431987c300e6017430781cf00c6216404a884b013e01b40fb83eb012e01a414b898b10da078c4f18e7313bd01a602e800900e6183c0e785990161017667d805d001218cc04c809f00e601b4034807b012627d44d485990c3a011c04d89bf00ea263a049c05d001218cc04f807300da100c204809d03a2024c46388cb11c2236c054861d008e20ac4de81110b3214fa054c09f00e601b42048405134e266c2cc85af19cd024e04c809f0806101c049409d80ba002404c809f0806101c04a88c70127130c2628703017a142c170899e80f7027c201840713fe26c42858047017a271426281d1012a231a034c0090c661f0c04c809f00e614bc03684030812101c30d80ad0df6245c03485950b3202744fa8cd710bd01a604f80050eb2) (ReplayFast.packedGroup 6 0x10e0018a6c807b000c516403980062ab201bc1d70052339c0348530806b1e043f040338422045c73f8c91022e183c2ce85270c6a074401a8043004f08440f04015802a009a017c6390b7e1392013c003052e162c5b4402185b2016405a8020802b03a403a801500ae11847b4401588da322a006c015001a0fbc00a8eb100ce3abc00ac93700060054006804b05be2eb200ac00d05be00e400480150fd6000c3fb805107ba15945c6878103e22f4c5eb859b00063b245ae839506fa08fc0e28f43037e3c6a00ac0031629003649b800d002a03cc0018eaf149500560068027002a00bc1f88e93000630e2017c039002b000c006802702ca159401e878f002a0fc401781311d5e0e2c0318bcb1d0e09645c0402f800600bc5dc4015801a0052013c00d004e007c2b282e1006d009e01c8032802b000c00a80270097000c5dd40338006007c013ceaf1591007e0018a92802b000c5ee8eaf1759003649b8003001a1f3400a82f50aca019c660850307ca0e243bc8bb7007a01fc7ac87e301c9003600a8033008e007c00680271745003600a800d0067000c00a801f174e3b545d487eb00662e82006c2f50019007e49b801e801b187431e81d511063eb476a8a1d001a3b2472f8e62803f000c0258a11003e0052025c003002a0bd42b2801f17ba30041e7850305c2330420d8781176e0fa43bc8b9906d60f945e583c10502371c04e8b80803f1f1c3148bd311063eb476a801f1d91005649b803b002900f60018a748077000c3f18aca80731f340334015926e000c7d98014804f1fac5d54015802a009c49b802b80062b22013c3cf1f5a2f4c70980bd0222398c20d86fb004e24dc0018b49170e39ec5cf402797a60f3c20d8ec9020e1f1c0ea8fad1cc60a941dc83df1cda384c60b825d126e000c5e983cf08363eb47098e630df6044405e8027163e2ca473d8b1a804f3b243ac8e13079e0bd476a8247083607440018a7b153629b41e080fe802b2a8c73580031541002656580039f52000c00a80f680070b8401c80c705be000c7578831042a39b4013801500560f9c004804b0c6201bc21b884b1f1621b4100814900761fa454e403b87160f4402a82eb014100e600a80f0806f0e2c1e581311d26106c05781c307520caa00fc12703ae190c01d8077007a02d429640159f52005406380b11cda007a00ac037079e106c0f882df03aa0bd4063802b0c523b2473182d91f5a384c3ac86a1072a1dec73c801d016601bc879801507820f7c1f887e901962a7453881d101fd00de7d4803705c201ba01bc039003e02c401b80c707a2106c01c828b01ba0f0416f802b004e20c414080c3039e0854065844b00fa1e3c3f48a9d00ca29c417383e318da032201cc0c70b2200dc736821b0606197c01c40379f520b7c01b40398c4a190c06f8038806f1914063803702023ed400f83d10162112c832841b00fa0f9400087e900c900de3228fb5018e0f4408082f50196040c03e803703aa18a47648e630e220b6407681f2806f031c080802b0196040c03e83e7003e02c465880370fd22aec52480cf15820354077808d1562052406b4037818e040401580e70c423a5437d80368207007c05883d108361fa41588a9c806f1fa455d8a49006e29fa080c0c70c8a39b47da40ff85ce0a0411f825306da33e462340bf878208fc05f4055870e0bac1eb80550ee22f2205fc2e706da02fa07ac6330ae501d62ca807481e700ac5ce400385ea000a025c2f50095007e0c1801e802b1f2400a40ef8c620854665858c8137026c14a40ed816a03ba06fc519058d034607e8aba812f0b9c1b880968143088c06f80a1127503161eb838b1fdd02be73b88d1004a305c0c0403181a22aca001c0ed0062000a050c6d30389000e05880030796028406380ed009615940bd8003018a053c2d18645115202ba062c0f30189012e03e800981ea012c07b80c7042a12bc0048eaf106103de07680ca80973ea407a802b01da031c06584af00120f2c75788a90fd2039c5248a7f0c62181c2578437019e212c4268f8b11fa1944283804b190503d67d480271cda031a06bc52501ad03ce736801e81db03b4078c7e9152900b632183cf0a1a00b457d40ed81da2c5c7d440658f0a2a72001c7f500060f5c734801f00c903b6076801f016103b644080c681d70b9c1f18c5f0b6903a6074807581d601d402b40eb88ba11a42358e0081d32cfc70440a9830602a2064c80111260322072cba9179a094c5c140e18ece046c0f18fb1061902a62d380a8812f0bbc406809680a30f743148e6f00a102fe33c811b1865027617387c3058220cc3ef88950681025e1e18308811f149c2cd808c80e301c451640698c721f1c30d808b00d21392038c0710fc628c2038ce6b145d01ae731833d033100de1e2803680d313a42bc40579ece3dd42328e0a803f009c3fa801e808712f4259808e806b212c01a884e80830f2438180378502039201ac8db039e0d1200fc043018e00dc00f8fa907ba18a40ea87c707e233045ff805912523eb41c7872d016644b200fc01f0432032a00fc0090086031c01b8ec90c8a1fa400f80690b6602740a78bd31f5a3fa460b90691d51007e00480c7003e191445485cf00fa168c731870b03aa1f1c0658ac1029e055c54e838500d60b7c14480f914e200740fa838320d23b0200fc009018e))) (q (q (ReplayFast.packedGroup 6 0xb200dc01f10963e2c014808300362814001401f80720004017884f109200a40348ae3169601341c1803d0282007a016c083003500065588001007600bc4258f8b0fc62ed4598808300c9000601d884f109200e431e802d0cb2196c30b8000805b00e4017803b109e212401680010cca2ac400c80830fc62ed2000c5950072339c0a4802900d200742e886750b06006c00083790f0606ac08b8bea805b00e4425802f19ce052431e88e10cae185c0168ab1003201f407a8083176500b601c863d0a62012c277802c809700e433a863d0cae185c1d2874d05c201a453b80dd1c521eb471640458cca00e201dc029000500be022803905ea213c424802900d200bc01e814100761de41af8e8280770bd40148069028200e401e800306fe007e01c861b0052000c50e8ad30b2a007a017c03900d2007442788490052185c017800306fe04545698029000600e450e80050b2a154400fc1ab035a052404280291cda000c0348a7701ba007a017c0390c2e01a400e884f1092212c7c5802915de04541bf802f0c7a339c56f8656805f2fcc598802915de00e406c804a805300a4017806d00760a5c1f882e11d262e2201dc02f00520b8401d8b88805f00a401c82f500d60a5c0378665005e16fc59187791dde1e843dd87b700023b8c77983890d8a17b4375406f805201ac14b803900de0b8454c8b8e80df01a400e808f05c22e42035c03900d2007422582e11036109c5c8801b012e2e3a014c03900d200740e7828b05be01bc17a8073052e112c014807b1036339c213807d00d6037400d814916461de404b83710f0a319c0758ba480e7299c037828b007201a400e80e100e629dc2508aa880e701bc1be823f007201d417a828b18d60e2400c406f807201bc14b807300eb0a2c03486390b7e0e9432d806b01ba1d0460c4073852e00ec546406f87e23a4c546406d87b200e2034c93700710196502801a80bb01743cb87ab1d3d017674e879f1d4501661708b9280ab1f1450e8b88809b2ccc01c404b8cca2fba021cbb103c62f8a01ec11110ce013201dc0830031007e70c8dcb031a385a00ec01d161e39ac02a401d8fc62c4200dc06f003639ac5e2401b8fc62f1a00cc78f000202543c08785178d004600c80078076001c7da801b0106004200dc2e11f6900467da804b00121f8c01583d10086007c73680750022016406e8c6f01860302008c011002b00ec0034011802a35141f682310712004200acfb50076006c00a8385000d0056015801b06d6012c00f8e6d000e01d41c48613008600f408a82e100b201b411f801480370fc4008c03b166a00aa003c02b000e3ed41708e6d007a016400880c51d5e0e2c06e806d011a01dc021825301420ddc721852b1c8d004602c8e6d00ea0f44046801f00320f04025806d008608fc05f80690c423a543ec86fb0eb239c444788851d72006a003cfb50056007473682df05c2001c046807700b2006400f806d00960b9c1b781150022010a003c8a907a20b7c736808d00ea01dc0328069000e0fc4170860b009603742008059022e030c03f80430502008412986fb1c3a0c94666401d830607dc7da802b00ba08c416f8e131cc63b2400c82d917a60e8c00e8ec30ac60974021873d1479017616f80090c6e023403b814d1ffe216c44a80a100ba010a038c7e3167500561e0801503cd01b603a80c3009501ae1458a7680c316c45f54057948e1f8c52440519a0a2cba027cab900931f8c55d4047955e01163f18ab0807f147c82c9080805b15b432b4023805a033409b8022805b033401684610892381a016ce0108aa3d82012c117014d00861e2888705350056428884f110a223404d400d8a2e186404f8328801739b4005806b0059002e5e98e6d079e18a43ec815f001a3f0438580510f8e001c0ea8ed51f5a009407c8e81071e2414094800b0e7e129400a400d879e18a47e0870b0fb21a8473681d5001a3eb4010807c805b0f3c31487d910ce13d4027802518ba241400686570c7201f200cc01900370b7c03b4019808600ec0158fad017a2f4c0888629011a007c173836d0022370402c401187820a0411f87150529001e023800700da00ec015400780fa003400c8c710bce001c01f83cf005a190c2e6801b03d9001e1f883cf08020fc454083cf07e20064008807d001a0754051800700f220ac08585eb054100fe00c807d001a0fc41e780170a1a1cb404c8ffa802307cc00885e5148500661f88a8100fa00340b681711e0601f4006816d02e201cc00180470102011401f8d0b003242642e780a901b60e14043809d0ef238440cb8e9a807f05c4022808100fa00340b68003008e0f3c00381f30bd6015c030804900e200fa030c38506aa06c42e780a91fb602743bc8f550ac63d047088f6b1ca63ddc030826909b9012605485cf20c2021c04e8779009202ba02bc2e1000e05c4022808100fa00340018047079e173c054808319821d0439f8bfd015602743bc8355144a3d047298f7b0526015a057ce1103463d6a008c1ed03e64434008401b87e22bec00d8ffa810f173c054809d010d01c605b88988007000c03840a18006159a04ec003176d02360018a9a80ef000c543407580062ada037c003178501a60018abc80cf000c59b406580062972031c00317a101660018a7a80af000c5a2405580062c32025c0031489) (ReplayFast.packedGroup 5 0xbb4394400d9cf2005c513400b800a147c31d90570002120c16f8f95000a16f403e873d069a001c00181a70a3e18ec49b82e118e603ec09f8a270a46007400c8a3514d200cc53540078002001428f863b126e0b8416f807b074a12a4003873300a60bf423a8856800f1864006851508ea017a000c00519f6001428f893705c20374000873d015a001c0108023009e000c00580a5003600ac6fe84bf1c0500ae25e84c11c19006e001800b014a006c6e784bb1b99008e0008737000a147c31d82df11fe1a7421686170026047c89c80b880431cdc002851f2102196c01f88450b7e016a00dc0a50006002c6e94007800a02b4652400185c2001449b80dd05be00045318a65146a29a414080c30c26001c0568a6f0e060d5a003ca69000a24dc51a861305c2298c06182df14ca0a0437d8733000e00840018117103a4202000c0011cd60012000c0050a3e00043a182e115da001c00180a5126e0b7c840865b007e185c4228f951952339c00e80fb144e00662c5800f8422015a003c0050a3e18ec17090810116196c01f884515da16fc75d400185c2001449b80dd0a3e18ec39980ad0056291c55c8a7d01860004052800f157e0e7c00c80071c9100060028733015a00ac55c82e114fa24dc52380c301ba147c00c8e4d1ba2395425d80010036002c7248e511c96008c001402b80920b84015802d8fc629fa015c73305c2001449b80190e06037472a87e301f900a652f87e314c100965428a3715060094539401d803a297c52b8a33004a2932013c7030041005e00b83cb1131008e2e285bf0121007e55d8a7f14922a2c0208acc803b01c459c8e6b00cd000623580008037115400040198dc6000200ac61b000900460088acd0fd62a8a008c7e30fe22a92005c0890001002624f80230001001e20a8000800b3ed400a83ed000a0e1400383d5080100167da82df0022001c00487e3005618a46e083ed00162cd2000c00100a23acc0008e6b00c5000601c8001052e00dc02340018072001403d8039000a00dc0008069003a00645f2843700b100660008069003a07941708a76800b0064736804d007200ec00c8005000201a400e80430c2610dc02a401980760004034801d0032024c5574019951a00160028a5500520064001800100d2007400d80271cda00e40348a1d14ed006e01c800100d200747368be3086e28745c74019800a00643f1802915e201a400e800100320ebc5f5401997d20004034801d00522bbc0aa8058800b020c0228018800300e40008005006e2952002c039000200143ac884f11b6212c7c5802900d2007400f88a900362bc45f58061022e183c2a085dd1ffe)) (q (ReplayFast.packedGroup 3 0x3e03e863307d241cc444893d006900360128a88801700140048733015a00041a680070006069c49b82e105be00342de807d0016003c00e400d9c6e0012005c01f0052053c06c885910b6213440480f500610026002851f0cb60004002851f00121d0c240803e8013001c0028001034e147c16f80090d4610c4005811f20b211d432d400b802618ec05c80fb08ea3ce2004c73d000a147c004800b0cb500260028001069a147c16f905909fe002408f8a3e8017001400085bd0e7a001c0d3834d0a3e24dc170843f001614c46738037054602ec3368a190f16003400b814101a6017200bc3f103ae0f2c44c832d229e) (q (ReplayFast.packedGroup 1 0x24dc28f8001069a069c003800300121c8c39980ad001614c408f80e306b2180c006800f005a29f2007c0030502003c5248abb01a22b345608117004d) (ReplayFast.packedGroup 0 0x28003002a000400840058a3e0012001d07f0009000616f82e1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32104 : (runProg 6 (evenMask 217) (s32104,get4 s32104 0) p32104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32104 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z747,Z4616,Z747,Z747⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5868 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2328 109),Z6842,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3527,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),(R (R Z4814 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,Z6142,Z1852,Z1852⟩,⟨(R u113 Z2521 113),(R Z7195 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3765,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1323,(R Z5086 u84 84),Z1323,Z1323⟩,⟨(R u103 Z2027 103),Z6368,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2744,Z7492,Z2744,Z2744⟩⟩,⟨⟨Z564,(R (R (R Z4046 u8 8) u72 72) u127 127),Z564,Z564⟩,⟨(R u60 Z1431 60),(R Z5410 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2224,Z6596,Z2224,Z2224⟩,⟨(R u60 Z3005 60),Z7844,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z793,(R (R Z4738 u8 8) u72 72),Z793,Z793⟩,⟨Z1749,Z5990,Z1749,Z1749⟩,⟨(R u109 Z2361 109),Z6918,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3595,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1124 88),(R (R Z4854 u8 8) u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1868,Z6206,Z1868,Z1868⟩,⟨(R u113 Z2553 113),Z7285,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z482,Z3823,Z482,Z482⟩,⟨Z1347,Z5223,Z1347,Z1347⟩,⟨(R u120 Z2070 120),Z6418,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2785,Z7524,Z2785,Z2785⟩⟩,⟨⟨Z581,Z4139,Z581,Z581⟩,⟨(R u93 Z1485 93),Z5537,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2248 60),Z6648,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3424,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z904,(R (R Z4761 u8 8) u72 72),Z904,Z904⟩,⟨(R u103 Z1798 103),Z6032,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u109 Z2421 109),Z6957,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z257,Z3651,Z257,Z257⟩,⟨(R Z1170 u24 24),(R (R (R Z4888 u8 8) u72 72) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1943,Z6270,Z1943,Z1943⟩,⟨(R u49 Z2591 49),Z7346,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z508,(R (R Z3978 u8 8) u72 72),Z508,Z508⟩,⟨Z1382,(R Z5312 u127 127),Z1382,Z1382⟩,⟨Z2159,Z6506,Z2159,Z2159⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7549,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z611,Z4229,Z611,Z611⟩,⟨(R u29 Z1505 29),Z5666,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2277,Z6684,Z2277,Z2277⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u84 84),(R (R (R Z4783 u8 8) u72 72) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1831,Z6080,Z1831,Z1831⟩,⟨(R u49 Z2493 49),(R Z7080 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3716,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4974,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1974,(R Z6322 u80 80),Z1974,Z1974⟩,⟨(R u60 Z2643 60),(R Z7438 u80 80),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z539,(R (R Z4007 u8 8) u72 72),Z539,Z539⟩,⟨Z1408,(R (R Z5372 u84 84) u127 127),Z1408,Z1408⟩,⟨Z2187,Z6550,Z2187,Z2187⟩,⟨Z2953,Z7735,Z2953,Z2953⟩⟩,⟨⟨Z693,Z4447,Z693,Z693⟩,⟨(R u29 Z1556 29),(R Z5752 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2306 45),(R Z6786 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z772 u80 80),Z4667,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2333 45),Z6856,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z161,Z3540,Z161,Z161⟩,⟨Z1091,(R (R Z4824 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1856,Z6152,Z1856,Z1856⟩,⟨(R u49 Z2525 49),Z7204,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3774,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z5148,Z1330,Z1330⟩,⟨Z2041,Z6375,Z2041,Z2041⟩,⟨(R Z2757 u56 56),Z7496,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z568,Z4071,Z568,Z568⟩,⟨Z1445,Z5433,Z1445,Z1445⟩,⟨Z2236,Z6610,Z2236,Z2236⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z802 u8 8),(R (R Z4744 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1759,Z6000,Z1759,Z1759⟩,⟨(R u109 Z2365 109),(R Z6939 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1133 88),(R (R Z4861 u8 8) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6214,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2557 113),(R Z7300 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z489,Z3841,Z489,Z489⟩,⟨Z1353,Z5253,Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z6426,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7532,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z585,Z4155,Z585,Z585⟩,⟨(R u93 Z1489 93),(R Z5580 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2253,Z6660,Z2253,Z2253⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z931 u84 84),(R (R (R Z4767 u8 8) u72 72) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1819,Z6050,Z1819,Z1819⟩,⟨(R u64 Z2452 64),Z6995,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z270 u8 8),Z3672,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1179 88),(R (R Z4896 u8 8) u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1951,Z6284,Z1951,Z1951⟩,⟨(R u113 Z2605 113),(R Z7401 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z512,(R (R Z3983 u8 8) u72 72),Z512,Z512⟩,⟨Z1388,(R Z5335 u84 84),Z1388,Z1388⟩,⟨Z2171,Z6514,Z2171,Z2171⟩,⟨(R u49 Z2902 49),Z7555,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4275 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1510 29),Z5693,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2286,Z6704,Z2286,Z2286⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,(R (R (R Z4790 u8 8) u72 72) u84 84),Z992,Z992⟩,⟨Z1835,Z6092,Z1835,Z1835⟩,⟨(R u113 Z2506 113),Z7086,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3725,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1260 29),(R Z5011 u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2007 103),(R Z6332 u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2666 120),(R Z7459 u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z546,(R (R Z4014 u8 8) u72 72),Z546,Z546⟩,⟨Z1412,(R Z5377 u84 84),Z1412,Z1412⟩,⟨Z2198,Z6560,Z2198,Z2198⟩,⟨Z2965,Z7748,Z2965,Z2965⟩⟩,⟨⟨Z714,Z4527,Z714,Z714⟩,⟨(R u29 Z1568 29),Z5772,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2315 109),Z6795,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z778,(R Z4689 u127 127),Z778,Z778⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5966,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2337 45),Z6866,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z165,Z3570,Z165,Z165⟩,⟨Z1113,(R (R Z4831 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1860,(R Z6175 u80 80),Z1860,Z1860⟩,⟨(R u49 Z2529 49),Z7208,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3800,Z459,Z459⟩,⟨Z1336,(R Z5156 u127 127),Z1336,Z1336⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6390,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u120 Z2771 120),Z7514,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z572,Z4095,Z572,Z572⟩,⟨(R (R Z1464 u84 84) u124 124),Z5467,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2240,Z6624,Z2240,Z2240⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4750 u8 8) u72 72) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,Z6008,Z1763,Z1763⟩,⟨(R u45 Z2386 45),Z6946,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3637,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,(R (R (R Z4867 u8 8) u72 72) u127 127),Z1138,Z1138⟩,⟨Z1925,Z6226,Z1925,Z1925⟩,⟨(R u49 Z2577 49),Z7310,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z497,Z3866,Z497,Z497⟩,⟨Z1357,Z5275,Z1357,Z1357⟩,⟨Z2138,Z6436,Z2138,Z2138⟩,⟨(R u120 Z2869 120),Z7540,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z594,Z4183,Z594,Z594⟩,⟨(R u93 Z1495 93),Z5608,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2258 60),Z6668,(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R (R Z4772 u8 8) u72 72),Z936,Z936⟩,⟨Z1823,Z6067,Z1823,Z1823⟩,⟨Z2457,Z7016,Z2457,Z2457⟩⟩,⟨⟨Z290,Z3690,Z290,Z290⟩,⟨Z1186,Z4919,Z1186,Z1186⟩,⟨Z1962,(R Z6300 u80 80),Z1962,Z1962⟩,⟨(R u113 Z2615 113),(R Z7405 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z520,(R (R (R Z3988 u8 8) u72 72) u84 84),Z520,Z520⟩,⟨Z1392,(R Z5353 u84 84),Z1392,Z1392⟩,⟨Z2178,Z6528,Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7592,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4292 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),Z5712,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2292 u124 124),Z6725,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R (R (R (R Z4798 u8 8) u72 72) u84 84) u127 127),Z999,Z999⟩,⟨Z1843,Z6114,Z1843,Z1843⟩,⟨(R u113 Z2510 113),Z7090,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z340,Z3737,Z340,Z340⟩,⟨(R u93 Z1293 93),(R Z5020 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2015 103),(R Z6342 u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2708 113),(R Z7472 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z555,(R (R Z4027 u8 8) u72 72),Z555,Z555⟩,⟨(R u60 Z1417 60),(R Z5384 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2211,Z6574,Z2211,Z2211⟩,⟨Z2990,Z7770,Z2990,Z2990⟩⟩,⟨⟨(R Z720 u80 80),Z4553,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5778 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2319 109),Z6807,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z784,(R (R Z4733 u8 8) u72 72),Z784,Z784⟩,⟨Z1734,Z5978,Z1734,Z1734⟩,⟨(R u109 Z2357 109),(R Z6902 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z182,Z3589,Z182,Z182⟩,⟨(R Z1118 u24 24),(R (R Z4839 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1864,Z6192,Z1864,Z1864⟩,⟨(R u113 Z2549 113),Z7263,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z475,Z3816,Z475,Z475⟩,⟨Z1343,(R Z5202 u84 84),Z1343,Z1343⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6410,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u120 Z2775 120),Z7518,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z577,(R Z4119 u127 127),Z577,Z577⟩,⟨(R u29 Z1473 29),Z5501,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,Z6636,Z2244,Z2244⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3415,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4755 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z6018,Z1789,Z1789⟩,⟨(R u109 Z2409 109),Z6951,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,(R (R Z4874 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1935,Z6242,Z1935,Z1935⟩,⟨(R u49 Z2587 49),Z7314,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z503,Z3878,Z503,Z503⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨Z2152,Z6496,Z2152,Z2152⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7544,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z601,Z4211,Z601,Z601⟩,⟨(R u93 Z1499 93),Z5645,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2270,Z6680,Z2270,Z2270⟩,(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3462,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,(R (R Z4777 u8 8) u72 72),Z960,Z960⟩,⟨Z1827,Z6074,Z1827,Z1827⟩,⟨(R (R Z2485 u80 80) u128 128),Z7039,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z295 u72 72),Z3708,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1200,(R Z4939 u84 84),Z1200,Z1200⟩,⟨Z1969,(R Z6310 u80 80),Z1969,Z1969⟩,⟨Z2628,(R Z7409 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z533,(R (R Z3994 u8 8) u72 72),Z533,Z533⟩,⟨Z1396,(R (R Z5362 u84 84) u127 127),Z1396,Z1396⟩,⟨Z2183,Z6542,Z2183,Z2183⟩,⟨Z2946,Z7630,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4331,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5737 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2298 45),Z6757,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3510,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,(R (R Z4806 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1848,Z6130,Z1848,Z1848⟩,⟨(R u113 Z2514 113),Z7174,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3756,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1315,(R Z5057 u84 84),Z1315,Z1315⟩,⟨(R u103 Z2022 103),Z6351,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2731,(R Z7484 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z560,(R (R Z4042 u8 8) u72 72),Z560,Z560⟩,⟨(R u60 Z1423 60),(R Z5397 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2219,Z6582,Z2219,Z2219⟩,⟨(R Z2995 u124 124),Z7810,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z729,Z4583,Z729,Z729⟩,⟨(R u64 Z1625 64),Z5838,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2323 109),Z6833,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z748,(R Z4620 u127 127),Z748,Z748⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5935,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2329,Z6843,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z130 65),Z3530,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z6146,Z1853,Z1853⟩,⟨Z2522,(R Z7199 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z429,Z3767,Z429,Z429⟩,⟨Z1327,(R (R Z5087 u84 84) u127 127),Z1327,Z1327⟩,⟨(R u103 Z2028 103),Z6370,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2754,Z7493,Z2754,Z2754⟩⟩,⟨⟨Z565,(R (R (R Z4047 u8 8) u72 72) u127 127),Z565,Z565⟩,⟨(R u60 Z1433 60),(R (R Z5411 u84 84) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2225,Z6604,Z2225,Z2225⟩,⟨(R u60 Z3006 60),Z7846,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z796,(R (R Z4739 u8 8) u72 72),Z796,Z796⟩,⟨Z1750,Z5992,Z1750,Z1750⟩,⟨(R u109 Z2362 109),(R Z6932 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3596,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1125 88),(R (R Z4857 u8 8) u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1869,Z6208,Z1869,Z1869⟩,⟨(R u113 Z2554 113),Z7290,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z483,Z3824,Z483,Z483⟩,⟨Z1348,Z5235,Z1348,Z1348⟩,⟨(R u120 Z2073 120),Z6420,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2787,Z7525,Z2787,Z2787⟩⟩,⟨⟨Z582,Z4143,Z582,Z582⟩,⟨(R u93 Z1486 93),Z5540,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2249,Z6654,Z2249,Z2249⟩,(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3425,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,(R (R Z4762 u8 8) u72 72),Z906,Z906⟩,⟨(R u103 Z1808 103),Z6036,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6960,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z267,Z3658,Z267,Z267⟩,⟨(R Z1172 u24 24),(R (R Z4889 u8 8) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1945,Z6272,Z1945,Z1945⟩,⟨(R u113 Z2602 113),Z7390,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z509,(R (R Z3979 u8 8) u72 72),Z509,Z509⟩,⟨Z1383,(R Z5317 u84 84),Z1383,Z1383⟩,⟨Z2160,Z6508,Z2160,Z2160⟩,⟨(R (R u120 Z2887 120) u128 128),Z7550,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z4231,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z5667,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2279,Z6692,Z2279,Z2279⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z986 u84 84),(R (R (R Z4784 u8 8) u72 72) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1832,Z6082,Z1832,Z1832⟩,⟨(R u49 Z2494 49),Z7082,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z300,Z3718,Z300,Z300⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z4981,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1975,(R Z6326 u80 80),Z1975,Z1975⟩,⟨(R u60 Z2648 60),(R Z7441 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z543,(R (R Z4008 u8 8) u72 72),Z543,Z543⟩,⟨Z1409,(R Z5373 u84 84),Z1409,Z1409⟩,⟨Z2188,Z6552,Z2188,Z2188⟩,⟨(R u60 Z2958 60),Z7739,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z694,Z4475,Z694,Z694⟩,⟨(R u29 Z1564 29),Z5754,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2312 45),(R Z6787 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z773 u80 80),Z4668,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5960,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2334 45),Z6857,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3564,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1095,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1095,Z1095⟩,⟨Z1857,Z6158,Z1857,Z1857⟩,⟨(R u49 Z2526 49),Z7205,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3793,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1331,Z5150,Z1331,Z1331⟩,⟨(R (R Z2051 u39 39) u56 56),Z6378,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u120 Z2762 120),Z7499,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z569,Z4083,Z569,Z569⟩,⟨Z1451,(R Z5442 u127 127),Z1451,Z1451⟩,⟨Z2237,Z6612,Z2237,Z2237⟩,(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z803 u8 8),(R (R Z4745 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1760,Z6002,Z1760,Z1760⟩,⟨Z2382,(R Z6940 u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1134 88),(R (R Z4862 u8 8) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6216,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2558 113),(R Z7305 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,⟨Z1354,(R Z5267 u127 127),Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z6428,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7533,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z588,Z4163,Z588,Z588⟩,⟨(R u93 Z1491 93),(R Z5586 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2254 60),Z6662,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u84 84),(R (R (R Z4768 u8 8) u72 72) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1820,Z6052,Z1820,Z1820⟩,⟨Z2453,Z7003,Z2453,Z2453⟩⟩,⟨⟨(R Z273 u8 8),Z3674,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u88 Z1180 88),(R (R (R Z4897 u8 8) u72 72) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1954,Z6286,Z1954,Z1954⟩,⟨(R u113 Z2612 113),(R Z7402 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z515,(R (R Z3984 u8 8) u72 72),Z515,Z515⟩,⟨Z1389,(R Z5342 u84 84),Z1389,Z1389⟩,⟨Z2173,Z6516,Z2173,Z2173⟩,⟨Z2916,Z7559,Z2916,Z2916⟩⟩,⟨⟨(R Z617 u80 80),(R Z4276 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1527 93),Z5700,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2289 u124 124),Z6714,(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z993,(R (R (R Z4792 u8 8) u72 72) u84 84),Z993,Z993⟩,⟨Z1836,Z6094,Z1836,Z1836⟩,⟨(R u113 Z2507 113),Z7087,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3729,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1281 93),Z5014,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2008 103),(R Z6336 u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7466 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z548,(R (R Z4015 u8 8) u72 72),Z548,Z548⟩,⟨Z1413,(R Z5380 u84 84),Z1413,Z1413⟩,⟨Z2199,Z6562,Z2199,Z2199⟩,⟨Z2978,Z7751,Z2978,Z2978⟩⟩,⟨⟨Z715,Z4531,Z715,Z715⟩,⟨(R u29 Z1569 29),(R Z5773 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2316 109),Z6798,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z780,(R Z4691 u127 127),Z780,Z780⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨(R u45 Z2338 45),Z6876,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3574,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1114,(R (R Z4833 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1861,Z6178,Z1861,Z1861⟩,⟨(R u49 Z2530 49),Z7209,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z466,Z3810,Z466,Z466⟩,⟨Z1337,(R Z5195 u84 84),Z1337,Z1337⟩,⟨(R (R Z2056 u8 8) u56 56),Z6394,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2772 120),Z7515,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z573,Z4099,Z573,Z573⟩,⟨(R (R Z1465 u84 84) u124 124),Z5471,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2241,Z6630,Z2241,Z2241⟩,(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3410,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4751 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z6010,Z1765,Z1765⟩,⟨(R u45 Z2394 45),Z6948,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,(R (R Z4869 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1928,Z6228,Z1928,Z1928⟩,⟨(R u49 Z2578 49),Z7311,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z498,Z3868,Z498,Z498⟩,⟨Z1358,(R Z5276 u127 127),Z1358,Z1358⟩,⟨Z2145,Z6438,Z2145,Z2145⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7541,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z595,(R Z4187 u127 127),Z595,Z595⟩,⟨(R u93 Z1496 93),Z5610,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2261 60),Z6674,(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,(R (R Z4773 u8 8) u72 72),Z941,Z941⟩,⟨Z1824,Z6068,Z1824,Z1824⟩,⟨(R Z2482 u128 128),Z7019,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z291,Z3691,Z291,Z291⟩,⟨Z1187,Z4925,Z1187,Z1187⟩,⟨Z1963,(R Z6306 u80 80),Z1963,Z1963⟩,⟨(R u113 Z2616 113),(R Z7406 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z522,(R (R Z3990 u8 8) u72 72),Z522,Z522⟩,⟨Z1393,(R Z5354 u84 84),Z1393,Z1393⟩,⟨Z2180,Z6534,Z2180,Z2180⟩,⟨(R u113 Z2933 113),Z7612,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4308 u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1531 93),Z5715,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2293 u124 124),Z6726,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3503,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,(R (R Z4799 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1845,Z6118,Z1845,Z1845⟩,⟨(R u113 Z2511 113),Z7092,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3738,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1304,Z5036,Z1304,Z1304⟩,⟨(R u103 Z2016 103),(R Z6343 u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2713 113),(R Z7476 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z556,(R (R Z4030 u8 8) u72 72),Z556,Z556⟩,⟨(R u60 Z1420 60),(R Z5385 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2212,Z6576,Z2212,Z2212⟩,⟨Z2991,Z7789,Z2991,Z2991⟩⟩,⟨⟨(R Z721 u80 80),Z4554,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5788 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2320 109),Z6811,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3366,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,(R (R Z4734 u8 8) u72 72),Z787,Z787⟩,⟨Z1735,Z5980,Z1735,Z1735⟩,⟨(R u109 Z2358 109),Z6903,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3591,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1119 u24 24),(R (R Z4844 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1865,Z6196,Z1865,Z1865⟩,⟨(R u113 Z2550 113),Z7275,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z478,Z3818,Z478,Z478⟩,⟨Z1344,(R Z5203 u84 84),Z1344,Z1344⟩,⟨(R u103 Z2061 103),Z6412,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 Z2776 120),Z7520,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z578,Z4123,Z578,Z578⟩,⟨(R u29 Z1477 29),(R Z5508 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2245 60),Z6640,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4756 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),Z6020,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6952,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z244,Z3645,Z244,Z244⟩,⟨Z1165,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1165,Z1165⟩,⟨Z1936,Z6252,Z1936,Z1936⟩,⟨(R u49 Z2588 49),Z7315,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z504,Z3881,Z504,Z504⟩,⟨Z1369,(R Z5297 u127 127),Z1369,Z1369⟩,⟨Z2156,Z6498,Z2156,Z2156⟩,⟨(R u120 Z2878 120),Z7546,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z605,Z4213,Z605,Z605⟩,⟨Z1500,(R Z5646 u127 127),Z1500,Z1500⟩,⟨Z2272,Z6681,Z2272,Z2272⟩,(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨⟨Z88,Z3463,Z88,Z88⟩,⟨Z962,(R (R Z4778 u8 8) u72 72),Z962,Z962⟩,⟨Z1828,Z6075,Z1828,Z1828⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7053 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z296 u72 72),Z3710,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 Z1229 88),(R Z4940 u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1971,(R Z6312 u80 80),Z1971,Z1971⟩,⟨(R u60 Z2636 60),(R Z7417 u80 80),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z534,(R (R Z3998 u8 8) u72 72),Z534,Z534⟩,⟨Z1403,(R Z5363 u84 84),Z1403,Z1403⟩,⟨Z2184,Z6544,Z2184,Z2184⟩,⟨(R u60 Z2947 60),Z7715,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4345,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5742 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2299 45),(R Z6779 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1010 u24 24),(R (R Z4808 u8 8) u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1849,Z6132,Z1849,Z1849⟩,⟨(R u113 Z2515 113),(R Z7188 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3758,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1318,Z5061,Z1318,Z1318⟩,⟨(R u103 Z2024 103),Z6358,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2734,(R Z7486 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z561,(R (R Z4043 u8 8) u72 72),Z561,Z561⟩,⟨Z1424,(R Z5401 u84 84),Z1424,Z1424⟩,⟨Z2220,Z6584,Z2220,Z2220⟩,⟨(R Z2996 u124 124),Z7824,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z733,Z4593,Z733,Z733⟩,⟨(R Z1627 u24 24),Z5841,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2324 109),Z6839,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z767,Z4649,Z767,Z767⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5954,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2330 45),Z6848,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z141,Z3531,Z141,Z141⟩,⟨(R u93 Z1077 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z6148,Z1854,Z1854⟩,⟨(R u49 Z2523 49),(R Z7200 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3769,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,Z5117,Z1328,Z1328⟩,⟨(R u103 Z2029 103),Z6372,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2755 u56 56),Z7494,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z566,(R (R (R Z4048 u8 8) u72 72) u127 127),Z566,Z566⟩,⟨Z1440,(R (R Z5417 u84 84) u127 127),Z1440,Z1440⟩,⟨Z2233,Z6606,Z2233,Z2233⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3378,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z798 u8 8),(R (R Z4740 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1753,Z5994,Z1753,Z1753⟩,⟨(R u109 Z2363 109),(R Z6933 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3613,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1131,(R (R (R Z4858 u8 8) u72 72) u127 127),Z1131,Z1131⟩,⟨Z1870,Z6210,Z1870,Z1870⟩,⟨(R u113 Z2555 113),(R Z7293 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z485,Z3825,Z485,Z485⟩,⟨Z1349,Z5248,Z1349,Z1349⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨(R (R Z2808 u39 39) u56 56),Z7526,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z583,Z4147,Z583,Z583⟩,⟨(R u93 Z1487 93),Z5544,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2250 60),Z6656,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3427,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,(R (R Z4763 u8 8) u72 72),Z907,Z907⟩,⟨Z1815,(R Z6044 u80 80),Z1815,Z1815⟩,⟨Z2435,Z6966,Z2435,Z2435⟩⟩,⟨⟨(R Z268 u8 8),Z3660,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u88 Z1175 88),(R (R Z4892 u8 8) u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1946,Z6274,Z1946,Z1946⟩,⟨(R u113 Z2603 113),(R Z7398 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z510,(R (R Z3980 u8 8) u72 72),Z510,Z510⟩,⟨Z1384,(R Z5322 u84 84),Z1384,Z1384⟩,⟨Z2162,Z6510,Z2162,Z2162⟩,⟨Z2893,Z7552,Z2893,Z2893⟩⟩,⟨⟨(R Z613 u80 80),Z4247,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1508 29),Z5670,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2281,Z6696,Z2281,Z2281⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z988,(R (R (R Z4785 u8 8) u72 72) u84 84),Z988,Z988⟩,⟨Z1833,Z6084,Z1833,Z1833⟩,⟨(R u49 Z2497 49),Z7084,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z314,Z3719,Z314,Z314⟩,⟨Z1254,Z4985,Z1254,Z1254⟩,⟨Z1976,(R Z6328 u80 80),Z1976,Z1976⟩,⟨(R Z2651 u56 56),(R Z7442 u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z544,(R (R Z4010 u8 8) u72 72),Z544,Z544⟩,⟨Z1410,(R Z5375 u84 84),Z1410,Z1410⟩,⟨Z2189,Z6556,Z2189,Z2189⟩,⟨(R u60 Z2959 60),Z7741,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z695,Z4491,Z695,Z695⟩,⟨(R u29 Z1565 29),Z5759,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2313 109),(R Z6791 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3339,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z774 u80 80),(R Z4671 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5962,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2335 45),Z6858,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3566,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1101,(R (R Z4828 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1858,Z6160,Z1858,Z1858⟩,⟨(R u49 Z2527 49),Z7206,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3794,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,Z5152,Z1333,Z1333⟩,⟨(R (R Z2052 u8 8) u39 39),Z6382,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u120 Z2763 120),Z7512,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z570,Z4084,Z570,Z570⟩,⟨(R (R Z1461 u84 84) u124 124),Z5459,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2238,Z6616,Z2238,Z2238⟩,(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4746 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z6004,Z1761,Z1761⟩,⟨(R u45 Z2383 45),(R Z6943 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3633,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1135 88),(R (R Z4863 u8 8) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6220,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2575,Z7307,Z2575,Z2575⟩⟩,⟨⟨Z492,Z3858,Z492,Z492⟩,⟨Z1355,Z5271,Z1355,Z1355⟩,⟨Z2133,Z6430,Z2133,Z2133⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7536,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z591,Z4165,Z591,Z591⟩,⟨(R u93 Z1492 93),Z5603,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2256 60),Z6664,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u84 84),(R (R Z4769 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1821,Z6060,Z1821,Z1821⟩,⟨(R u64 Z2454 64),Z7010,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z281,Z3675,Z281,Z281⟩,⟨(R u88 Z1181 88),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1957,(R Z6294 u80 80),Z1957,Z1957⟩,⟨(R u113 Z2613 113),(R Z7403 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z518,(R (R (R Z3985 u8 8) u72 72) u84 84),Z518,Z518⟩,⟨Z1390,(R Z5343 u84 84),Z1390,Z1390⟩,⟨Z2176,Z6520,Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z7582,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,(R Z4280 u84 84),Z618,Z618⟩,⟨(R u93 Z1528 93),(R Z5701 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2290,Z6721,Z2290,Z2290⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z997,(R (R (R Z4794 u8 8) u72 72) u84 84),Z997,Z997⟩,⟨Z1837,Z6095,Z1837,Z1837⟩,⟨(R u113 Z2508 113),Z7088,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3733,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),Z5015,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2009 103),(R Z6340 u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2681,(R Z7468 u80 80),Z2681,Z2681⟩⟩,⟨⟨Z550,(R (R Z4016 u8 8) u72 72),Z550,Z550⟩,⟨Z1415,(R (R Z5381 u84 84) u127 127),Z1415,Z1415⟩,⟨Z2209,Z6564,Z2209,Z2209⟩,⟨Z2979,Z7754,Z2979,Z2979⟩⟩,⟨⟨(R Z718 u80 80),Z4547,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1580 93),Z5774,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2317 109),Z6799,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z781,(R Z4731 u127 127),Z781,Z781⟩,⟨Z1723,(R Z5970 u80 80),Z1723,Z1723⟩,⟨(R u45 Z2339 45),Z6887,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3575,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1116 u24 24),(R (R (R Z4837 u8 8) u72 72) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1862,Z6182,Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z7210,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z471,Z3811,Z471,Z471⟩,⟨Z1341,(R Z5196 u84 84),Z1341,Z1341⟩,⟨(R u103 Z2057 103),Z6406,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u120 Z2773 120),Z7516,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z574,Z4100,Z574,Z574⟩,⟨(R u29 Z1470 29),Z5474,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2242,Z6632,Z2242,Z2242⟩,(R Z3051 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4752 u8 8) u72 72) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u39 39),Z6012,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u45 Z2395 45),Z6949,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,(R (R Z4870 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1930,(R Z6236 u80 80),Z1930,Z1930⟩,⟨(R u49 Z2579 49),Z7312,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z501,Z3875,Z501,Z501⟩,⟨Z1359,Z5292,Z1359,Z1359⟩,⟨Z2150,Z6440,Z2150,Z2150⟩,⟨(R u120 Z2872 120),Z7542,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z599,Z4203,Z599,Z599⟩,⟨(R u93 Z1497 93),Z5615,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2264,Z6676,Z2264,Z2264⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z957,(R (R Z4774 u8 8) u72 72),Z957,Z957⟩,⟨Z1825,Z6072,Z1825,Z1825⟩,⟨(R Z2483 u80 80),Z7022,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z293,Z3696,Z293,Z293⟩,⟨Z1190,Z4931,Z1190,Z1190⟩,⟨Z1966,(R Z6308 u80 80),Z1966,Z1966⟩,⟨(R u113 Z2617 113),(R Z7407 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z528,(R (R Z3991 u8 8) u72 72),Z528,Z528⟩,⟨Z1394,(R Z5357 u84 84),Z1394,Z1394⟩,⟨Z2181,Z6536,Z2181,Z2181⟩,⟨(R u113 Z2934 113),Z7615,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4311 u84 84) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5716 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2294 u124 124),(R Z6749 u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3505,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R (R Z4800 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1846,Z6120,Z1846,Z1846⟩,⟨(R u113 Z2512 113),Z7093,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z343,Z3739,Z343,Z343⟩,⟨Z1307,Z5037,Z1307,Z1307⟩,⟨(R u103 Z2020 103),(R Z6344 u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2714 113),(R Z7477 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z557,(R (R Z4031 u8 8) u72 72),Z557,Z557⟩,⟨Z1421,(R Z5388 u84 84),Z1421,Z1421⟩,⟨Z2215,Z6578,Z2215,Z2215⟩,⟨(R Z2993 u124 124),Z7797,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z722,Z4555,Z722,Z722⟩,⟨(R u93 Z1591 93),Z5797,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2321 109),Z6812,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z789,(R (R (R Z4735 u8 8) u72 72) u84 84),Z789,Z789⟩,⟨Z1736,Z5986,Z1736,Z1736⟩,⟨(R u109 Z2359 109),Z6904,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3593,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1121 u24 24),(R (R (R Z4848 u8 8) u72 72) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1866,Z6200,Z1866,Z1866⟩,⟨(R u113 Z2551 113),Z7280,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z480,Z3820,Z480,Z480⟩,⟨Z1345,(R (R Z5207 u84 84) u127 127),Z1345,Z1345⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6414,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2778,Z7522,Z2778,Z2778⟩⟩,⟨⟨Z579,(R Z4127 u84 84),Z579,Z579⟩,⟨(R u29 Z1483 29),Z5516,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2246,Z6642,Z2246,Z2246⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R (R Z4757 u8 8) u72 72),Z883,Z883⟩,⟨(R u103 Z1796 103),Z6022,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2412 109),Z6953,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z247,Z3647,Z247,Z247⟩,⟨Z1166,(R (R Z4884 u8 8) u72 72),Z1166,Z1166⟩,⟨Z1937,Z6264,Z1937,Z1937⟩,⟨(R u49 Z2589 49),Z7317,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z506,Z3884,Z506,Z506⟩,⟨Z1370,Z5298,Z1370,Z1370⟩,⟨Z2157,Z6500,Z2157,Z2157⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7547,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z606,Z4215,Z606,Z606⟩,⟨(R u29 Z1502 29),Z5653,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,Z6682,Z2273,Z2273⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z983 u84 84),(R (R Z4779 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1829,Z6076,Z1829,Z1829⟩,⟨(R (R Z2487 u80 80) u128 128),Z7054,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z297 u72 72),Z3712,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4942 u84 84),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1972,(R Z6314 u80 80),Z1972,Z1972⟩,⟨(R u60 Z2637 60),(R Z7421 u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z536,(R (R Z4003 u8 8) u72 72),Z536,Z536⟩,⟨Z1406,(R Z5368 u84 84),Z1406,Z1406⟩,⟨Z2185,Z6546,Z2185,Z2185⟩,⟨(R u60 Z2949 60),Z7725,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z671,Z4347,Z671,Z671⟩,⟨(R u93 Z1536 93),Z5745,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2302 45),(R Z6780 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3514,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1013,(R (R Z4811 u8 8) u72 72),Z1013,Z1013⟩,⟨Z1850,Z6136,Z1850,Z1850⟩,⟨(R u113 Z2516 113),(R Z7191 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z406,Z3759,Z406,Z406⟩,⟨Z1321,(R Z5076 u84 84),Z1321,Z1321⟩,⟨(R u103 Z2025 103),Z6362,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2742,Z7490,Z2742,Z2742⟩⟩,⟨⟨Z562,(R (R Z4044 u8 8) u72 72),Z562,Z562⟩,⟨(R u60 Z1428 60),(R Z5403 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2222,Z6588,Z2222,Z2222⟩,⟨(R Z2998 u124 124),Z7825,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z741,Z4599,Z741,Z741⟩,⟨(R u88 Z1637 88),Z5845,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2325 109),Z6840,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z771 u80 80),Z4651,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5956,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2331 45),Z6850,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z155,Z3533,Z155,Z155⟩,⟨(R u93 Z1082 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1855,Z6150,Z1855,Z1855⟩,⟨(R u49 Z2524 49),Z7202,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,(R Z5147 u127 127),Z1329,Z1329⟩,⟨Z2030,Z6374,Z2030,Z2030⟩,⟨(R Z2756 u56 56),Z7495,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z567,Z4051,Z567,Z567⟩,⟨Z1442,Z5426,Z1442,Z1442⟩,⟨Z2235,Z6608,Z2235,Z2235⟩,Z3015⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3380,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z799 u8 8),(R (R Z4741 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1756,Z5996,Z1756,Z1756⟩,⟨(R u109 Z2364 109),(R Z6935 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z194,Z3615,Z194,Z194⟩,⟨(R u88 Z1132 88),(R (R Z4859 u8 8) u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1871,Z6212,Z1871,Z1871⟩,⟨(R u113 Z2556 113),(R Z7298 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z486,Z3830,Z486,Z486⟩,⟨Z1351,Z5252,Z1351,Z1351⟩,⟨(R u45 Z2084 45),Z6424,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7531,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z584,Z4151,Z584,Z584⟩,⟨(R u93 Z1488 93),Z5579,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2252 60),Z6658,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3430,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z930 u84 84),(R (R Z4766 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨(R u64 Z2443 64),Z6990,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨(R Z269 u8 8),Z3671,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1177 88),(R (R (R Z4893 u8 8) u72 72) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,Z6280,Z1948,Z1948⟩,⟨(R u113 Z2604 113),(R Z7400 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z511,(R (R Z3982 u8 8) u72 72),Z511,Z511⟩,⟨Z1385,(R Z5328 u84 84),Z1385,Z1385⟩,⟨Z2164,Z6512,Z2164,Z2164⟩,⟨(R u49 Z2895 49),Z7553,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4251 u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5671 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2283,Z6701,Z2283,Z2283⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,(R (R (R Z4789 u8 8) u72 72) u84 84),Z991,Z991⟩,⟨Z1834,Z6091,Z1834,Z1834⟩,⟨(R u49 Z2505 49),Z7085,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3724,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1255 29),Z4992,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2004 103),(R Z6330 u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2660 120),(R Z7451 u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z545,(R (R Z4012 u8 8) u72 72),Z545,Z545⟩,⟨Z1411,(R Z5376 u84 84),Z1411,Z1411⟩,⟨Z2197,Z6558,Z2197,Z2197⟩,⟨(R u60 Z2962 60),Z7742,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z696,Z4515,Z696,Z696⟩,⟨(R u29 Z1567 29),(R Z5760 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2314 109),Z6793,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z776,Z4687,Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5964,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2336 45),Z6863,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3568,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1102,(R (R Z4829 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1859,(R Z6174 u80 80),Z1859,Z1859⟩,⟨(R u49 Z2528 49),Z7207,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3799,Z455,Z455⟩,⟨Z1335,Z5155,Z1335,Z1335⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6386,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u120 Z2764 120),Z7513,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z571,Z4087,Z571,Z571⟩,⟨(R (R Z1463 u84 84) u124 124),Z5466,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2239,Z6620,Z2239,Z2239⟩,(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3386,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4749 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,Z6006,Z1762,Z1762⟩,⟨(R u45 Z2385 45),(R Z6944 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z218,Z3635,Z218,Z218⟩,⟨(R u88 Z1137 88),(R (R Z4866 u8 8) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1924,Z6224,Z1924,Z1924⟩,⟨(R u49 Z2576 49),Z7309,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z496,Z3861,Z496,Z496⟩,⟨Z1356,Z5272,Z1356,Z1356⟩,⟨Z2136,Z6432,Z2136,Z2136⟩,⟨(R u120 Z2867 120),Z7539,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z593,Z4167,Z593,Z593⟩,⟨(R u93 Z1494 93),(R Z5607 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2257,Z6666,Z2257,Z2257⟩,(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,(R (R Z4771 u8 8) u72 72),Z934,Z934⟩,⟨Z1822,Z6064,Z1822,Z1822⟩,⟨(R u64 Z2455 64),Z7011,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z282,Z3689,Z282,Z282⟩,⟨(R u88 Z1184 88),Z4911,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1961,(R Z6298 u80 80),Z1961,Z1961⟩,⟨(R u113 Z2614 113),(R Z7404 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z519,(R (R (R Z3986 u8 8) u72 72) u84 84),Z519,Z519⟩,⟨Z1391,(R Z5345 u84 84),Z1391,Z1391⟩,⟨Z2177,Z6524,Z2177,Z2177⟩,⟨(R u113 Z2927 113),Z7586,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4288 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z5711,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2291 u124 124),Z6723,(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z998,(R (R (R Z4797 u8 8) u72 72) u84 84),Z998,Z998⟩,⟨Z1838,Z6102,Z1838,Z1838⟩,⟨(R u113 Z2509 113),Z7089,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3735,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),Z5019,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2010 103),(R Z6341 u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2682 49),(R Z7471 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z551,(R (R Z4023 u8 8) u72 72),Z551,Z551⟩,⟨Z1416,(R Z5383 u84 84),Z1416,Z1416⟩,⟨Z2210,Z6572,Z2210,Z2210⟩,⟨Z2989,Z7761,Z2989,Z2989⟩⟩,⟨⟨(R Z719 u80 80),(R Z4551 u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1581 93),Z5777,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2318 109),Z6800,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z783,(R Z4732 u127 127),Z783,Z783⟩,⟨Z1733,Z5974,Z1733,Z1733⟩,⟨(R u109 Z2356 109),Z6901,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z176,Z3579,Z176,Z176⟩,⟨(R Z1117 u24 24),(R (R Z4838 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1863,Z6184,Z1863,Z1863⟩,⟨(R u49 Z2532 49),Z7241,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z472,Z3813,Z472,Z472⟩,⟨Z1342,(R Z5199 u84 84),Z1342,Z1342⟩,⟨(R u103 Z2058 103),Z6408,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u120 Z2774 120),Z7517,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z576,Z4115,Z576,Z576⟩,⟨(R u29 Z1472 29),(R Z5493 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2243,Z6634,Z2243,Z2243⟩,(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4754 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),Z6016,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u45 Z2398 45),Z6950,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R (R Z4871 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1931,Z6238,Z1931,Z1931⟩,⟨(R u49 Z2586 49),Z7313,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z502,Z3877,Z502,Z502⟩,⟨Z1360,Z5293,Z1360,Z1360⟩,⟨Z2151,Z6494,Z2151,Z2151⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7543,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z600,Z4207,Z600,Z600⟩,⟨(R u93 Z1498 93),Z5633,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2269,Z6678,Z2269,Z2269⟩,(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z959,(R (R Z4775 u8 8) u72 72),Z959,Z959⟩,⟨Z1826,Z6073,Z1826,Z1826⟩,⟨(R (R Z2484 u80 80) u128 128),Z7029,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z294 u72 72),Z3707,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1193,Z4932,Z1193,Z1193⟩,⟨Z1968,(R Z6309 u80 80),Z1968,Z1968⟩,⟨Z2626,(R Z7408 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z531,(R (R Z3992 u8 8) u72 72),Z531,Z531⟩,⟨Z1395,(R Z5358 u84 84),Z1395,Z1395⟩,⟨Z2182,Z6540,Z2182,Z2182⟩,⟨Z2942,Z7625,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4312 u84 84) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z5733,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2297 45),Z6753,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R (R Z4803 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1847,Z6128,Z1847,Z1847⟩,⟨(R u113 Z2513 113),Z7165,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3741,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1309,Z5042,Z1309,Z1309⟩,⟨(R u103 Z2021 103),Z6350,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2720 113),(R Z7481 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z559,(R (R Z4032 u8 8) u72 72),Z559,Z559⟩,⟨(R u60 Z1422 60),(R (R Z5389 u84 84) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2217,Z6580,Z2217,Z2217⟩,⟨(R Z2994 u124 124),Z7800,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z724,Z4567,Z724,Z724⟩,⟨(R u93 Z1593 93),Z5800,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2322 109),Z6832,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z790,(R (R Z4737 u8 8) u72 72),Z790,Z790⟩,⟨Z1737,Z5988,Z1737,Z1737⟩,⟨(R u109 Z2360 109),Z6911,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3594,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1122 88),(R (R Z4849 u8 8) u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1867,Z6204,Z1867,Z1867⟩,⟨(R u113 Z2552 113),Z7281,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z481,Z3821,Z481,Z481⟩,⟨Z1346,Z5217,Z1346,Z1346⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6416,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2780,Z7523,Z2780,Z2780⟩⟩,⟨⟨Z580,Z4131,Z580,Z580⟩,⟨(R u93 Z1484 93),Z5527,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2247,Z6644,Z2247,Z2247⟩,(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,(R (R Z4758 u8 8) u72 72),Z894,Z894⟩,⟨(R u103 Z1797 103),Z6024,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6954,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z256,Z3649,Z256,Z256⟩,⟨Z1167,(R (R Z4887 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1940,Z6266,Z1940,Z1940⟩,⟨(R u49 Z2590 49),Z7318,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z507,(R (R Z3975 u8 8) u72 72),Z507,Z507⟩,⟨Z1380,(R Z5302 u127 127),Z1380,Z1380⟩,⟨Z2158,Z6504,Z2158,Z2158⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7548,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z607,Z4219,Z607,Z607⟩,⟨(R u29 Z1503 29),Z5663,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2275,Z6683,Z2275,Z2275⟩,(R u60 Z3076 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3471,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z984 u84 84),(R (R Z4782 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1830,Z6078,Z1830,Z1830⟩,⟨(R u49 Z2490 49),(R Z7068 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z298,Z3715,Z298,Z298⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z4946 u84 84),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1973,(R Z6316 u80 80),Z1973,Z1973⟩,⟨(R u60 Z2642 60),(R Z7437 u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z537,(R (R Z4006 u8 8) u72 72),Z537,Z537⟩,⟨Z1407,(R Z5371 u84 84),Z1407,Z1407⟩,⟨Z2186,Z6548,Z2186,Z2186⟩,⟨Z2952,Z7733,Z2952,Z2952⟩⟩,⟨⟨Z682,Z4431,Z682,Z682⟩,⟨Z1553,(R Z5746 u127 127),Z1553,Z1553⟩,⟨(R u45 Z2303 45),(R Z6782 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3515,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1015 u24 24),(R (R (R Z4812 u8 8) u72 72) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1851,Z6140,Z1851,Z1851⟩,⟨(R u113 Z2519 113),(R Z7194 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R Z5079 u84 84),Z1322,Z1322⟩,⟨(R u103 Z2026 103),Z6366,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2743,Z7491,Z2743,Z2743⟩⟩,⟨⟨Z563,(R (R (R Z4045 u8 8) u72 72) u127 127),Z563,Z563⟩,⟨(R u60 Z1429 60),(R (R Z5407 u84 84) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2223,Z6592,Z2223,Z2223⟩,⟨Z2999,Z7835,Z2999,Z2999⟩⟩,⟨⟨Z742,Z4615,Z742,Z742⟩,⟨(R u88 Z1643 88),(R Z5856 u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2326 109),Z6841,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32104 ok32104)
