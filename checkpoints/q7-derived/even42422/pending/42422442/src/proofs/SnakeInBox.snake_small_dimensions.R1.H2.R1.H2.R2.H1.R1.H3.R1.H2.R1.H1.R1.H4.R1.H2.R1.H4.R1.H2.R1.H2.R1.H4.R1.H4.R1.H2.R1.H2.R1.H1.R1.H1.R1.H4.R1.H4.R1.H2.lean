import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s26920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 9298122869240100470812) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947140) (lf 9530466318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 9445624768634053771300) (lf 16980484301) (lf 16980484301))) (node (node (lf 9740205143286557491204) (lf 109962102112302) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915996881045) (lf 139646432821288) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 6789140484234552836104) (lf 1761367) (lf 1761367)) (lf 1024123)) (node (node (lf 10268876947) (lf 16912769148) (lf 10268876947) (lf 10268876947)) (node (lf 1548443) (lf 1135030259721961516) (lf 1548443) (lf 1548443)) (node (lf 1810589) (lf 8707800028486463782924) (lf 1810589) (lf 1810589)) (lf 3408159)) (node (node (lf 828746454143238280) (lf 117657945423896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630279) (lf 12214337590) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 135251071254566) (lf 7315726437) (lf 7315726437)) (lf 3293523))) (node (node (node (lf 1335435) (lf 89620801241118) (lf 1335435) (lf 1335435)) (node (lf 128654337392778) (lf 10603560990) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707800064226900869260) (lf 13959913552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958097) (lf 8707755006783841157158) (lf 1958097) (lf 1958097))) (node (node (lf 13624254603) (lf 918834384642531382) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855654) (lf 1008923970718318632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 9076626821371245559816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445872513900345000124)) (node (node (lf 30238650343447) (lf 7526983234382605828120) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 524334) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 6125057700878335901710) (lf 15101321375) (lf 15101321375)) (lf 3457325)) (node (node (lf 85837127663780156267462668) (lf 85764994301980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729796874311) (lf 13422362688) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 140750642741316) (lf 16443547845) (lf 16443547845)) (lf 3473761))) (node (node (node (lf 11074084997) (lf 1134993975838007326) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 963857187447767070) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1130512371275055172) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 9445795916415010439224) (lf 16577880275) (lf 16577880275))) (node (node (lf 918820095354028164) (lf 138546787147840) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653868811560468630) (lf 139646432821292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 9445705818034183798792) (lf 14564270233) (lf 14564270233)) (lf 70927023611969)) (node (node (lf 118208171532435) (lf 10200907800) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 1135030259721961518) (lf 8523341871) (lf 8523341871)) (node (lf 123709890961617) (lf 9445795893325266255886) (lf 123709890961617) (lf 123709890961617)) (lf 3391803)) (node (node (lf 8191210140077751713934) (lf 900805692213280796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119310502125765) (lf 1144052852273938496) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 135254426697816) (lf 16040911015) (lf 16040911015)) (lf 3195253))) (node (node (node (lf 2617434119) (lf 13086752812) (lf 2617434119) (lf 2617434119)) (node (lf 64324987412501) (lf 9298167906335885885470) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 8707502788712033533960) (lf 1728659) (lf 1728659)) (node (lf 69826975162423) (lf 9445705852119044259910) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5570207763) (lf 13691805772) (lf 5570207763) (lf 5570207763)) (node (lf 12416630936) (lf 123151745286188) (lf 12416630936) (lf 12416630936)) (node (lf 1728715) (lf 114358605185036) (lf 1728715) (lf 1728715)) (lf 3211529)) (node (node (lf 31337759301641) (lf 7527091320773662916632) (lf 31337759301641) (lf 31337759301641)) (node (lf 1614019) (lf 8265060178308352278580) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 7969822184643240591382) (lf 1892581) (lf 1892581)) (lf 3342661)) (node (node (lf 125356406513826) (lf 9297978754052024352796) (lf 125356406513826) (lf 125356406513826)) (node (lf 128107668906121) (lf 123159664394326) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 8781397866791225835556) (lf 16040960235) (lf 16040960235)) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 107212853018652) (lf 548883) (lf 548883)) (node (lf 57728185999399) (lf 9371954881531346681884) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939107644646129676) (lf 9932333076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 9003056033251550101540) (lf 8523735143) (lf 8523735143))) (node (node (lf 9740205152083657170948) (lf 376867) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 9002857885867424759972) (lf 12214255656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 9002749773083725561864) (lf 65426915254295) (lf 65426915254295)) (lf 2089211)) (node (node (lf 86321931657349) (lf 17046683715) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564827) (lf 1144052852273938476) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 9445804899425009385484) (lf 1826911) (lf 1826911)) (lf 3522847)) (node (node (lf 972878684850667656) (lf 138548666662936) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 118210990497927) (lf 8265060179407863906358) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 118759604551736) (lf 7852630117) (lf 7852630117)) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 86865915412510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068316684945203691532) (lf 918821190502826014) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449747527) (lf 14496522328) (lf 7449747527) (lf 7449747527)) (node (lf 2105581) (lf 8560262118987189125158) (lf 2105581) (lf 2105581))) (node (node (lf 1155085) (lf 1144014371850010678) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1144037459110920232) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 7969876220142187741192) (lf 53332287348809) (lf 53332287348809)) (lf 115457138711704186634616894)) (node (node (lf 47832447049751) (lf 83567179005976) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 13422362670) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 8560027918612425900046) (lf 1843297) (lf 1843297)) (lf 3457327)) (node (node (lf 990895282651873420) (lf 85764994334748) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729259986953) (lf 13690830912) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 129755660517446) (lf 7449944167) (lf 7449944167)) (lf 3195235))) (node (node (node (lf 13221601413) (lf 13086588968) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 1144001175226941470) (lf 12282405043) (lf 12282405043)) (node (lf 14027432137) (lf 1130522266879852612) (lf 14027432137) (lf 14027432137)) (node (lf 1675403390463279156) (lf 8560181070686570725444) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10671480971) (lf 918844280247222339) (lf 10671480971) (lf 10671480971)) (node (lf 31339772813337) (lf 1008905279020367916) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 9076842994153359736840) (lf 761931) (lf 761931)) (lf 17249067233)) (node (node (lf 118209782210711) (lf 83567179055128) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325151) (lf 1144052852273938478) (lf 17114325151) (lf 17114325151)) (node (lf 9445746397716005191888) (lf 118757188632596) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522875)) (node (node (lf 352291) (lf 10469359644) (lf 352291) (lf 352291)) (node (lf 128107132035271) (lf 123158724870216) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 135255500439656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 112163272884268) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 3087368232) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482329) (lf 8559964864919107715080) (lf 16443482329) (lf 16443482329)) (node (lf 140204310421719) (lf 8707836094666878156880) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12013723795) (lf 1144026468625399884) (lf 12013723795) (lf 12013723795)) (node (lf 499755) (lf 1008916274136809516) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 140746884644876) (lf 6510321741) (lf 6510321741)) (lf 3277077)) (node (node (lf 48929945329673) (lf 9371765728147973521432) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 8265105214304626065460) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 114360215797796) (lf 1876131) (lf 1876131)) (lf 3391821)) (node (node (lf 1368103) (lf 10469507100) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 138553498501216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 8560118002699601379364) (lf 16040943787) (lf 16040943787)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 918820090991370268) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 86865713889310) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871693) (lf 13153894427) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017663206) (lf 9003083054849314373668) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10268778629) (lf 900818886352986164) (lf 10268778629) (lf 10268778629)) (node (lf 9002857885867424645268) (lf 138546787123240) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 7969741112153366380552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 70926889558125)) (node (node (lf 10268876933) (lf 702645107840745496) (lf 10268876933) (lf 10268876933)) (node (lf 1548349) (lf 100059853537326) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 108861181181966) (lf 6510338079) (lf 6510338079)) (lf 3260709)) (node (node (lf 1286299) (lf 711654506118758428) (lf 1286299) (lf 1286299)) (node (lf 8486466154191170060422) (lf 117659958689846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 135252279214136) (lf 7852564517) (lf 7852564517)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 918821190502998046) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 1144001175226794014) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449665551) (lf 16846274670) (lf 7449665551) (lf 7449665551)) (node (lf 1908945) (lf 8781713119864653971494) (lf 1908945) (lf 1908945))) (node (node (lf 42334217805837) (lf 112163272884288) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 98959536537644) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549287205854838808) (lf 7969885227341442498568) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 9445881521099734106334)) (node (node (lf 118207768879251) (lf 83565971079192) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592311) (lf 1008918473160097838) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 9445471634152094990350) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424565)) (node (node (lf 10551960982613777399830) (lf 963856087935975452) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333745221) (lf 14362001472) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 140750776959046) (lf 7449927719) (lf 7449927719)) (lf 3178857))) (node (node (node (lf 7231862348606289805445) (lf 548904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308953267) (lf 8265060166213724373022) (lf 16308953267) (lf 16308953267)) (node (lf 15101206729) (lf 1130522267014070342) (lf 15101206729) (lf 15101206729)) (node (lf 16980549861) (lf 9445669822222513602628) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171597) (lf 13423370312) (lf 1171597) (lf 1171597)) (node (lf 35737953542185) (lf 100059853537324) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608356753915930) (lf 9445804897225986129928) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3260675)) (node (node (lf 7896026205551489900690) (lf 10200924184) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11806492703664705601592) (lf 963869282075672628) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564909264) (lf 91269531746326) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440961)) (node (node (lf 1400995) (lf 7896017197248293535772) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 8265105227498765598796) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 135255903092846) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 548908) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593222676) (lf 360488) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832672917) (lf 107761266884616) (lf 14832672917) (lf 14832672917)) (node (lf 140204310323383) (lf 9445795929609149972560) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15944596496403) (lf 1135024762163740739) (lf 15944596496403) (lf 15944596496403)) (node (lf 516123) (lf 1008918473160097836) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 8781388846397831544844) (lf 6241755165) (lf 6241755165)) (lf 3424537)) (node (node (lf 84122774184073) (lf 7527172385566955733016) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940559313576148996) (lf 9298167918430513791028) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 135250937036836) (lf 1892515) (lf 1892515)) (lf 3408207)) (node (node (lf 88859811084653856798556166) (lf 9298059818845317169180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 882790748243132424) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 9076626836764408348708) (lf 68726792429645) (lf 68726792429645)) (lf 878287699444989976)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (node (lf 10920940896786378440712) (lf 86865713922078) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 121509793800333) (lf 13288128539) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 8707691956389057855526) (lf 1958125) (lf 1958125))) (node (node (lf 900803497552822404) (lf 13087703092) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 65424767508503) (lf 1008918473160097832) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 9445480638052814864392) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672121417788)) (node (node (lf 12147990677) (lf 85772107743256) (lf 12147990677) (lf 12147990677)) (node (lf 8389140541) (lf 1144014369366392878) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 129751902421006) (lf 778271) (lf 778271)) (lf 3457321)) (node (node (lf 1286173) (lf 8264852999531353325596) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 138550679928886) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 118760409858116) (lf 15638241445) (lf 15638241445)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (node (lf 11142112669538808283150) (lf 7527091324072197799966) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1712209) (lf 17181925504) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 8560226100085774745656) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246853) (lf 1335360) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361651925158) (lf 117653515911212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 8560226073697495678984) (lf 123709622509769) (lf 123709622509769)) (lf 9408965512754617893054)) (node (node (lf 100615582834823) (lf 900803493190008856) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228309039) (lf 14362001454) (lf 4228309039) (lf 4228309039)) (node (lf 12987084341976316444752) (lf 9445624756539425865742) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3424567)) (node (node (lf 855771350710796430) (lf 1144000075715149852) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933703852041) (lf 1135030259721961536) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 134154378182736) (lf 15638257863) (lf 15638257863)) (lf 3244397))) (node (node (node (lf 2617319431) (lf 4496670764) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579221) (lf 8265105202209998159902) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 76974940848136) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 7969930297422576746566) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1712269) (lf 963882476215304259) (lf 1712269) (lf 1712269)) (node (lf 11511025036863824265240) (lf 1135007169977434156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056413) (lf 9445372553860781031436) (lf 2056413) (lf 2056413)) (lf 3482023)) (node (node (lf 1253401) (lf 8264952076524132401176) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 1144013269854847028) (lf 565315) (lf 565315)) (node (lf 942183) (lf 127553416003606) (lf 942183) (lf 942183)) (lf 3547567)) (node (node (lf 24741763391493) (lf 819740898383806492) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107668906181) (lf 9298167931624653324364) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 6789149506826970382372) (lf 15638257865) (lf 15638257865)) (lf 3441021))) (node (node (node (lf 13356032135) (lf 100066497314862) (lf 13356032135) (lf 13356032135)) (node (lf 134702859493557) (lf 117653515911208) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269854691476) (lf 127552476479496) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 1144050111280365750)) (node (node (lf 10182836929063844724740) (lf 15033172035) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558540946620442) (lf 1008923970718318636) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 9445480640251838119948) (lf 16980386013) (lf 16980386013)) (lf 3473693)) (node (node (lf 119309428007063) (lf 112160387203096) (lf 119309428007063) (lf 119309428007063)) (node (lf 13490495621) (lf 9372080995515052818484) (lf 13490495621) (lf 13490495621)) (node (lf 1990851) (lf 118758396592166) (lf 1990851) (lf 1990851)) (lf 3211601)) (node (node (lf 126456052375714) (lf 112160655638556) (lf 126456052375714) (lf 126456052375714)) (node (lf 59928820162629) (lf 936833943771676680) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484331) (lf 9445615761434799013924) (lf 16980484331) (lf 16980484331)) (lf 900803493190197272))))) (node (node (node (node (node (lf 548869) (lf 1135014318682636312) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 9371909845535072895004) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 1130512367651176462) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598604) (lf 8560262117887677497380) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9740205152082650513412) (lf 112161125400622) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859460773) (lf 1008905279020367912) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587207) (lf 7969732104954111623176) (lf 48934106587207) (lf 48934106587207)) (lf 1040507)) (node (node (lf 99516339626131) (lf 16912449603) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 1144037459110920236) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 8781587004781436207116) (lf 16980353229) (lf 16980353229)) (lf 3440927)) (node (node (lf 972861642219094152) (lf 9371909843336049639448) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5839069255) (lf 1144014369366474806) (lf 5839069255) (lf 5839069255)) (node (lf 7852597349) (lf 140748629475366) (lf 7852597349) (lf 7852597349)) (lf 3359063))) (node (node (node (lf 1597579) (lf 810737553727979550) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 1134993975837818910) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 16846028880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709713) (lf 8560226090190170095654) (lf 15906709713) (lf 15906709713))) (node (node (lf 11476787339) (lf 12215148598) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 14362001448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 9445561702846107680776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445872513899808129212)) (node (node (lf 47830836387863) (lf 8264852997332330070040) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 138546787123246) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 6789140487533087719438) (lf 17114587351) (lf 17114587351)) (lf 3359023)) (node (node (lf 846763051944411276) (lf 85766202261532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535120453641) (lf 1144024264971190336) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 114362497499206) (lf 16443547813) (lf 16443547813)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 1135014319085289502) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 1008893184392560670) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791060552) (lf 936856485035114564) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577880243) (lf 9445840952411284226104) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 139648916504640) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 819754091852234796) (lf 1515577) (lf 1515577)) (node (lf 123709622395033) (lf 8707908112678497615880) (lf 123709622395033) (lf 123709622395033)) (lf 70926889394241)) (node (node (lf 118209782145171) (lf 1134990677302935576) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341855) (lf 1144037459110920238) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474265) (lf 9445804900524521013262) (lf 141302345474265) (lf 141302345474265)) (lf 3440955)) (node (node (lf 1335331) (lf 918820090991198236) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 8265060189303468556360) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 140751984918616) (lf 16577781959) (lf 16577781959)) (lf 3277173))) (node (node (node (lf 4764917767) (lf 109955995164716) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 9371954882630858309662) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 9445372551661757775880) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 9445777909713082318918) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10134659219) (lf 1135019264605519939) (lf 10134659219) (lf 10134659219)) (node (lf 12416614552) (lf 524332) (lf 12416614552) (lf 12416614552)) (node (lf 2056395) (lf 129751768203276) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 48929945346057) (lf 8264961083723387158552) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630403) (lf 112162266251316) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 91270471270436) (lf 1925349) (lf 1925349)) (lf 3162439)) (node (node (lf 125355399856260) (lf 918820090991345692) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443769540) (lf 9298167937122211463254) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 9002758795676143108132) (lf 15906726091) (lf 15906726091)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620667170844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 138548935098396) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 10403102742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 9445777891021384646692) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268778631) (lf 548910) (lf 10268778631) (lf 10268778631)) (node (lf 9002857885867424759956) (lf 112155286831144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 9445471630853560107016) (lf 65426781003799) (lf 65426781003799)) (lf 2056435)) (node (node (lf 99516339658901) (lf 17047249022) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056383) (lf 1008905279020367918) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 90169483231246) (lf 6510338135) (lf 6510338135)) (lf 3178789)) (node (node (lf 972878684850651272) (lf 139648178307096) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1035945575462789314) (lf 112162400469046) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 127555697705016) (lf 7315693637) (lf 7315693637)) (lf 3539287))) (node (node (node (lf 872488965) (lf 900806791725080606) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059428) (lf 1008893184392413214) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436399631) (lf 15570526312) (lf 5436399631) (lf 5436399631)) (node (lf 1941713) (lf 8707908129171172032550) (lf 1941713) (lf 1941713))) (node (node (lf 24740957888523) (lf 109955995164736) (lf 24740957888523) (lf 24740957888523)) (node (lf 105015777091751) (lf 16912449576) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 8560172030501967134728) (lf 53332287348761) (lf 53332287348761)) (lf 115457138711704186097745982)) (node (node (lf 84023517546404981246148614) (lf 900803493189976088) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091037) (lf 1135017065582231598) (lf 16980091037) (lf 16980091037)) (node (lf 70925010313297) (lf 8707601871202370748430) (lf 70925010313297) (lf 70925010313297)) (lf 3506479)) (node (node (lf 8117414155484147122316) (lf 819740897712635932) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933703852101) (lf 1135019264605519936) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 130855172161606) (lf 7047274567) (lf 7047274567)) (lf 3260771))) (node (node (node (lf 11074183301) (lf 112163272884264) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 109961766567966) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 936857584546742342) (lf 15101206733) (lf 15101206733)) (node (lf 16980549875) (lf 9445624786226239815748) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671480967) (lf 918844288233209928) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558569) (lf 12080021548) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007709) (lf 9445777875628221857800) (lf 1007709) (lf 1007709)) (lf 17249050849)) (node (node (lf 118209782145159) (lf 918817891967942680) (lf 118209782145159) (lf 118209782145159)) (node (lf 139650796011678) (lf 8264961099116549947444) (lf 139650796011678) (lf 139650796011678)) (node (lf 1013431976714764496) (lf 135249863294996) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3350935)) (node (node (lf 417827) (lf 1134992876326207516) (lf 417827) (lf 417827)) (node (lf 114912455614601) (lf 9298167929425630068808) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 140753058660456) (lf 1908841) (lf 1908841)) (lf 3342711))) (node (node (node (lf 11208302727) (lf 123156241842220) (lf 11208302727) (lf 11208302727)) (node (lf 93089501971846011145191444) (lf 4295327784) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443449541) (lf 90169080578056) (lf 16443449541) (lf 16443449541)) (node (lf 140204310421687) (lf 8707908152260916215888) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14161207443) (lf 14362632278) (lf 14161207443) (lf 14161207443)) (node (lf 499739) (lf 13422362668) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 6789140486433576091660) (lf 8389402717) (lf 8389402717)) (lf 3211543)) (node (node (lf 48932092846101) (lf 900803493190172696) (lf 48932092846101) (lf 48932092846101)) (node (lf 11953940561512800755778) (lf 117659824472116) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925351) (lf 127554355527716) (lf 1925351) (lf 1925351)) (lf 3457357)) (node (node (lf 30239724216359) (lf 1134992876326354972) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443753096) (lf 139653010145376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 8707691955289546227748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 918841536836894748) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 1008893184392364062) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 13154607172) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960233) (lf 9445804912619148918820) (lf 16040960233) (lf 16040960233))) (node (node (lf 13490004101) (lf 918833285130903604) (lf 13490004101) (lf 13490004101)) (node (lf 1499191) (lf 139646432968744) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 8560036922513145774088) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 68727329366109)) (node (node (lf 12147957909) (lf 702645109048705048) (lf 12147957909) (lf 12147957909)) (node (lf 4362575925) (lf 1008906378532012078) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 114358739402766) (lf 8523604055) (lf 8523604055)) (lf 3162407)) (node (node (lf 1302683) (lf 711654507326717980) (lf 1302683) (lf 1302683)) (node (lf 1035945575395639430) (lf 9371909859828724056118) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 140749837434936) (lf 6778560549) (lf 6778560549)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 963857187447791646) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856010252) (lf 810734798640676894) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12322920488879407054918) (lf 16510050422) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2105553) (lf 9445795906519405789222) (lf 2105553) (lf 2105553))) (node (node (lf 10537246859) (lf 117653516058659) (lf 10537246859) (lf 10537246859)) (node (lf 135801968418967) (lf 100059182383148) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272279) (lf 8560181037701221892104) (lf 15101272279) (lf 15101272279)) (lf 9445881521099734106302)) (node (node (lf 87421443301511) (lf 810731499300421656) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362592303) (lf 13690830894) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695256) (lf 6789149494732342476814) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3473717)) (node (node (lf 10551960982613777399822) (lf 1008892084880769052) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933166948361) (lf 1135024762163740736) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 118761215164496) (lf 6912794663) (lf 6912794663)) (lf 3211625))) (node (node (node (lf 1105927) (lf 1597480) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 112160789856286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 1130534361642156102) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461493) (lf 8560262135479863541828) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171593) (lf 1135017065582231619) (lf 1171593) (lf 1171593)) (node (lf 35737953542169) (lf 963870381587218476) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 78074720927756) (lf 1827037) (lf 1827037)) (lf 3293443)) (node (node (lf 7896026202252887867526) (lf 1134990677302951960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1441222253865320508) (lf 1008905279020466228) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1153045214430691536) (lf 101165136543766) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3473729)) (node (node (lf 1466531) (lf 98966515908636) (lf 1466531) (lf 1466531)) (node (lf 119311039013061) (lf 117661435084876) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282128667113555558440) (lf 140753461313646) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375485))) (node (node (node (lf 13355835527) (lf 1597484) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573461) (lf 139646432804904) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443285653) (lf 108860778528776) (lf 16443285653) (lf 16443285653)) (node (lf 140204310192311) (lf 9445804936808404729936) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29139004465171) (lf 1135024766928781398) (lf 29139004465171) (lf 29139004465171)) (node (lf 1007679) (lf 13690830892) (lf 1007679) (lf 1007679)) (node (lf 8389369885) (lf 7231871351402665394188) (lf 8389369885) (lf 8389369885)) (lf 3375389)) (node (node (lf 101715094462613) (lf 109961363914776) (lf 101715094462613) (lf 101715094462613)) (node (lf 13758963909) (lf 9371954894725486215220) (lf 13758963909) (lf 13758963909)) (node (lf 1990891) (lf 140748495257636) (lf 1990891) (lf 1990891)) (lf 3457359)) (node (node (lf 88859811120682653817520134) (lf 9371846795140289593372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772246155) (lf 1130511267736879112) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429613) (lf 9445561718239270469668) (lf 68726792429613) (lf 68726792429613)) (lf 83565971005464)))) (node (node (node (node (lf 1335431) (lf 1144021518205829148) (lf 1335431) (lf 1335431)) (node (lf 10920940896786378424328) (lf 918821190502809630) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 130305886822541) (lf 13288824902) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927441) (lf 9445561719338782097446) (lf 16040927441) (lf 16040927441))) (node (node (lf 1006739467) (lf 1144021519816441908) (lf 1006739467) (lf 1006739467)) (node (lf 30239992635415) (lf 13690830888) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 7674674271766769500168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852565098911132447113276)) (node (node (lf 12147925125) (lf 9297861658262689251352) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 112155286831150) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 130851414065166) (lf 8523603999) (lf 8523603999)) (lf 3375405)) (node (node (lf 10478020865789331144716) (lf 86871887822876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259987013) (lf 139650191573046) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 127556503011396) (lf 16443613413) (lf 16443613413)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 8264961087021922041886) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436448841) (lf 828752495148040219) (lf 5436448841) (lf 5436448841)) (node (lf 7986896979) (lf 9076734934150581715000) (lf 7986896979) (lf 7986896979))) (node (node (lf 13758472325) (lf 548928) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 123151745138732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509721) (lf 8707800026287440527368) (lf 123709622509721) (lf 123709622509721)) (lf 2105473)) (node (node (lf 118207768879239) (lf 918817891967926296) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309023) (lf 1135024762163740718) (lf 4228309023) (lf 4228309023)) (node (lf 123710025179345) (lf 8707800029585975410702) (lf 123710025179345) (lf 123710025179345)) (lf 3178809)) (node (node (lf 999886538786652302) (lf 810733698323693596) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729796874249) (lf 1144037459110920256) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 135253889826896) (lf 15638257831) (lf 15638257831)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 100066497314860) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864371) (lf 117658348077086) (lf 64325255864371) (lf 64325255864371)) (node (lf 12470512451469747699730) (lf 6051171642093026263048) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 8560226107782356140102) (lf 2023543) (lf 2023543))) (node (node (lf 1712265) (lf 1008918473160097859) (lf 1712265) (lf 1712265)) (node (lf 101717107974297) (lf 1144014369366392876) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 7674521151578461880332) (lf 1827027) (lf 1827027)) (lf 3514795)) (node (node (lf 13745439023113) (lf 98966247473176) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 109963242962996) (lf 581699) (lf 581699)) (node (lf 843843) (lf 135249997512726) (lf 843843) (lf 843843)) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 7896026204447548293148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502109321) (lf 9371954907919625748556) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 7969741127546529169444) (lf 15638241481) (lf 15638241481)) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 100060054863918) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973625493) (lf 123151745138728) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070428668052) (lf 135249057988616) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1144050111280234678)) (node (node (lf 10182836931262867980292) (lf 15033983072) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564861) (lf 14362001452) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 8560172032700990390284) (lf 15101304989) (lf 15101304989)) (lf 3490077)) (node (node (lf 101715094446217) (lf 9298077831044803428376) (lf 101715094446217) (lf 101715094446217)) (node (lf 15369609413) (lf 918834384642506806) (lf 15369609413) (lf 15369609413)) (node (lf 1990819) (lf 127554489745446) (lf 1990819) (lf 1990819)) (lf 3244369)) (node (node (lf 126455045701766) (lf 9298077833243826683932) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388872717) (lf 1130517864806744072) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 8560181053094384680996) (lf 15906726093) (lf 15906726093)) (lf 918817891968114712))))) (node (node (node (node (node (lf 548871) (lf 1144021517937393688) (lf 548871) (lf 548871)) (node (lf 57727112241189) (lf 123155772080156) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827885064449117683724) (lf 1130517865209397262) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 9445705833427346587684) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869319544422404) (lf 112155286855726) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 134702322458773) (lf 12080021544) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 8560027915313891016712) (lf 65426915254343) (lf 65426915254343)) (lf 1007731)) (node (node (lf 10537312403) (lf 16913031292) (lf 10537312403) (lf 10537312403)) (node (lf 1564851) (lf 16912449580) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 9076734909961325903884) (lf 14832738461) (lf 14832738461)) (lf 3473695)) (node (node (lf 972878684850667668) (lf 123155503644696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 98531217821732469624815622) (lf 109963377180726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 107764488110136) (lf 7047258181) (lf 7047258181)) (lf 3408215))) (node (node (node (lf 1335443) (lf 819744752982736926) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 1144001175226777630) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 14496235547) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941737) (lf 8707800042780114944038) (lf 1941737) (lf 1941737))) (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (node (lf 93696104703966975552176150) (lf 15033172008) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 7305793433487435923464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9335178535360133824700)) (node (node (lf 47832447000599) (lf 86871619387416) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 139646432968750) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 7231862345302922264590) (lf 14967038111) (lf 14967038111)) (lf 3408175)) (node (node (lf 990878240020267148) (lf 1008892084880736284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745223) (lf 963882476215304256) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 118760544075846) (lf 15369543845) (lf 15369543845)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 1144003926154002462) (lf 10000375941) (lf 10000375941)) (node (lf 3691405331) (lf 10603724830) (lf 3691405331) (lf 3691405331)) (node (lf 123709085556937) (lf 1130517868833275972) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 7674737355146901635140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 25840603750411) (lf 139646432993344) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737953558581) (lf 98960341893164) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905540248) (lf 8781695088973470040072) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17249067261)) (node (node (lf 100615985488007) (lf 1143997876691894296) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292319) (lf 16912449582) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474257) (lf 101165002326036) (lf 141302345474257) (lf 141302345474257)) (lf 3473723)) (node (node (lf 303139) (lf 963856087935991836) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 112163608428616) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 129757942218856) (lf 16577781927) (lf 16577781927)) (lf 3162487))) (node (node (node (lf 4765048839) (lf 112161125400620) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 138549069316126) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443449555) (lf 81372987424776) (lf 16443449555) (lf 16443449555)) (node (lf 13798700558169410289718) (lf 9445804931310846591046) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013707411) (lf 1135019269370642508) (lf 12013707411) (lf 12013707411)) (node (lf 516157) (lf 138546787123244) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 130851279847436) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 48932092846103) (lf 100065759117336) (lf 48932092846103) (lf 48932092846103)) (node (lf 1663171) (lf 9298077846437966217268) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 101166076067876) (lf 1990885) (lf 1990885)) (lf 3293511)) (node (node (lf 1026919682161262724) (lf 963856087936139292) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7969930299079227113608) (lf 138552827412566) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 9445480653445977653284) (lf 15906726059) (lf 15906726059)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 85766403784732) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 139648446742556) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 828744803063103510) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 8781713118765142343716) (lf 17114718443) (lf 17114718443))) (node (node (lf 13490004103) (lf 1597486) (lf 13490004103) (lf 13490004103)) (node (lf 9002839869819446395028) (lf 123151745286184) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 6789149491433807593480) (lf 65426780905495) (lf 65426780905495)) (lf 2056427)) (node (node (lf 10537345173) (lf 1144052854756982908) (lf 10537345173) (lf 10537345173)) (node (lf 1466539) (lf 12080021550) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 91268994875406) (lf 794719) (lf 794719)) (lf 3195173)) (node (node (lf 237595) (lf 9372080980121890029592) (lf 237595) (lf 237595)) (node (lf 963880284776317062) (lf 9371864823832450269238) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 129754720993336) (lf 7315693605) (lf 7315693605)) (lf 3178841))) (node (node (node (lf 1409359877) (lf 900827138461597726) (lf 1409359877) (lf 1409359877)) (node (lf 11068532857727317475340) (lf 10603577374) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449747471) (lf 16846225512) (lf 7449747471) (lf 7449747471)) (node (lf 17248886993) (lf 9003056034351061729318) (lf 17248886993) (lf 17248886993))) (node (node (lf 42333143932939) (lf 112161125400640) (lf 42333143932939) (lf 42333143932939)) (node (lf 101717107859607) (lf 17046683688) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 9445615746041636225032) (lf 48934106505241) (lf 48934106505241)) (lf 115457101795695841518534718)) (node (node (lf 87421443301523) (lf 1008889885857480728) (lf 87421443301523) (lf 87421443301523)) (node (lf 138551150149788) (lf 1144024264971190318) (lf 138551150149788) (lf 138551150149788)) (node (lf 70925010280529) (lf 8781388847497343172622) (lf 70925010280529) (lf 70925010280529)) (lf 3522863)) (node (node (lf 1302559) (lf 85766202294300) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 1144026463994478656) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 134153707094086) (lf 7047274535) (lf 7047274535)) (lf 3309923))) (node (node (node (lf 13221666949) (lf 327715) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 9298059819944828796958) (lf 16308936883) (lf 16308936883)) (node (lf 15101206733) (lf 936857582399258694) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576181) (lf 7969930296323065118788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86871016292486) (lf 963880277192015939) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953558553) (lf 1135006070465789996) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 8781713103371979554824) (lf 761883) (lf 761883)) (lf 141304291885280)) (node (node (lf 6715326495144419672198) (lf 963853888912736280) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1441187619047702584) (lf 100067638165556) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 7969876226739257507860) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375425)) (node (node (lf 1351843) (lf 1144000075715166236) (lf 1351843) (lf 1351843)) (node (lf 128107668906183) (lf 138551887888456) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621353597059760200) (lf 130857722298476) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 123151745310764) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337380) (lf 112155286667304) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564237461) (lf 91268592222216) (lf 14564237461) (lf 14564237461)) (node (lf 135805995245751) (lf 9445777915210640457808) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007677) (lf 1135017065582231596) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 7231862344203410636812) (lf 6510321693) (lf 6510321693)) (lf 3277079)) (node (node (lf 48932092846089) (lf 918817891968090136) (lf 48932092846089) (lf 48932092846089)) (node (lf 11953832472922519257092) (lf 9371909858729212428340) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 129753378816036) (lf 1990887) (lf 1990887)) (lf 3490125)) (node (node (lf 30239724199943) (lf 1144000075715313692) (lf 30239724199943) (lf 30239724199943)) (node (lf 630859) (lf 9372081019704308629600) (lf 630859) (lf 630859)) (node (lf 1941613) (lf 8781478931584518651940) (lf 1941613) (lf 1941613)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 10940022812) (lf 1597573) (lf 1597573)) (node (lf 10920724715757726105608) (lf 10603528222) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912724033677) (lf 13154345028) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248936173) (lf 7674674288259443916838) (lf 17248936173) (lf 17248936173))) (node (node (lf 110511187370117) (lf 12080930868) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339772796967) (lf 1008916274136809512) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 8707610875103090622472) (lf 135804250415303) (lf 135804250415303)) (lf 114852675792889672658419772)) (node (node (lf 99516339626117) (lf 7526974227183351070744) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575917) (lf 12214255662) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 118756785979406) (lf 6376054815) (lf 6376054815)) (lf 3309863)) (node (node (lf 1269907) (lf 7379409283991684235292) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 123157516910646) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 108864805060676) (lf 16443580645) (lf 16443580645)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 1008895937332641822) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 8264952079822667284510) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322848423588385046542) (lf 16846340214) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1153052362330144976) (lf 9445804913718660546598) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 13758472331) (lf 117653516083264) (lf 13758472331) (lf 13758472331)) (node (lf 135801968320663) (lf 4295344172) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 9445624753240890982408) (lf 14564384969) (lf 14564384969)) (lf 9445881521099733975230)) (node (node (lf 100615985504407) (lf 819738698689380376) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362592287) (lf 1135019264605519918) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695248) (lf 8707610878401625505806) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3359031)) (node (node (lf 86441664369572064459407374) (lf 10469343260) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259970569) (lf 1144031961552699456) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 127557308317776) (lf 16040927463) (lf 16040927463)) (lf 3309929))) (node (node (node (lf 1006706695) (lf 138551552344104) (lf 1006706695) (lf 1006706695)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 1712329) (lf 1130534362313244752) (lf 1712329) (lf 1712329)) (node (lf 16980549813) (lf 9445705851019532632132) (lf 16980549813) (lf 16980549813))) (node (node (lf 1712271) (lf 1135017070347386952) (lf 1712271) (lf 1712271)) (node (lf 31339638497305) (lf 1008906378532012076) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810643) (lf 6051171644292049518604) (lf 1810643) (lf 1810643)) (lf 3326211)) (node (node (lf 7896026205551489900678) (lf 1143997876691910680) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1441222253865320504) (lf 12080119860) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 843877) (lf 114359276273686) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 1351717) (lf 9297969746852769595420) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 9371909871923351961676) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059530792) (lf 135256305746036) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3391869))) (node (node (node (lf 11208417415) (lf 139646432993324) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447589) (lf 4295344168) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854691524) (lf 114358336749576) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 135805189939383) (lf 9445804952201567518828) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29139004497941) (lf 1144031961552699459) (lf 29139004497941) (lf 29139004497941)) (node (lf 417835) (lf 1135019264605519916) (lf 417835) (lf 417835)) (node (lf 1843421) (lf 7305658327697637818380) (lf 1843421) (lf 1843421)) (lf 3391773)) (node (node (lf 101715094462601) (lf 9371846792941266337816) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907840344261) (lf 138550545711156) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 101166210285606) (lf 1925315) (lf 1925315)) (lf 3539279)) (node (node (lf 88859811120685952352403462) (lf 7896125283639350624284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053954476615417994) (lf 891797947497889800) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 7305793448880598712356) (lf 68726792233005) (lf 68726792233005)) (lf 83567380529176)))) (node (node (node (node (lf 1597575) (lf 89620801224734) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 963857187447603230) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 13288562758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958121) (lf 7674728331454972461094) (lf 1958121) (lf 1958121))) (node (node (lf 9597722763) (lf 100059853537315) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 1135019264605519912) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191327264458147414166) (lf 8560117987306438590472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345131228)) (node (node (lf 6641530511650192507012) (lf 9371648634557661675544) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074909) (lf 117653516058670) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 135249460641806) (lf 15101321431) (lf 15101321431)) (lf 3391789)) (node (node (lf 10478164998020038606868) (lf 9297870667660967264284) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 40136939708425) (lf 918844280247222336) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 129755526299716) (lf 15906676933) (lf 15906676933)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 100066161770526) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510223437) (lf 828752499644497956) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 8707908139066776682552) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758603405) (lf 1597504) (lf 13758603405) (lf 13758603405)) (node (lf 9076626847213796245654) (lf 376876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 9445669789237164769288) (lf 15101272265) (lf 15101272265)) (lf 70927023841377)) (node (node (lf 118209782161559) (lf 963853888912719896) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341879) (lf 1144031961552699438) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490649) (lf 9445669792535699652622) (lf 141302345490649) (lf 141302345490649)) (lf 3211577)) (node (node (lf 999903581552459926) (lf 819740897712652316) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57730333745161) (lf 16912449600) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 140751448047696) (lf 16577847527) (lf 16577847527)) (lf 3482023))) (node (node (node (lf 1543626759) (lf 10939269164) (lf 1543626759) (lf 1543626759)) (node (lf 29140480991253) (lf 9298122870339612098590) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761491) (lf 6789041405042750504968) (lf 1761491) (lf 1761491)) (node (lf 69826975260759) (lf 8707800060372300988486) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 114358739894408) (lf 13691543628) (lf 114358739894408) (lf 114358739894408)) (node (lf 12416630964) (lf 112155286831148) (lf 12416630964) (lf 12416630964)) (node (lf 1827019) (lf 107761535320076) (lf 1827019) (lf 1827019)) (lf 3547567)) (node (node (lf 31337759301653) (lf 9297969744653746339864) (lf 31337759301653) (lf 31337759301653)) (node (lf 614467) (lf 9371846808334429126708) (lf 614467) (lf 614467)) (node (lf 942147) (lf 140747555733526) (lf 942147) (lf 942147)) (lf 3227973)) (node (node (lf 88255274414891845003001860) (lf 8264961085922410414108) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595131529) (lf 138552156323916) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 8560036937906308562980) (lf 128108541542600) (lf 128108541542600)) (lf 3506557))) (node (node (node (lf 1122313) (lf 10939269166) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 376872) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269451923604) (lf 140746616209416) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1112522164304265398)) (node (node (lf 86321931657363) (lf 1135030259721961539) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548467) (lf 1144031961552699436) (lf 1548467) (lf 1548467)) (node (lf 1810637) (lf 8560181039900245147660) (lf 1810637) (lf 1810637)) (lf 3522845)) (node (node (lf 119307280490633) (lf 9371864807339775852568) (lf 119307280490633) (lf 119307280490633)) (node (lf 13758931077) (lf 963870381587300406) (lf 13758931077) (lf 13758931077)) (node (lf 1597603) (lf 129753513033766) (lf 1597603) (lf 1597603)) (lf 3342673)) (node (node (lf 1035927981061849222) (lf 9371864809538799108124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 1130522262853320712) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484325) (lf 8707755005684329529380) (lf 16980484325) (lf 16980484325)) (lf 10939990040))))) (node (node (node (node (node (lf 286739) (lf 878288799225069596) (lf 286739) (lf 286739)) (node (lf 31338833174537) (lf 9298167905236374257692) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947084) (lf 1130534357884059662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735147) (lf 8707908128071660404772) (lf 8523735147) (lf 8523735147))) (node (node (lf 9740205152083657170950) (lf 123156241842222) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 6936804533563976614036) (lf 1008906378532012072) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 8707601867903835865096) (lf 48934106488855) (lf 48934106488855)) (lf 2072827)) (node (node (lf 12147925139) (lf 17046986878) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 17046683692) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 9445669791436188024844) (lf 16980353181) (lf 16980353181)) (lf 3490079)) (node (node (lf 7969822186296669536392) (lf 9298167903037351002136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 127008023060679) (lf 7896125297933001785398) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 114361557975096) (lf 7047258149) (lf 7047258149)) (lf 3424599))) (node (node (node (lf 1597587) (lf 89620801388574) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 86865713938462) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 14496784472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248919761) (lf 9445669805729839185958) (lf 17248919761) (lf 17248919761))) (node (node (lf 7453250302387237781643) (lf 1135007172595253302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407757334) (lf 1135030259721961512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 7674728314962298044424) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 47830836371463) (lf 9297870665461944008728) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685058205) (lf 1008916274136809518) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 7305649321597894688782) (lf 17114587295) (lf 17114587295)) (lf 3440943)) (node (node (lf 990895282651873428) (lf 10469310492) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933166964745) (lf 1008918473160097856) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 127556637229126) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 1144001175226966046) (lf 11074117765) (lf 11074117765)) (node (lf 7717969971) (lf 1134993975837982750) (lf 7717969971) (lf 7717969971)) (node (lf 14027432137) (lf 972885277557686299) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 7969885260326791331908) (lf 2007157) (lf 2007157))) (node (node (lf 3154370575) (lf 918844286085726280) (lf 3154370575) (lf 3154370575)) (node (lf 31339772813353) (lf 900818886352863276) (lf 31339772813353) (lf 31339772813353)) (node (lf 778333) (lf 9003056017858387312648) (lf 778333) (lf 778333)) (lf 141304359002337)) (node (node (lf 118208171532423) (lf 819738698689396760) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325175) (lf 17046683694) (lf 17114325175) (lf 17114325175)) (node (lf 141302345441489) (lf 107762072190996) (lf 141302345441489) (lf 141302345441489)) (lf 3506491)) (node (node (lf 319523) (lf 1008892084880785436) (lf 319523) (lf 319523)) (node (lf 119311039013063) (lf 117661166649416) (lf 119311039013063) (lf 119311039013063)) (node (lf 15503777959) (lf 130857453863016) (lf 15503777959) (lf 15503777959)) (lf 3211639))) (node (node (node (lf 9597689991) (lf 112155286855724) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 139648580960286) (lf 64325255864341) (lf 64325255864341)) (node (lf 14161584277) (lf 7969660047360073564168) (lf 14161584277) (lf 14161584277)) (node (lf 113039213249465437307715638) (lf 8560262142076933308496) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 14161191059) (lf 1144026463994478659) (lf 14161191059) (lf 14161191059)) (node (lf 499763) (lf 139646432968748) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 135249326424076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178773)) (node (node (lf 31337759285257) (lf 9297978751853001097240) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 9371864822732938641460) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 108862657576996) (lf 1876163) (lf 1876163)) (lf 3375437)) (node (node (lf 1026919682161262724) (lf 1008892084880932892) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560226109437932765320) (lf 139652339056726) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 7305739405685070168100) (lf 16040943819) (lf 16040943819)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 107212853215260) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 9372080982320913285148) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713566560397) (lf 11006148635) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 9445795905419894161444) (lf 17114718439) (lf 17114718439))) (node (node (lf 110511187370119) (lf 107214463828020) (lf 110511187370119) (lf 110511187370119)) (node (lf 9002857884217955877012) (lf 524328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 7674593206973476683784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072701)) (node (node (lf 99516071190661) (lf 702645107706527768) (lf 99516071190661) (lf 99516071190661)) (node (lf 9224227824150015983770) (lf 1144013269854748718) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 101164599672846) (lf 8523620447) (lf 8523620447)) (lf 3227941)) (node (node (lf 253979) (lf 711654505984540700) (lf 253979) (lf 253979)) (node (lf 1035937878814244998) (lf 8265105215404137693238) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 130854232637496) (lf 7852564549) (lf 7852564549)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 918823944785068062) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059404) (lf 1134993975837835294) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449698319) (lf 15838961772) (lf 7449698319) (lf 7449698319)) (node (lf 2105577) (lf 9445777892120896274470) (lf 2105577) (lf 2105577))) (node (node (lf 24740957888517) (lf 112155286855744) (lf 24740957888517) (lf 24740957888517)) (node (lf 135802102669479) (lf 1144052852273938472) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 7674737322161552801800) (lf 53332287234073) (lf 53332287234073)) (lf 141304358953183)) (node (node (lf 100615582834835) (lf 10200875032) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 963882476215304238) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 9002749776382260445198) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3391797)) (node (node (lf 10551816850382935736334) (lf 918820090991181852) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 44535120437257) (lf 1008923970718318656) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 135253218738246) (lf 7986864231) (lf 7986864231)) (lf 3342691))) (node (node (node (lf 13221798021) (lf 1335336) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 7896125284738862252062) (lf 12282388627) (lf 12282388627)) (node (lf 1712333) (lf 1130517868967493702) (lf 1712333) (lf 1712333)) (node (lf 16443662517) (lf 8560226106682844512324) (lf 16443662517) (lf 16443662517))) (node (node (lf 9597722761) (lf 13422362691) (lf 9597722761) (lf 9597722761)) (node (lf 31339772715033) (lf 1144013269854748716) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007711) (lf 9445795890026731372552) (lf 1007711) (lf 1007711)) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 1008889885857529880) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11806492703664705601592) (lf 9371765743541136310324) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942032) (lf 7969885233938512265236) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408193)) (node (node (lf 1368227) (lf 810733699129049116) (lf 1368227) (lf 1368227)) (node (lf 119310502125705) (lf 139651399532616) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621353597059760168) (lf 135255768875116) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 1335340) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 123151745122344) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449493) (lf 101164197019656) (lf 16443449493) (lf 16443449493)) (node (lf 140204310323415) (lf 8781713142954398154832) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 1144024264971190316) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 7305649320498383061004) (lf 8389369933) (lf 8389369933)) (lf 3326231)) (node (node (lf 10330573028832560988180) (lf 10201071640) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681079912863791333380) (lf 123157382692916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 130852890460196) (lf 1892547) (lf 1892547)) (lf 3359055)) (node (node (lf 56628540203047) (lf 109961632350236) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772262603) (lf 139654889193596) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 9002839860469435924516) (lf 68726792478765) (lf 68726792478765)) (lf 1335363)))) (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378440740) (lf 86864505962526) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 130306960629957) (lf 16845930564) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960209) (lf 8560118003799113007142) (lf 16040960209) (lf 16040960209))) (node (node (lf 13490135177) (lf 12080144436) (lf 13490135177) (lf 13490135177)) (node (lf 31339772698647) (lf 13422362664) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 9002758780282980319240) (lf 119311441649815) (lf 119311441649815)) (lf 114852675792889672658288700)) (node (node (lf 10537312389) (lf 7895909108658213191704) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 1135007169977434158) (lf 4362575901) (lf 4362575901)) (node (lf 1040479) (lf 127552879132686) (lf 1040479) (lf 1040479)) (lf 3408169)) (node (node (lf 1269899) (lf 7526983236581629083676) (lf 1269899) (lf 1269899)) (node (lf 44535120453701) (lf 9371954895824997842998) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 114362363281476) (lf 15638241477) (lf 15638241477)) (lf 3539291))) (node (node (node (lf 4630618117) (lf 1008893184392585246) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 98966650126366) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407054862) (lf 17181139072) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7986913395) (lf 9076689898154307928120) (lf 7986913395) (lf 7986913395))) (node (node (lf 112710479093899) (lf 123156241842240) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010591510958326464662) (lf 112155286683692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384921) (lf 7969930263337716285448) (lf 14564384921) (lf 14564384921)) (lf 9445881521099197104318)) (node (node (lf 118208171548823) (lf 83567179038744) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523358271) (lf 1144026463994478638) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450662480) (lf 8560117990604973473806) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3408183)) (node (node (lf 122606218043535) (lf 1134992876326191132) (lf 122606218043535) (lf 122606218043535)) (node (lf 57730333810761) (lf 15033172032) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 129756331606096) (lf 16577798375) (lf 16577798375)) (lf 3342697))) (node (node (node (lf 1543577607) (lf 10939121708) (lf 1543577607) (lf 1543577607)) (node (lf 31339638579237) (lf 9371864810638310735902) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843409) (lf 1107999865461932059) (lf 1843409) (lf 1843409)) (node (lf 16443547829) (lf 9445777908613570691140) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155209) (lf 1144024269602144328) (lf 1155209) (lf 1155209)) (node (lf 35737953443865) (lf 12214255660) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810635) (lf 7674485122781442850828) (lf 1810635) (lf 1810635)) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 6715425574329711493144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441222253865304120) (lf 1135006070465888308) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 827427) (lf 118757322850326) (lf 827427) (lf 827427)) (lf 3522881)) (node (node (lf 29140078370853) (lf 9371756723147742019612) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455598217) (lf 123158993305676) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353596925313064) (lf 140753998184566) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 139651063988268) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 112155286683688) (lf 103916265447573) (lf 103916265447573)) (node (lf 990910679371776148) (lf 118756383326216) (lf 990910679371776148) (lf 990910679371776148)) (lf 1144050111280365782)) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (node (lf 1007667) (lf 1144026463994478636) (lf 1007667) (lf 1007667)) (node (lf 15101305037) (lf 7674593209172499939340) (lf 15101305037) (lf 15101305037)) (lf 3440925)) (node (node (lf 119307280507017) (lf 7896125281440327368728) (lf 119307280507017) (lf 119307280507017)) (node (lf 112713432342661) (lf 139650057355316) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 114360350015526) (lf 1925283) (lf 1925283)) (lf 3178833)) (node (node (lf 100066766635142) (lf 8265060165114212745244) (lf 100066766635142) (lf 100066766635142)) (node (lf 1679437) (lf 1130512367248523272) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 8560172045895129923620) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 107212584779800)))) (node (node (node (node (lf 1204363) (lf 86865915248670) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 1008893184392396830) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 16845946950) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105583) (lf 9445615762534310641702) (lf 2105583) (lf 2105583))) (node (node (lf 11476770955) (lf 918834390481076278) (lf 11476770955) (lf 11476770955)) (node (lf 93694038668630720082395158) (lf 1144026463994478632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 8707691939896383438856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513900345131196)) (node (node (lf 1237015) (lf 6641539518842936737816) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 123151745286190) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 140747018862606) (lf 17114603743) (lf 17114603743)) (lf 3440941)) (node (node (lf 10478164998020038606860) (lf 9371657643955939688476) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933703852103) (lf 1008916274136809536) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 135253084520516) (lf 15906676901) (lf 15906676901)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 1134996726899245086) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943849737030778894) (lf 918821190502973470) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510223433) (lf 891820488761327684) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 9445777902016500924472) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093893) (lf 138549404860480) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651826838) (lf 138546786975788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 8560262102494514708488) (lf 15101272217) (lf 15101272217)) (lf 70927023841345)) (node (node (lf 100615985488019) (lf 1008889885857513496) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 15033172014) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 8707908115977032499214) (lf 141302345490641) (lf 141302345490641)) (lf 3359035)) (node (node (lf 999903581552459918) (lf 85766202310684) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455614661) (lf 17046683712) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 127557845188696) (lf 16040911047) (lf 16040911047)) (lf 3178869))) (node (node (node (lf 2617368583) (lf 4496818220) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 123155906297886) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 8559928836122088685576) (lf 1990867) (lf 1990867)) (node (lf 69826975162455) (lf 8560262136579375169606) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1543675923) (lf 13690830915) (lf 1543675923) (lf 1543675923)) (node (lf 101717040857240) (lf 117653516058668) (lf 101717040857240) (lf 101717040857240)) (node (lf 1826971) (lf 108861046964236) (lf 1826971) (lf 1826971)) (lf 3178761)) (node (node (lf 48929945346069) (lf 9371756720948718764056) (lf 48929945346069) (lf 48929945346069)) (node (lf 680003) (lf 7896125296833490157620) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 7674674279463350894614) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293509)) (node (node (lf 98967120789636) (lf 100066027552796) (lf 98967120789636) (lf 98967120789636)) (node (lf 119311039013001) (lf 139651667968076) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 8707610890496253411364) (lf 7449976939) (lf 7449976939)) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 4496818222) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702591025301) (lf 138546786975784) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269854576788) (lf 6125057697579801018376) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 1144050110474928310)) (node (node (lf 99516071190675) (lf 1144037461594194016) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 15033172012) (lf 1548459) (lf 1548459)) (node (lf 2072797) (lf 8560226075896518934540) (lf 2072797) (lf 2072797)) (lf 3359007)) (node (node (lf 119309428007049) (lf 8265105198911463276568) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412634141899923931268) (lf 1008906378532094006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 130853024677926) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162451)) (node (node (lf 1035927981061849222) (lf 117658213859356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 10403037198) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 8781541981979301953572) (lf 15906676941) (lf 15906676941)) (lf 10201096216))))))
set_option maxRecDepth 524288 in
private def p26920 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143c783471384121c4a377cf7d0ddd3cce79985d29f3717147bc4f99839e01e42e381fa8fa301642e987d11f213e5e756834c9f1f0d6c7c7447180f23b42233c47108cd0dc61ac83709f2b160c2e94f93838e07ca3b2c1c70b5a1d9215ac1cf055e17140fc41fd80ea073c15a81fc9d87073c7614f91805a05a40424f8f890e0e12761c2ad1d853e3605084e69f1701cc7694f858b063d223dbc6e50f6e17423e8c7b70dc91f2e0bd8f848f8f0d8c03b849907211ea627e84788b5f16e41c7c36300da0e3a003c5af0bbe19943e387cb0fa21d2c3d486ef0abe001c0954f89803e03327c3c17d1f0b00fc04c478d8d92147c2a7473f8fc61cfc17c47638c7a19da20dc48706b6081c2d9841b052e3dd2258c7630f9e1e342584f83839e3b0a23fc171013111ee23d84d508fd106e20d83849f0314040d24f7f853219922abc5570aaa1d9614b81f288330d8402484188e2b037c095441b8e2a1d9220cc41b06fd103e20c840f09cd3df63a587ca8f8b1f3c3e24f7b8b720f0c2cb85dc9ef3073c0fd40898eb60202043c17905c10006043800101113dde1ac803106e13bde0b98ef69e6b1bd4380475b9e6a1d6a7bac1c70b6607ca7b9c3490f77149c0de4713852e099c38987ba8e2b1e6438a4f718eca3db67b685cc9edf137420e4f6d8f321ed2251c3590b1e0dc2250c4a109b6128a76fc0791dbd3dae25b8f6988ba127a7b3c63d0b4215fa7b2cf4900b61ed404286e38f321b8a7b1c177057f01a404c42bd857a0c1415f4f618b2a1772792c1c51e491eee0e385ad00c207ca1c5c36307151bb63dd86ec852301cc1c7428d85220bf41464f5f89ea3d7628e854a9d8701e47614f5b826e149424f4b57821a140423c4ac59b122d5c1918ac49b130c641898315159935266a486c30d822aba6a4caa70d7e2aa226cc4d909a60d1c35a415582aa35140b48d8882ab059c0b68d4882a3055400c81509eb30b447a84f579eae3d646b5820d1b153d6610882131ac93d5e63c8c6f041e31aa7aac1cd008e077a7a9c3350a2213227a8c95b05ae2d527a7c4f5097a152a7a6c6cb0a9d3d2e3ed87218f7a1c827a4c5ab0ba53d1e10f823c83cf16940f3446788ce139a79fc63d0cb106fe18082fb0a4206fa0ffc34503fd3a3e11e86831d1d1ede3a587b683b7071401a822703b519fe34486870d9919ee33d856d0cfd03ae0c980eb09cd154e0828f3e8aa3154c26985509e8b1fb43a4c2f90eb21d227a1c2a30fce1ce63e687389e83140423983549e7f14041aa41a9832206a279ec5210a953cee22f86448f831f443e04f39803615fa3e1c7bb0f853cde74a86de8e1b020c3868f358fa21b82799ce950f613cc63b187cf0dbd3cbe199834e9e5b0c6434a436f86b20dba795c7cf0ec53ca60e281da8d2b1a0434a4f2786b216141d6836e9e4b098c2c3803903b91c4e16c87130f9e1cea791c6550d413c861f684e908053c7e29383490d6d3a5e1a28e96899313242994f1d89fa0dcc20f4f1b8d12148c33986b49e33063c19d812103613c5e0c7833f018e06ca77cc3331df13c56328864b0afd3c4e19185f50d313c4629a84c986a6102e3d187a50ea906f60c981bc880b1014264840a9e1f1b5c38146a38a061a8a786c6870d421a8c31e859b0afd3c2e0e680410b4609f40f24f098bce0fd21c9c07707253c1e29a86ab1e0b1f843cd46f18f9a1bc21c9c3630932170c1c94f038b0e076a780c3470d653bfe0e785bb03f53bf627e84229df7092415c4ef986320d4a77bc0e302a51ae634486b89deb0efc7734ef388ba139a778c3c31dd13bbe2e98eeb0f653bb62d2804f06fd3bae3e8870c9dd316e477347898052029e0cb80a68dff1e2437f438d86c60e32773c363071d3b7e1b18ede9dcb007c0ab4ed99db21bfa771c4351d231b6438247739d221dca770c68903fe17042e286b89dbf171c1c741fd8b8a07f276ec4450a953b6e28684ed086a14d43b7c76f1db31f8c3cd4ed7822e041401441118202044401441a78a02069a76ac4fd08ed3b4e1b183929da30d8c2e383929d9f13dc222841e9d9b117423e4ecb8fc61dba374c7bb0dd11ee63e487b89d9313dc20f4ec78d0e1a8a762c7d10eb53b0e2e381fc9d831e6c3c1c7e30f053afe37a879c8db31b643b9471d8fae1c7275ec7d50f391e263f187d28f0f1e943c446d78dae1e1a75bc1910a0e3ada359c6890d653aee2e98eb98eb61f443d94eb7865606a23ecc7310f9a1f6275ac1d71ac93ace36d87dc9d631f843e94eaf83a2074c1874e9b8d023a6a74ec3311d393ab63a786f58fae1bd2755cea1069d03ae07581bc9d531d3c397c7d70e5d3a9e1b2836709cd3a96077864708f13a8e0c684f303393a863ea874e9d3f0c9c08583549d3b090c1514e9b89e61a5a74cc11303153a5e0c9813503793a563e787129d271fb43abc34f0dbb1b743ab472d8dba1cb2747ce8f0d553a463de87e89d1f1fa4394c7bd0e511c8e3f187229d1b038c0144e8b832606fa744c45d08f11f563eb87d49d0f1d34742c7e30dfd3a0e3f587078f4a1c1a3f0c7e30fc13a061a98e7f8fc21f8c3a646db8db61bea73ec50d0a69069e0c8810d034d0d5e2b9856b032606f409b81350cf90d560c881a685cb0d5c17283549cf706342768317033939e60c78511066a06c229cc3ef083914de29c84c70a6d39de166833106a9) (q (ReplayFast.packedGroup 6 0x40e630586aaa06f1f84354503581ea06723ecc7d904dd1dce3558773086d101e1f68406a0670da40778476a06304641aa474b8e961faa817c77f0fd53d167a286ac88cb1194273502d8cc61aa2815c4db08e940a628e84b30a9916ee2dd81f88e5b1cb43ba50278ed61be23c3c7870fd50e3e2e1838ea04b1d2c3ee502387ea139a810c04b03bd407e2cc81e0a03b07840ef8561001a3de280dc4fb0351406603b838c8b6701641d385b3010a3cc41c250178b3201040f14e8d80de3a327c4c06f1f12055a80ac0590105404e0398f9ea02301c43de500f8b5a174a806c73f0e3608ba805c02d07660dc2804c04703c53fd60258ff4a00f18fc12942858096168c14281e4a00b1e142475003805a059c20d4f0981423c22800c5ab075200bc2c385969fff07441874ffd8bd207422aac6e30f6a15527fdc02b01053fe6015805501051ba613e81e48b2f1edc04144158dd20772024c59707aa012420a4ff7880e1dac3c74ff58b323fce13d81e49fe301e47784dfb84ca37ea1e4c5b907913cde2d8802b1e6d37ee2c881dc8b27164c6fd4fef87de17aa7f6c24905751d863b086e501051ba637480f887b3165c1ec85dc9fd716c402c8f37846e020c79b81f087930f2414843cd8b720f342ee4fe980ea3bfa7f3cf790ac2078a7f2c27503bd3f8e03082971f253f467e887b29fc3044c7444fdf826203b27eec06902ea02627edc59903c53f6626d854a9faf16940f14fd582be12c6031848709613f4e02081de832b06542c38eee9fa33bac0ee46e98dd21c427e7c2c303093e3e08583270a0a0d52693c5870ba5109e02c820b1f21108621084d7084d1f5e6fb8ee08f130d1415d406380c63e3a1e8c3d10ef61e246b487d70f931f2469345e5861e179404f47418e421d02793c5330e8e1e72768c249050d37fe239828899ab094478b409f813e07423c4cd6907a201ac3de87891bfd1f5e1e8878980d63b422ebc3f91e4d0f4666a85d71ad21e241e887d71a4d3f362158d688baf1e2466a83d10bad3a761a3830e99ab342c66a8e9c9f9713e434e4de18dea39ea692c2ff035134862c085cc99ab35a40368cd51bc2348266ac789078a0e546b48fcb1a5234942d6858501ae33543af8ee08ecb01843b24fcb80da35a42168ed30b7e35ba7e4c7810de53f1e2df8ed29f8b13d423b4fc386923f062938e8a9f7f13dc20e4de1885a3b4c2df8de09f7b041c0764ee1806e3b827ddc0430b2e0dfa2ebc5d71ad13ee626e854e9f6f0d140dc4fb5849603b27d9c5b70ec53ec612780ec9f0b14140d24f8188ee3d9e270841e9ecb13742a5477b80d61ef23aec77b0eb91e267b28d0a8baf18746ff45d58376136c3c445558bae15542ea4f659e423a72791c52103753a7674e8d689bff10b42158dfe9e4301b41c64789837206ec182830709ba03b43c44f038a4e070275cc3f1014d37ee1fd836e9bef3ae47814df59bee37ec1d68df49e2710ac6f34f038b0a1742770c3fb1e4d3a762158d669bef0e841cb8df69a5b16741bf47e38c5e15423ebc61d0f911f3e05980288f9b0d142908e8a8f9310ac2148d2c8f7b17047bc47af8dd2002a3d6c5c70721106e1d48f6480cb019420d47ab839e3b8220ac36108291e961d28f848aaf01842ab47a386c23d9a0e2c1c51e051e663408f128f2f1a1c7914795887a3c820cec18d033906be0c781ae8367063c0d9469b8d021a6a0eec1c503b9067e0c6819e834306340d0419b831a066a1b5c35906d50db61ac836c8eb30b1474e41b5831e06d20d8c18f036107d60e381f4870b0d6c1c241f1838e07c2356c6830d591aa634186a88d2f1a0434b46998d021a62355c6830d551c263ac87088dfb1d6437e477f8f4a1dfa3b6c7a50f451d2e3d2876c8dab1d2c36a46e58e961b923a2c7990e891b4e3cc86d28ed71ef43b547198f7a1c62398c7cd0e611d1e3eb87468da31f5c36847698fae1da23c0c7e30f011cd63f187348ef71f243bd445b8f9e116a367c7cf0d9d157e3d7855e8f271eb42af47918f56157a268c79709a11e3e3c984d08f031e3c268477f8f2a13423a3c79109a1116e3bf845a8e8b1e0422d42f98e8e0be23a1c74305f11d063a282f88da31d0417c400b8da2002a367c6cf00151b4e369800a8dab1b540054f7583223e027afc4fb1e793cee2598f5e9e4b01947ba429186c60a420ffc1cf03fd079e0e681e69e2f1a2c79d41db8b1a076a784c3651e111a8e34386a28c8b146478b4195841e3c92076c19501d90886345864483a3074411046b18d121ac235ac6890d691ade34486b683f3073c0fc43f586ca0fd20d1c191034506960c881a4835706440d541e5839a07920f0c1cd03c1078e0e681e283ef073c0fb45eb8d1a17aa350c6870d411a7e343869e8d3b1a1c34e439186c60e42129c1d304a5077e0e681de8377064c0dd41c1832607020dcc19303711a9634386a49d370c9474d437f86c20dfa3e3c5c30f8d3ebe0388efe9e370d1c78d4f1f8d123c7a776c3611dd9105620a837e9f5b0c3418382b883f700a42b781fa9f57117424d4fa9825a00a20f9c5ad038e3ccc0f94fa780d63de27d2c0ef03093e8e1e28ee69f4301b47cfc5bf1dcd10662ce84188df71bec17c87a50e8d1d9610487649f3b01ac04c4f6d87e2108a154c2a9061d1d7e7b6875e9ec7010c1ed8f629efb073c15681f69e0f) (ReplayFast.packedGroup 6 0x169e27e83730b4e11d2844c645067e42228bfc239053606ba8bed121051d45ee323828ea2af19c48ab4d7787de0fc40e84d179b6a35a41028d769a1b343468582051a2d45e619a8331147545de0238fdaa2eb0ccc1988b12a2e70934187517186c20d8c1f1516f8aca158433e516d8f721c3a8b5d1091e3145a6743834ca2cf007c0a946418c8215fa8b2c06b03ed458e1b9841ca2c3028c0e8515f86e6130423d515d8a4e0d2435c515b8c921f0c3c85159823206aa8abc66b0afd450e2809142a2ab0cc475550b7898242da8a9c5150365454636e8352a29f0d14187514d823e0612139c32704e5452e09485150361169e270841c86eb0dd42d3513f85ae0b92894c5f519c51e261248788a1ef0c9c1aa4f078d063c1a153c39b054d0c0e0c88302a04f0c6487b4f378642409a3ebc3ad0fad164602f8f3683bb16440ee5097868e425a863c45d218d101e21e8406a19b140c8665035863a40d2213c3bd084d400610890008b2700d42c9474586be1d1222dc35f08b51c4e0ae8712a1fb0c8487e50ff8a3644fa816c33d205941e619291288947168c87f403b8076128a818c32320f109ce280903081cb09cc07250bf809e3f5a7ddc507217d0f761ee8fba8f5b01e43d641e7809e079a87ec4f121f945262788f9721f9451e29084bf0a99451627883511d5a43f28a1c3550352027476b51418dba3be289fc3430d5140b6289902ca27b107421084e1015211f4077819a8a9313dc2258548a2771b042878532a27302f48475137824239e289ac50b09da14ca899c327034d167604d80330b3944c628a8123036144be2998f050d5144b629383490d6944ae09a8345056d44a6279819ea24f14140d451258a321ad4358832f0c0a3a440d94f0386923c0a882c2f5066244141a642f98662087c1a682f9220b0a5411c4417881a105c27342a78b0a3d2401887b31d8a0dc2152c2a705de0a920ffc1ff0379401e01785870835039607290068b5f0f742d74f3980d2038c0b8815283bb09a40ee4c4b9e6607c20f9c29703e5309e6098c270732306a621c01d1e710f561ea9104987f30fc1ce83af189530fe61f83a31885448e1df9104a243011c396511f80961cb288ec0cd01b9446e33982c09f2301043964f298eb63e42374c5a30dd110562c8826908290f662dc83d88e1b1c3479451198406020a88bc5b1075a08143eb51158a3606ca889c75d06dd44460cb8193221f01c4066510d89e60c9434c510b8c8a44267438350a20f1d3c1a64bff8e421d4a3d7c0c717fd16763d780f880cb0e9c032448782c6121c2d944138b3a010c1eb8412985730ac609438589020e12800c05b20010e1602d8384a20b1674209448d891a23ba209c41306fd440e2b586029f3f2dd435f8b76878f0f1c7cf4bf5872e2fd2615cc1b073630aa880c51121911c56240829300ae056c38a46ad866a0d4214ec6ad053a08ea3cbc4ff06521e5a87fc27d03c143f6058819ea1f717ec2ff857ea04f10f427480b1033e409c20350f98b3a166c23a50f78d8613ac83250f58e721d42346c68d21e7179c27343038a02029404e84e7060606a2878c4ed206943be75b8045215d43b60a08147005143ae22386010a06117425a8373070e11d429c8f14a1d3143c341818d09da1d1a873c45d0949439622e84b508ed438e1b083650839101e2748406a1c317f42fc857ea1bf1934329857ea1bb0d1429281490379436e285850f176943661f583e50b723b4a86bc345026a06e286ac525026e06ea869c525026e06f2868c3410c163a3a867c345028a06e2866c60108490e1e2ec838707c5432e27084dd093d43260d982339db214ca116c23305d208b2863c4b7216d43167278cb9073a396a861c3af075a332a728ce51195a0eec72b50c18bc60fd285fc32b0d4141de2839076a15f141c85750bd862a41ea6efcc871c0e082c6ef50b38a0e42ca847c10d1ee9410e193908e8f3313a48218798a177180420e50b988ae13ec3c650978ce6425a85bc10d08ed42d627d8e9e8fcf1f9c35450b3821642ba858c0bd1d6d1b1e27c851f0d8e153a857c32b06a942b6063860b047942ae05e81a4a153115c85250a78ed61c12852c51d0976152a851c723047142862e281f8a13f118c076508d8a360d0c331908ca13b01c40fb509b843e07ac11d50998f8e1eb415c5097827a0aea84ac3430a361aaa849c44d0aa1424612b873e84db1cc4136508f8216068a396c59f03c510de11e872d086d423609486ad1d0606d2845c73f0e3608aa844d0830479421e03a81f6a10b167c0f050838e0e1caa840c1eb0471097612e81a0a0ff112c27b878ca05313d4814507d8b46167c352507b843e08ba83cc5f509de1a6a83bc32b1d8d41d62778798a0e70cac0d350718a3a153a369c6d30f2541be19b86a8a0db0b447974fa5823e3e92835c44d09ee152a834c4dd0845419e7558696a0cb0d3c831cea10d31418623c84e10845417e36490528fb30c7c3ec8696a0bb1ce438145a18b420dfa82dc5c103f141663f086aaa0af118407650558d96414e22b8550a0a3146406381b4a09f117424e42a183d60a82826c0ef06a9412e1f68436a0933d94211504781de0a32822c1130515410e3ee876d0a5d3a467488436a083148474b503f9e9608aa7a2c6830cc6090c7a2503d9d0606ca81dc5c307151dce28b83ed0ee5))) (q (q (ReplayFast.packedGroup 6 0x3b293ac4eb09d22952939c4eb09d22f728c0ceed04fa11ea5d5c4eb09d22eaa757c32703223abc8c0830ea4e31db429a5151863245448e3526f85ae2aaa893c0bd224d49b62fa9204a4d71f5483a52698a220cd4933c5351db206ca932d1090365498e19f9100a4c30ccc77c920d14450a8619c82a0a193144419a90c8a4bf26042548972a4bb142c247525b89562ec28b3c01722cd496679a914a846b0cfc0c78234a4af145409481b4a4ab43f4929cead2419494619b833514c5493e85f9085218f3d54210429f89fe3c5435042359d0a1cd439f81af046a0a7a491c24324710936491824c9a6f14048634a5981d20c3a491ca5912450ace1a481910d120cac75791f281d30acc074475986621d62694c5230d6d1906753864109cd316e62d82131a51348e6918d370422316a699cd331a46081469b425383ae2bfa074c0e90c86094a82ec24306764172926c1f722ca01d40c0524b83ae2a92924c18d031e2662923c0c321ad48f6282810924793a86749902c84b33a847974257831a095c12c81a0a48b0b445db51a3840a32e2163c2c72345490e2928f68a48302a475b523f862609ba91ec0bf034948ee18c8698a473087c18d86d0a3a7090c16491d284bf1c74368825f045548de1629168a46b099c3804759858a1d62028c37d00a118fe31f8658a457090c1364f6b8ce63daa7a1cbb71e862e528e8c34323a1094612882b8a07b0cdc81e5221a4422e52904c5ed0c8e1a6a8e2c325238947ee16991e1206947163f287ed04ce1d5a751d22b16e10a5614a823a81ef049407b42618fa61bcc18e8ea304c23a6a895c6010d393d0e1628b6e8e870cc419b8b96844b089439f426d84da1d0a31ec63d0cf11d061a391c48def1a0c5f546d5868a47ea12cc26304b21d0411442578636095a17ad2090ded099e192826684af1bcc37c873f0e420bd412b822881ef0cf43318f43205903ce07980f70da9324e86b8135192644aa8c3c447230d34a61068d28a1eb3b542708f1c84cf1bd43ea8ea304ce3a6a3acc75921ea0d32919c61d1e3d48be22e922ea4630cc41a8522f8cb6127a8a5c33b229548b62b08658a4572d4c35f8b72a4531f8432d906ea44f1bd40ce51f5842238fa82ec1290a2a0a8c82e81b0a3cf13cc19291e720f1362e8fa8d8aa44b2e54911cbeb2443198c5f0519da33a1d3290fc3150455390e33d8e42a43b146c1a181b0a4370ca432a84ff0d4944561a19114a433168c0208286880b10148129074a3a30d4474391d09933082464c50478c8e411a90bc5990b2a0a3290ad0bf0841484e35f8b0294b304940908a588ae715cc2b5867ca42312d422e8ed586e63b5281ece930d553d2e84a83430a3640f22d1c2870b46078a118cf4b046145ce22e84b509fa0dcc23a4145828a04fc014468b8d1645ca779c4fd1de531b663c8c6d040a31aa7fec0a31ff9483e9078be8a3e7141c0c8907723e6178478f520f97d61afc5db4c0d981a1b42906c31506a5482e38192098de205ba8ddc6472375168e14385a30515481e1a282b8a40b0c8c1178f4b0d35453e124914ea40705bc07790ae843b075410e822a9aef35dc187519d8fc243fa369d19d045d07be19b86bf06a507b60f781ed0da5480610f8228a3ff3a8474d51fd89fa10728fdc525029207028fcc6731fd947de36d87eaa3d7467411451e78dfa47aa649d1e70575323619f834114c531fe6468c7f041e324a8f1d1ed1f360aea7f7c60d1fdd1bee10f86fa9b1f343c6ba82371b1d317e8f18c6f1aea082c6c545b58b6a317a8f0cead06a1463e8c791e1151947d61028d74a3e71a1c8968f1f0a4e16f48de51c3a3862eda8f0d1e1172947c61928ea2a3df0e6c65751ed84920ada8edc0a923b547ae3ef869aa3d306f40378e8aa397136c0de4c5f8b6e1ae262ed1cb1931316e62d8c5d041e317a8f3c5c500e23de28d8c515068640b409491b0a3cb479410682071ac54796636820118d5478e8f18209040e31e28f1cd7b042631b28f0c2cf1309477e70d8c99041a37928eec20f1ac5476e36d9078a3b3181435b51d780d2054a8a8d1510fbd4756120828ea3a7048415151598a0245628e8c51b1e31473e27783fd0d3147368508f8303ee01d425051cb9916081466551c986620b341a8517b81de45ea830c4fd20c11eae29383490f55471e18c8696a38b19cc35c51c3930a0b5c55242e985d20d327f7c5fb1fdd4706089828ca37f2ffc85e517fa2fe133c0d951bd9d4e3c328ddc1d5051146e6054819ea36f19548af51b58c021a8a81cc517207146ce0bc81bca0631f6c81851b19d0606c28d7ceb320f141a62699068a2ff063c742872322fe1cfa7d4c1331f5146b610f822a9f830d240618fc0a35704b482b46958bda1a528d4ce870361466639a872303d60b2c8cc4b57896e11745ab51a781523bf28d2c7d50d3146862798325234206728d1c1eb1ae946867598e9aa33f42f48cec7210df1466e55282cb1729466615082f50471465e03a8f78a32b149c74b50a386663be410f90a30e99464e08181150051464628c8f18a31f2e541668984a31b3ab41a9518b89fa458a8c4ce8706a5461e1b98420a30b04a46a9497f86660cd451547ab8f5601c47e0492392fe04a4491518381fe00a24b1c1bd01d6054a126c963171e048c51d4221849a08824fbc4ef09e627da8c0c24b0051) (ReplayFast.packedGroup 6 0xd8c1b08eb2a3df0ed48f74eb39d6632941cf8ca69d670eac1cc8cae8e1b0ecc3864c2186ca0d841b384fd08fa109407785ed1d6647c22a3d2a721f914ee29d8c2118461d7c6de436f91a20dbc25e854686df0dbc47d4e7d812e0f921b7c36f09e639f48fe88e111a20d843ce86f50faa41e488680a90bda112421051fda3fa4b243ce92d98dea1f5483c83ff22194b261b784f31cf947f61b783611b2e11544685045a3fa41141b0853f0a8a305c6098ea6a3fb0d846cb436f86de23423afc5430a7a3a9a1b7c36f0ebe12f447d475f887a1d7c21c87d5221a0d8437a91fd20f11d7e3ce875f06de129c27988fb23cf1434299475f8872479c470436f8ebe10e42a8843906c60d841f283e30ebe025c964874f064a1b241b752d7866e0d421b7c57d0aea159c2bc890b06de200445e833705ae0d423afc75f11f5479e27b91e69b3b0ff46ce52c988720d8437a87d5239e41e488691fd815217b421088e0a39f0c9437a87d5239e41e23afc4390ebe47de21e88e09d673acc886454786c20d9c27a854708ee30de32380ef2341151e1b0836725911506344851f1d4d14ee2a38c370a8e14ec2a08c391d4d479e1b2836121c6107c2f691af815246bc886504586c236823afc36506c20d9c27e847523fa107c32385ed0152479a386c36306c20ee41d38e4485573b841d6875e85530aac154408380d61f2a02ac0550776020a02dc05b005e1c322c5c655208900de2c580369a2b47dc6df8db307423692689cd151a2614b468f52d588ee168423c51f79fe636d41d28da29fe70edc1cf8da69d8313d42a54835906a031c4434eab864a3aac8864d218cc62ab2603c42b0852301a622d1f72071300e2168c0286d731141b54c5580f21ef2622cec50f663482618c75f006d214e2148c3086df17644294037806e0dba429c8530afd12c60b284b0952335245484c059d8214c20b3c05b005a059c0424a9195262a3435e8a9097f7012c7f94bf397e60e8c1ce8c4497e72fec1cb8bf28bef30142188c548abf177c2fb40f381e6157a7bbc585076a3dda628c581083531262d68f9486df0ffc1b745cf8b02173a5fed2d517fa31441ce8c48a5ab4b545f983a718814b561cc83b317ed444e24b90189fc7158433b436b8b120fe41b54f6787f2162c88984429cab1b048374cc18bbe089c2fb4c4b89fa3d9c23e47c18b5a312a39ecc6d0422082c6b1473b866a0c4c121834d046a1d322abc3350a223c421b8c0310b160dc223fc1e30ac2465a01fc069007e11fa16cccc11caa32d214bc29705b21cec39e8e950aad1cf639e873b0f823a547f151df844e08dc42b45598ab21922730d1df040e08046454e559c960ecc7304cc1a5aa33041ce8e54a5ab0e641d38caca5a702f42105119805e44627f1c6490ab23f8a968cd651aea080c63752cfa31a39ea966c06d013149c6938906ea5970bec17e87c70f5a0ada964c4f508e94b1e645869119114b1627084d708e94b0e27e84749c83390470782011c654b0675f85309d1313d42598e88a57f13cc2978ebd1d354af68f88f3503614aee81a8f35226103de12180f6a08b092416d9044a5731804362869ca56f075c6b44d23863a06720dac3430369316e62d8d22a3e70cac8f951b7822646da85bc501216d401e108900684970c5c12552578676495a8d5c101235527de27589f6a0730d0481c514789ea451a0eec03903b943c618e90f085f31cac17c4f45867a3d1284cc07721312c4619e8b10a3c30c5c8f050598a1e416429952b5866e0ccc1988b18a56732a41d68cbea56325042558afaa55f0c8c34b52ad8642067a955d1f71cf5092e190824aa34b0c648d252a9802e003406041fb839e07ea8f0d1e1033d3f7e07f8fdea54f3acc83a52a5866a44c2951c79d0a694a862578bce9c4708441018e22a53f143c788529d862e3c42943cca9250e32fa776c4e109ae3bb423e529b89c2135c23c529986420672938d2710fd5416682c879aa52f102c172529587fe3382949c5070d494a4626083e895cb0cdc783424b864a2b92083c0110496041c2d15159864e45627dec4611f794a3e1da8e4ca29f064c8a7514586424512946d19306a94a2e18b819ea50b4a14729839d1cbd4a269428ca9250f0e6c658528587520ed472341ef863207ba7efc4631fbd4a0e3318bb0a5033a1c906527f862e0c544da527d866e45428a4c321229144be287912e8f0f1e1c24850018a0610722e2cc751b6a368c8008d6883ff17140fe81fe9ddb3bb4146527b86fe004c2bf5279947e286487e8992943b287452e85f5149d497e05d80289f7b092c7de5183867e29d28c0c5690aee180a7efc24b1fbd440e2b091029e2f0cd41a9427b84f6460274ec3171ea5371627584ed09d227ea6c5c3051e2d35f692f84ab095e2f1a6b6cd8b1ac911a66be8dc5040a35b2232c46908c938a68ae83490f8e06f270bcba915c643f44f44e03808a460a6f4c6f521f9377619f8b1a9bb7396473383a9196d3276161835084a30d1c335825099230c5c18a8319136d321676c81b08467144411981b099031a241248e9c98ff32146488c81040a084463f4c91990a084c1048c7e990332041058dd8990b32146488201041a31fa648ce1704063272642cde91bba081c6424c839c06320c10282111921320e641820b1bb5380e7018cbf040638a293bc24b01fe)) (q (ReplayFast.packedGroup 6 0x212e0ec83631b4634442168daa8bef212c60385f6909707641b18c531806313a424c36306c230fc5fc8bf517e11c365f98c4f17ee0ebc620456f8d76153a225ceb120e907660ec916911f61c342b741d9a2d223ec0ec844b0c32214a1ffcc13117907662b781d907fd150627a878c83b345a447d86c90ace007400a83610046186430e87bd1162078c060854110aa07641fe83f919f633cc1028cec83b300542b381e3003a1ef430e916911f6115c46b836306c221a40ec8df5119612e41f3880981a60f420ecd16906c60d840ec822710920814679880919e921268b4836306c233ec67e8809872e3d9a2a0d16911f630bc27a854087ff45a447d84570ace007400a80230d8e186430e87bd03c603046b483ff1c4a39ac680820510962024058884887ff00542b381e31ad20d8442a8cff044e21a41ff8e1d040a393a67fccf7040a33fa42ac84b10aa17d442452858afa32d28b4c57d0adf15d42b7861095cb1b0457250ab887a10fc4654dd7a2d24a921b3c36106ce0434855489b9bae43c2402c81b100a226c2869288996b22f4360890a995b32b495f8cb4920b242c35e8904a00318048004ce387f60fe467148b189f24a141808ec690c30b0c7f6480f901e218487e88b0a57f0e6c66552959f7611bc857528589f21502861cd97252a36da421d0c31ca1201e4218806a3fb0c6426451f389da4a228f2d2a51d0e1ab273ec4ab099123ce09188f29b6b47f41b183611b2e368c1cd8db49c8f13b418b85569aaf0d847238da090870dbc42148e58752329a439c4ab1db24a923d7c6c3238d15f62be8027003a1ebc43986c523e639f41958523034e053c41e832b034e2392611c769080d23969428fbb215e11bc6ab88ef02462002439c7af23ca2384472843d0a1a22f461185350f3a1f54482907510e543362058350980310f429a47af980220643d7853c9803206445e8c230f5f22f418b84ff0f5e1424291852711de20f4276818d06c600741b283610046223406692bf018e1c0474287091a22300437a879b033e02a486691f711c214c41f6848309a11ebe344801d00463a9c4468193019a1ebc41e52bf907a191444652bb9db21912953c60120ed239627584e911c94a262988ebf21e13b6676c8530a50f0cfc95d481389da13a44095285900212ac4774bfd9f7618a435247d986660d323abc44f0a062ff2177c7d90fbe0bbc3ab5089843e031c84451e586ca0d84282844f017a107a8b8c0bd22b1438e13f8476a1770cac32c41ab865606aa855c50108f9419e1a490d2a08b1414855428b86520a2a7a5c31920cd3c1604b818a9d5b0d841b384ff08ed39f634381910a0e3a9a72acead0339393618c91c89c8f0d8c6d892db0736372a6ebcebf0a6d357619b84c8995304f424e4c7198fa080c6c14c398c423c7a616d1e525a130ae2fa8f36984f143c72a4c238d862412610cf050a5d307e1b1836108aa39f260bc3352291304e48586bf12092ff61b283612175235e29f84510aa21aec36584651209188e27c868706ca0d9c311453d8a7a2412386c19109f61502311c1930c4514fe46882d985b214fa2a2c8fb095e200229fc54506c614fc386839907620eac72d482d8a4213ec2a6470d86c60d843868e49076e3912386c3a5073e393a311c52109cd0b6606d82d88a8b0b641b183610a7e15147238e5f01b60eb472c454581b61514726839b1ccd15161d083971ca514fe1ca856f0ace177216cc2d906c20d8c2a286310a7d151694283a7077a0ecc72442d98a7e0b643168c1311ad0b6629f882d06c20d8c5fe82d90e1a15146098623182d306e29184e6982f0d941b388fb095223bc27f8ec7060222f427386c10a46242a609c36306c2304c1cc83a519551c3641688fb06c60d8416c89050d8622f229fc70d0a7d235e1b18361250d20b61b0882d11ae0e9c1cc870d074a18c46554c13994a0ec465948d7905a1c3446b836306c20ef41d986311c91235e1b18361105a1c3465283b10c6232ca416c4570a7d15161b18361251232fc318853f86c60d8429f8ca919620e5c65b453f86c60d8429f83a3075e391a29fc36306c239341ce8e588a7b0dbc40c448d8852374a232c36f08ca13ec40c446588ae15142a88dbd06c636c429f836f08ca14f42b78027003a0d942bc83670a82139c28e8521105a130c33b814f1bae12346ae482d91ae20b421584291e9515161b7853d08ae14fc2a2485389ee438a2a2c75f08ca18bc8b888d08a870d8c1b0862f07c514fe22b83631872307c611861f10a514f60c8881888cb0d8c1b0853c86df0d8c1b0836f08ca14f6609853f0a7a309c60d83970a7514fe1b18c1f07360e5c96d8c2c8a7b305c609836506ce14fc2a2853d0a86139a2a2c36325924b6c68a453f86ca0d9c29f854509cd305e60983631b623acc1cc853b1b85304e822836306c2305c6d08d9518260e7c3af8d9888cb11941b083631b2a0dbc95392db1b360ea463880db1b2d11961b792a725b611941cd839d18f2036c6da446586de0d8c95392db1b4e0ec46d28c1f06c230ac1b28c210c8e119428492bf11f530861b78363254e4b6c6d383b111f614dc3ce86f525b241e447080a918414b6e31786311b794b261d583971b494a9e1b791fd0c5e3aca8fec36306c247f46ca83a11b3547f61cb83ad1b4d3ace1b183611b420e5c6d8470d8e1a) (ReplayFast.packedGroup 6 0x205418b834e9f5713d425984571e793ca628f8f289f531b248144fa388ae1e327c9ce0321493e1e0e781d3039a0b6c8f682fb1e67044c1434f298d92152278acec109ea40aa786c6c1120d1ebe27587ae9deb47fc1a84ed7868a073c0e9814922353ace28192b8904b0cd419888249d6347c4757c0ef1d113ab628786aa9d4f13ac8a84d679ace23da0d5c50703553a9630580c721193a3622391629d07114c7a74e55839e006c01281d3029e481c0a94e1da07239fc7974c6d89ee412239ec73d18da35ec1018d6a9c0715c400d8ef4908b0cd419b88449beb063c28c83ed1fed378636891069b6b0c748fd4dab9a16089c68c4da39172359e36189009abb0b1482e45eb8bf2357435b84d309ba3b1c17f85ea9abb0bec1838ec709ae17aa6abc8051e0135563378c029a3719547f045b98b723e2a688d1090361340627a83731d9e12f42708476994b005c0068ca499fb044c7444cfb8a42223267ac33324a933ce47d86f299db048c255823299cb17d46204cb59d0e1912652c521100e032c0dd4c85895614ca640c0c9002931c62318141093d314e33786690afd313e255913498830c648318352987f1b0401348ef8d8223ba617d2290e99307e18b8e550039304e0778c0b8dea47c2603ce851cf1300e29186b097ef0cdc18984f30d7e47ea5f9c335241606c2485c6f50faa47c4752869691f73a1432248ef866e44ba470c4530aa1025621e90c2811f02540478028813b16ac2c2839b0b99011604e80450029235e74588d585f606a23abd0bf1f2210822f0c5bd1d8e17843ab48d180e60e3245ec5e10b7e15fa44cc42103ce35a22ced1f10b3a41e2447c51d1f55223627b844d0a9d21de0978139016921a62888c850a61212e33e8c810ced02862f180a107e9212678082dc802b0054746483d802a49ea40dc0152519206600a8eae853f005414f4813802a380a407c0152325051600a8144900f00547d44805802a455a401c0152285200600a90ec8223005408847f7802a43823e7c01521d51f0600a90fa8f6f005486f475f802a3b5a2eac0150ba91d6e00a8f148eaf0054786457f802a15fa014c015005102162d680590b0e083401787571f261d6c04282c91fa2403a3adc5870f6d1d5e2d68587041a3cca386c06d1f4515662c185591f29189e794900a8c471b2c94a905485773e6c15d81f68bef00bc02b80848b270b14918457d859a47422bcc06b1f0d15d62c9875b1ff5159e02c91188a8b0ef454b405f846e017c3e04543a4721d3a075d26b0e9d039e07380eb05f60d5229fd18d033d14f616991e488eb11742598474881b0cac2838473081a1a92186c30d05fe0a1a116c1d7045902d600a80b524bd14ee00a80b90f9d102e4978a8505a62a3a1b3cbdf0d822ea20ecc2d105c900561b388fb0afa07642058015096e14fa246d0391d061912232c3130aad07660ec883d11de102c1b388fb117a242c360801511a212a423290c909da13a440c913911c11196063888c881700542608c1e87ff39ec1b7c01d01de3f3a1b3c3670029076600a81d911f60d9e25f88d683b314a40ec890b06ce1a1c0c984ff1d4e142445e83ff062e13b41b786c11ab90d9e29481d906ce21da1ffc36710310dbe1b38819117a14a40ec890b0d82129c0cc853d117a14a40ec890b066e0c5c75680ef259d0d9e13980150ace15e40d390bb06cd0d9619b850f06c713ac8fe436189da44ec205801c85b3143c6ae41fb9bc21e720ecc57d11f5009e18982d306a1008e18c8f52802b009c468801511f64a140118eb31aad008e013801505b223ec2be92850d9a1d5c27f90ab00460cac857846f0d4a4b6c3138db48047009c00a88fb0afa1b343ab90ab0a8a204c40c857d250a14dc96d87a71b6a1b74313921b1002201400e87f71136223a00ec31725ad005601388d708ae005435d86cb004607ec00e88490ebd008e23288d4803b0d8c1b0870c802b12341b2845711ae007400a802303b2147c29083ff0eae4a54060911c83b3115c00a80230a9e076427b84fb018203721b2c02703f7007400a809883b3076400e80230a9e13e41ff8f1f0199009e0ec85750ace0d941b088070a86235c22984b907c2009c35d863501ae034c0fd8ecf0d8e180a0fdc3ff0c46212c4014027900e150c46b83e10972114c0ec8027003a00541b0802306de18d406b80d30e5a07ec67483d10a76372c6e98da1222e360a1b7c45303b2235c25c86cb06de1d7c06985f6891b235c246853a9007009c00e814f17e635522a1c80311f64a1440384550afa1b343ab88990a86129c5fb85370f3a1e9c37a86dd06c218a406b881b101e430c19b920d10d12fde47d88030afa1b343ab91f68a8711542a1489991f615f436680d71d6d200e47d84551005200640088bd05a62262403c80711f64a141b1836108aa0f9c3178bf691e710a46dd4807897a235a1b7c027003a064c0c8814f06de119440388f318152fe61a386b697ef12346de48038afa07641b18cb51ba636c42148dbc8fe336046e882371a390dbe3f8836f10052fd635e907497e7200441e812311dd2fc662e8203042238ba482cc711ae523a6109820f1915232e6728d6f044e3732458ccdf1ace089c6d44877920a14f2425c1d9109610a42158d1a891b07641b1848d1b61206e40d88e921fa21da42ac3a107763292429c4291ba1)))) (q (q (q (ReplayFast.packedGroup 6 0x352c6e0819518f601e46e483bd07b23644109855502cd0f6603c8dc90b56352c6e0819518f605a41de802d07b235c402786e91baa160c20d8fd50416356c23f8d8087b305a480341959b820f646b88bfd1b5e01e46e485ab1256161c6a581951b223dc403c8dc90b56010c0318d5b1fba0f5c609c0d31b7610ac68e4195841e06525fecdc107b235c403c8dc912560f1454b820512c73b7c6c0492b80f237241db86e181b636ea1ecc0431fad0efe1df829087933b7c6d74079879201e43188dbb1a3a0f6430dc42b1b5d01e61e4807918f610c668e85af17f901e61e480790c6234746dd842b12c501e61e48d1d00f2356c03b8bfc80f71b8430d84311ba101e66a58dc102d20f2403e811f030601f46e084871ae201e46c0807b04060f0c4958631077236ea03ccd1d00f22ff631888a79b5e1b862158dba890f01f48bb863101b90f261e48d71009e3f6a1e4c3c91f5e36021e4c0d318f6080c2438daf0786404c1e48dd11b76034467388a70c2718946e7448783b603546dd41db81a631ec10183a301a2159c2148ce70dc23744775861303b6373a20ac0d318f6080c017806f00e6356c6d784871b8211b42358d4b1baa056c06f841492c73bc46d7490d842631ea1f1c77b1ba236441f18907879e0f7c4798dae87c7083c6b890bf0797172c6cf83cb01b60f8a1e5c395079636ec4838d810b5a08141048d711b223e447858dcf06d63752483c5850ef637442d482ab1203035c67348eb89de0fb426844058bea1012207c1910a4611742078d3691bb0cac94948d5837606e426988d482a7004400681529153037c14c815d025501060208f9c914f0ff42c681db22da3302451d0f11d7e313a44fc317099120f6291883c912b191c3e991c6911f0c5c3a6874f1d0a1bd473c815f033921e6300886f889e4b4a0f9c2132005018603081f290b70ce48cc484589fa3a322c0c4b71a3514f6189853c8abf16042af483f875a47ba07bc2c901ed20f609e8f6a8b9f16a42e745eb8d8a17aa2cac52518e1162e194858a8823165479f41b58a3606d2050c4110141097e1e58fa084af0c6c12f41ed8642095a0e3c1c703d920e68f48962904b1a1c8de42f98eaa0be2410c4fd22790b9e173910483e708240f9481b8a263d1240ac32710351d6618987588ffb149c71447ef8676474a3ddc4af0a6d197e2918c530d69197636291b48af713ac55545498f7632047e144c7a19a14ca23ac33523050a1e8d2874e84ff0cd491b914a84f30b14121923e84ef143478841d3858a45220e1c317259d05ce195850717f9053619b86c1253d049e0908d5e823b345c686842d039e07346bf8d6f040a371a04dc31709e20672012c09b096605cc04d8815004a240432f811d039e074c0e6814d024e0a1c0e182fb057219cc48341c3839a049c0e1885b1152151c794889e83870c5c19892310cba3bd20a6c14d0ffa0b34451414d839e074c0e6828705f647b415c867304fe21e208ecfa90cf100960b9809b0ad2004c012857b023a026c0a6865b0a3a13d422e888f1d82380c8718474829b205404d814d0a9209dc19b8335038609e213fc331066e21140a488a884f320e43f7890684ef0b0c18b83511dea1d3c323886e829b070c0b9809b102a15240a68335066e0cc441f890d1dae229a0a6c2c30a3a0c5c1a8874f0dea117424f811f029a052441f8d11098e22540ce86471d5d053628e845d093e006c0128fab0299070e2a482c3102a09fc32f827704f2070c486801d0e9a1f8428b906e84ef0b0c2a4865f0136205474480ef04ee070c4868337003a307c3a684c7206d070e0e189068cbf05cc04d8569002600942bd811d8cb20474744427f82e6026c3398f290d9209fc16f454982e6026c35d86791e360b7c04d86bb0a3a152413fc27f0cbd19e67e889068cbf15dc2b885690af613d423a883d20e109fe28e85490aee15c42b4857b04fe13d422e9071107a11da0b9c09b102a15dc2b885690af612ec32f82c302e60b6c41084f508ba044c67e84770c8e209433c88950d7641c4794883d88a220f244ac3171dea2402412c4f509763e4c4474821865e434c41241738ad215ec32c84bb0a3a13d423a8e8902e6413c7018ec08cbf197c04d8815120220842b4857b0cb212ec28e8013112a1aec2a484f508ea41c4228837e912b15a42bd8659062e0d4c3a7886f8dea3ac232fc901102a073432f886f120d21e6279831706a619748a8409b902a026c480886f90de004c010907f11ba460406080b12251208619a83310666208482088788fdf1b2489646778c2218d232fc6bf09e649f40f7865d8c8e1d3c609828c85131134636428783a607341448c37050d049e19b831709e61afc09341c3866e0c5c0e981cd09e61afc77a917b183d049e77a9047183d03ce29081bc8137205418b8571038615ec33b8fcf120e0cdc7e887ef120223ac2898e5501361ff45fb801d1d563bd43a685890fc21aac83785df0cbe19748ad409b8a26240427987ef1fa20cdc18b81c3208220e43568d111d563bd460f91e10e9a047c09385891d0a1f847c381b321fe425444a809b0cbe19742ef80f29cab24040e781d305860af415c811f1caa0bec1a28f331072225491a81b09e67074c0e68f329f9f3f3c45182cb109d3f3e4838fd11f9e23ac81688a29f9f3f3c7e8c6bf12013f3e3f686dd066e) (ReplayFast.packedGroup 6 0x373c06d836b1b7500de01d8d71006e3e446e740378002367c00a8dc90b5a16142e887b31d8a00dc480403b802a3724102803d0f6600ea01ec0151b9200046cf803d1d8a010400a8dc9040a00046cf85850c3218ac6e88dbb222e017c67380cf1a3901066e785d70dc100ee0008d9f0b0a403a01cc0db182500be0178dba802b00e463d80150002367c01d8d7101b6187406b80d30c4a36ec21087f119ce373c1fd8227156d00ee01c901718f500e60008d9f0072187401d403f82b20b8a01dc041007e364400a8d8100b200046cf8031009e080c6b88ff5203e352c13e81691baa022401d404f808200fc6c880151b0201640008d9f009e35c47fa8d4b0c4e163c6ea827d203d013e00a8d811ba2013c6dd80d919ce164406a8d1c809f00546c080590002367c01885751fd6015c6734041802a360402c80011b3e00c40278d71040618c46dd857519ce1874020405781a23472027cdc10b320f346d786311b761874429403f807e00546c0820700b200046cf80310ec2184c00083711b3d012601b8166808303446e88feb1a3900fe0008d9f00730ebc02040358ef6374200acfaf1a3a18c46dd8f990c35000600a8dc9000231ec0698430802b000463d803507ae36ec00a802f9b5e10ac0698d1c802b000463d85af078a00d46e440018072372401f8d5b000236bc03b8ef0800300b401c8dc9005e35c47fa8d911866013401f8d5b1fd2360410380e308da37040b681cd186a0e9c0248d1d00de011400a8ce7014a00ac00085b30dbe120474a8f250526055c0db8466809300e403d8dc8807f00b401c8dc908da37040178d711fea364401f8daf00ca360477f8071090d00fe01680391b9211b40178d711fea37046c8816d1fe211cc6c08dd5040e0a5c12a81e6805f00e46e4803f1b5e0f0c7f88d81005e1054774402f9a3a00e46e4802f008318c46dd402f805a00e46e4803f1b5e3fc46c08203005e11b46e083b91fd618746e8403f8072372401f8203008100fe01c8dc9007e01066c08faf00f6347201fc02d007237242368dc1074e013401f8dbb00920f546738dcf0b1a089c02d403f8072372421581db1a3900e60168035072a00fc6c08f991b5e16ac2398dd500820f4c6e080391ae2084480387a502da058c3d88d911ab63cac03a82ad070a3bda01cc02d006a01041e98dc1007e36047cc8daf0b560e542d2803917f601d46c884b11ab501066dd803f1b023e646d7842b1a3a01c401c403f807e1b8c3da820b006a0e5401684731892375201fc035072a00fc2b38d70807f00fc020802c807f082c01a8395005a36440428d71039a013c01f8ce7050a37542c180611ab6011406c8d1d072a36ec21580011b5e05b41e08dc0809f16b401a8395005a1b8c3da8f95050a375201fc059072a3fea01cc02d009a00e41088fe71ae100e601c87bd1ba100e67cc8daf0b5600d41ca802d009a00fc6e080391b223f9c6b88f7d1ab6058c0318f310bed00fe01a83d311e500e6016816d200e35c42d29009223e339c6e7802b18a100d601f8d71009e00b42398dd5007200d463d802f1bf63bac3d987110f8609942368559077a370201fc03518f600b4027846d1b820ef40b689730226079a01ac03f005a013403580351ae216940f28113013100d602b8dc1007e013c01c802d08e63754033802d08e637546fd80351201019e77587b30f4a0f2202bc03f0af200b201fc02d08da3604016804f0072370402b83bd074a0edc63d8daf1b76104c12f8dcf1ba2173c3d88e950eca00fc6ad404f809e364202bc039152d013e0278c7b0072015c2a28dc080af11b4016404f805a1f2c033804e807300b401c8d91008235c4108820518f6020c6c040418b4a2fea01cc02d009a084c107820918f635c46c080410b4a044c0f2402d83e236bc0ca8d5b005a00e46c880791b92352c02b8dd503e61c4c63d8d810ef6374406d88f2832b0efc016c02d00f237242c18194877f07c46d780391b2200b403c8dc91a9607cc7b18c7a83e300e46c8802d00f237246a583c11f3236042358dd50e26444c6ad41c5838a37220eecf991b0100e603c8dc9007207162d5841b1b5d00e601c90bf1ae100e601c8d81077e01e46e4802d03e231ec1088d4b03ba071437543bf8072360401681f118f601e46e482111a96349c3d981c59dd607120f8c04307b605fc7ce41dd872a0ea46d78ec31f061eb438a8d5a807342fc6b880791b92081401c85871a96015c6ea8eef03b9015e235802c807342fc6b8802d00f2372401c8c7b0086015a01cc39500f2372410281e9005a01641d483bb1b5e36ec01c800d078e0efc3858e9503e203543f843bf805a352c0e2c1dd032b11ac6ea4039a246373c01c822702cf03646734039a246373c03c8dc9040a352c01c81e9038a1c2c3878e950f7207c43108dd10fe2157c1df83f70ac20dfa02bc39502fe026406d806d1b760e846d7404f81b6347403688a6805b01e46e48d4b1b82065463d83bd02ce36bc1ec8d91083600b46b8804f0dd23e646ea8d810b06082c3e8402d80f237240b38daf083637040ca8c7b077a352c2c38211005a1f446c0402d80f237240ca8c7b0422161c0b38daf07b2364420d8d4b1b820ef40168ec31ab6015c2cb441b8b5a16a46c08c551ba10f6603c8dc91b82065463d821302ce36bc1de8d4b1f3236042aa842682cf)) (q (ReplayFast.packedGroup 6 0x3e8a024c503225501061a08e8e804b148400d40219e360b8200dc4f908ae3d32009c84f0026189431480630026006c01086290c320122010c62b0c5215dc2b48cfb0a42153c27c86028027006c00980211f86034c01280358c5e48ca010c0410042004c2bb8571039e184401a8e308083004c06d8631004900d601080130ad2073c712842d085234d471080d3004a0f34317855102c638ca010c0130082030c01080db0aee15c400d8fc30c2200d2020c01b002615dc2b881cd0082013c06d80d31a563f0c10286111a7e18bc0f8805f02c5013e00980250c5e1874030805f00933c7c0b1404180260124012862f0c3a018478f80408093004c2bb8571039a036c0698d2b1f8608143088d3f0c5e01040f840218026009430e8631004201241018c61085a3332024c1cd1a5610b47064025839e073402d4021839e07347128d69040632ea00dc01b00420334024804f0c560092027c013009d016e6ef805b1c56080c661405b8422081464a404f839e073423440498036008406680130c4a18c430e8d19006b36dc2168dcc804b1864027401380b600d402d81cf039a004c30e873c8027016c0e781cd0e7a15c42b485dd0bda009402f863120ee016c009801b004213fc76382fb00923c7c35b80cd09ba03748c580c08093058c024405f8ae215a482a84bd0bb9016e01285ed0aee15c406d805b0d96415427c86c70d3a184431a84bd1ec1016e02f805b0c3e18bc06980db009d017e06b80d301b617b40e68857110e017c30e88cb03ba10b46b4822719c1017e0e781cd1a2e343421e843f0856220c44088b1078a108202dc05f01a617b42bb857100f207cc7e1861111fe182c044805a80f3009406b80d301b617b42b881cd00f2140c83484210d461a7417d832908d63a2c3868d13018e207441188b103ae3f3203cc0d701a6036c03c863507ba04740ed809510c904760e6843d087e219446383e1119610b468940798aee15c40e781cd0c2218747e18d171a1a10f4063882e80bf009406b8eb701a6036c2f681cf039a21f442e88b700f20474456805f087a35a40ed861d19fd047645b850320d21084763869d05f611ac7458827018e344a03cc85d10fa035c0e6861f0d8a230c30588ca809f073c0e6811c806b1aec0244025804a18bc319861f0d76073c0e6804f0239009603c803504be009442e88bf0bea22b483f804084bf115c27d878d008107ce06b80d3039a20d443581dd9b56334a03cc1dd00b61874031405b8bda0734709805b01b6034c06b8e731a86342411383fd10ca10ac21080791cc907760e781f301b6034c06b825f03ba34f468391df1c4d077606d80d301ae17b40e6842d19b207741fe88650852108403c8d3884bf07346b4842d1a6107ce0e781cd120907c67388e75085a35020eecd41044e34c20edc1cf039a35a40ed822719ae340c11b8cf683b739bc71282371a75071665a8ef8836f31fc0cac2b105b905b678c8e871ced05a6189827e82cf0c2426f86b682c7022445c409d99c63372044cf0d11ed02161689148810702c48cf90fc80f739444218e6d076a32f203cc5710e19019e8618ce31b3901967308e1b1be6080c6514063839e07346b98dcb040a360a030c1cf039a38cc7078203199d017e42e880b016222b202dc1cf039a38d4709820319a1015e19190750bea40fa02acbf118ba37941058e0a809f034c024c1cf039a2414317873c808319e445c403d89f63cf4319882c807713d42909147097e18cc2a5403989d61b0c62040378a3a48ba01acda31ace22da017d05b21421ac200bc4b91eb9005634186850ccd000600a8dc90002367c00b83b518f60eb437040178002367c00b80151b92161401a8daf0b563aec0178c7b0002367c00a8f771b9100d600a8dc9083600546e480011b3e00bc63d8f77002e00546e480011bee367a017c0170002367c00a8dc901b636ec01780151b9216b42d480351b0100be3eb8900802f005c6e78037005e31ea01bc0391b0200546e48c33186a084c1088d91008235c2017c0171b9e00dc0178dd1002a37240008907079500e600a80391b9100be00a8dc9005e360401cc20b040a31ec7c88d70805f00546e48c33186a00ec020877b1ae2084463d4017806e000400a8dc9002e36041058c7b07960f3c1ef802e802f00dc0008d9f002a37242c28017007235c41088c7b0796035c1ef8ce7055636ea00bc0011b3e00546e48585002e1ef46e885a91fce011c6188ce6807700546e48d9107c6243200bc0151b9230cc61a8017001a01ac63d82131b223f940f185610ac607e40e882a8806f00046cf80151b9216146198c35006e31ec01e8213041608446c88d811ae200e401d8dbb0082373c2e687b31d8a0122020c59f0e5a0784007800d04ea3de42b581d1055207da01dc0411b5e00546e480390002367c01885850556027467387b300763b142eb8dce808300546e4820b03b900f601e80011b3e00dc63d8031002a37243da86e30082339c0278dbb00aa015a027c167008300046cf803718f600c43da86e3008236bc7fc8d1d0522171c80a8d80808300046cf803718f600541538dc8807b00046cf80151b9216147a485d31b5e00546e485ad12c500ee00a8dc9042244846b84039802a071201bc037007236ba01bc963002a37240008d9f0b5a00ec6b88037041236447858f911baa) (ReplayFast.packedGroup 6 0x42542bcc42d222915de1f780cc8a9747c42798fc88007000c45d446786be0d6c233440f8d12103a259cfc320261ff2207c40f211d0dbe06481cf208901e6088802906fa11da001c003121201e483f88de80070dbc25f836f094e01e446f8003119e0d7c1ad84b311da15dc2a48513107622942908cfb068a222c35d81bd2072047c3c3436f80f2237c22684f71e7a20ec28d818f066e1a0c00188cf06be0d742a585510a3a1aec82a8903063215dc89c881709e61e0401b86f30e9a047c1b7819c8aef23b43ff8577084d15a601b84ad891243fa23fc16b1815101617d901a880700341bf407980f215a482f407988ae100c2b48078880715e420184570ad23cec001840510761ffc46784ad084d101646685770809100e2bc84031211101621d8db2880711fc84780a91206000c1ac86bf080620ac40f843b0809100e277868300060d641af835d031e146c3bf878f0fba1dac83a84030876218a23fc8170ad2145c2c1884108ae11fc2bf45838ad2145c35f883b0aff13c4341835d06be063426886fd0efe1d5419b801d006e026c1618fa48af314842b484571d8115de47684ad0ffd0a4624e85c3052111a6341835f06ba11a22b4c569121215d627a8fa28ae3023c8024569894e15a42b88575096620ec3ff8521066e1a0c1af835b11da144c2a488a5068a06f408f84910f0a1e2c36e8027112e09cc40b818d09e2023a2a4c6a7052615222bac6a7097620ec2908e970cf600044768663114915c62b486bf107600944814569894e12fc25987ff11da109e28a84271e1e4a922b3c68306be0d74289902f2059157e09b88cc88a70c5c1698f972069057e063815e8007114c00185211e9d15760fc855986f243922aac1490ce6490a2a4c67b0cc600022a2c24905b6425a1ebc37307ae191c2d392c50bda46bc78e44b9815243d2258c2d710a111a681c8517205d119e04787850921114683a85f5088b1f6c3b58408878b191c34c85ed0b4d058629084fb0a9d000e001883a82bf0d6c1ae85191dc606ca0adc539023903ee29c80cc800712f447086cb000501e636585508007114c00184bd0aa100de0c7835f06ba134438481b08007240c28c80790d9212e4001881711760c6434084bd031e13ec01b808f09de046407d812302b611a446c415b88a20dcc26e80bd1d9d03ee19a86bb1a220b4c44b4037866a1aec25e87010e9e06c429d816502c20d641ad846680071b2435d8003118a123443f400380f21aec36484b9000612f41ac80fb09de00dc40883731a8d03ee19a8681031e0d7c1ae87810e8e1d34380853b02b606c201bc4ef066a01e435d86c9000612f407d8707036244c408f815b0a761d343f08545017a00da0adc35906b605940b08d4f1a9a0f1463340fb866a0c6435d875506a5000e25c86810d7612f40c7855d0012000c2ad80ef02b612c438087031d0a1c1c3ea808f0dae1d343f584ef02be0c6419a8e4d1a22009c0b580fb084e1b9c3e2866520de24220afc8af088a0dcc76a847b09c2217c323918b06461a520adc4bd06b20d6c0af815b08cf36942338d988a8b12f43f08d01006f239c46c803720dd14ee18c86ac89731a0435d818f06be0d7427983250f021d1c379874d0fa61c048f8869701de191c258812302ba1ab474488b4896348740d883351189119e1e28c7680f312f447085190d9201e2228c4f71db901e635d807908a224243ff84670fca1c0487f8f3b11da122490e448f812e060a243c3350aba156c3f287010e9e43fc0d88f7f0d5901e603c88ed0a3a3a0a23fc6bb0aa111a6229801683df1a041af835d09a21b740f740798a2a063c1af835b06ba1ffc481868108d2229423387170f0a1244247811f0cb601e426886fd097a11fc40b8097030603bc8f8447fa16a225c08681a710e206140c182fd05f60b0c03e82c110a207a40eb821480f301e4481446792061a040c7846688d3240c3408515031e0d7c1ad812909221e14233c08f00f313cc277881711be111403c4431915e42c4406442786be0d6c09184908837149482743e3a41e0f8c20ac6c30d822fba1f1d20f07c62ef2209d21b0caa45f21f1c6bd177d0f8619b8683043e0c546f043df9c7e332c1038e2e873b0f7c72b839d1cc50f7e1da83a91c950f6e7ac840a85170924145408f86ba0d7c3a3407986e6130427e810d216e01e47c0846108be077405b808f07b317641f543d789fa468474d80ef0fba476c7c043d5863245548e343d387a60b241668b5487a7256c162896e813b0aac69280a680cf019c04e43cf828a06f21e6c13521ae060406480cb0221039e0c880e709cd0f2e1998f10879317b435d9076829b0c540a643c78b36178c06640138026197a1e1c0130a9101160098044877f004c65243858026355a047c013011d0dc6009887686d7004c45e43098026314a156c0130bc10aae009853a816b004c05a42a78026205214fc0130c810a5e009829e850b004c409427f8026203a0a2c013028909f6009880684eb004c40242658026209212fc013100507e600988008223004c08841f380261fda0f8c0130f9d077600987c083b7004c3db41cf80261d7a0e6c0130ba9058e00987a2823b004c3ad40cd802615fa014c013005102561a381f88113044c2608079908a138476a40638346069417d84d303790186305908880bf0b5c8a4404f89f2))) (q (q (ReplayFast.packedGroup 6 0x205a05bc37308924b1420f4037806e240c0848037028e02dc83987ff095e233c1958683094e0d641ad90af1d6e154c08b80a91076098c6ca83890555098e1af847306e6237446f85ed09d210f46fa4147920623b425585cc816f02dc8398902817f14040a381f9039e156205bc7ff0956240c48485c711d900de08480bf016e1ffc28084a7095e12ac48488cf117623b401b845d0a4620ec7b98fc3022e0c0c2ae40378d8613ac340835f06ba063c28883350f0200dc3a681650a7507be361831909d60bbc3d7412b86920f0a05bc109017e02dc84780a9117613ac36183c10bea21c2004c009000a0d7c1ae818f066a1e0401b874d02560a641a840b7816e44e445740b7834e0c4408684eb0d02129c1af835d0d8602dc0c78511066a00dc3c0811f0e9a32740c240b7a11e02a40d382fb09d602dc8698847081e114205bc50d0d86043427584a703de069c17d908f11be48f405b837304c620cc47a852704fa06f2131c4a9119d07be340835906be0d74608847b0f02225205fc10906b21af421388ed017e098c2bc8273021a22bc0f78893066e304460481e71d4e09a4607457989d623b413186a7211e02a42cf4569834e423c17e82fb017202cc2d4426389561ffa05fc8ed095212ac2bc82630ad202fc3ff426391da12ac25482730d7a13ac1ac833703de30441b987f906b230440f38c0f021a0dcc604889104c609a47a545798d0213ac28786bd11da14dc254835910560dcc4148c1103dd14de1af835d031e40bc29b45699f0a04343fa40bf816e02fc253827d034e043445582fb23963b52099d045017a141491e80fd026514de1a1856883df143c27581ee884f109c35e850f09d61a041af835d034e423c5ab82fb062202a432390d30d2e1f4c3c0818f017a1142243c10b1fbe410c155813b0116060a237c35f06ba063c3a38486884f1ffc35e86a70d1e000c13984271076437445286cd11760b7c1668d92884f1af428784eb0d020d7c1ae818f06861e043a3879b0fca1c042138534822f149422e8105022e0c2c18181f900520e2420d430b8a4a1174280819103763a2c46b81f906163e32213c5790d550bc610f80408213109c2c282f10211100621e88de86cb14942b881bb0b56235a178c8bb02df1af41b2410985e223b44818109084e161440b8591117642c419b86c10a1e1a0c1ac835f06ba05bc29b84e90a5e1e6c3ce87810ed210042f688dd08e611bc62345378ff614dc3d385ad0dba009c449416f866e1b04077850f087a1fec2d6889305a60c4c61f903d0e9a1d4474287e10de2309c0b7865b023e10b421f9115119220c425a92428b2342bc40b41099176109c2c286c10d4e205c1788109021a42bc00184b70b21042683988f080c704dc86990d5060a0bec084806306aa02e426a80ed0ae1042608480fd0ae116b622e85010b5a195490d811922b2106423e45918d9a370a213c2f1102e109c2c889031212171c40b416d8a2205b22e6d0730ffd171e36290771f7617e408e85b38c1e35520e0c52308ba0d240fc915d0382490c2d7c4a5096a404a2d6c50708ba195408c84b508f116ae05981f88b230bc4476442791da24242c28591084e22ea2c8c83b1ee6051c0a08fc3055603242c7458d86be0d740c785111e4d096612c9074888b118c0a081031f69109e28884eb084d0bc6178881687830d641ae844524750bc62c683c1000641cc0d3908f05fa0bec05c80b30b520bc42c888e309d223f22c8c00309d613bc46d42f18152000c1ac835f06ba0bc447e88db106e21b4340818f0a2a17d43c0876708110bc6054835f06ba142c178818f12061a0421387810ece164209cc12f02720aaa178c2f1108116a68d5857104fa06e22d2c57111a90bc6340850b015202e4059845104fa3dcc2cf88af11ce219c44286c305e2087c30586630082491c450459f86b2167c42f885910ea1b0c3ca874b2071167e1ac835d0bea10243b587db20ea2fd436188c488a30d641ae8829103e20c436184508b3310f4298459186b20d7442f8591115d109e34084268b1b44e41e0413383520bec2b881b911ae04cc2c6827c8ae3032c2b84597a1ae119c2b8c0c90051109e3618426896709f47b943c187821ffa258c35b06ba10cc3b78530813b119c1a2850103723a2c09f84dd055602742c744678196433a213c35f06ba063c79342f18a160d7c1ad925d0ae21b5c17887e687830f0440b42eb86be0d7429984670f360bb4175878087830f0409185850a1622ec258883b024a047c48188a5084e3eda258c35906be0d7434084eb0d860c647938467182230940ae846d1811109e19590af04be01cc21344918cba2422233c35f06ba131c17882f31e4d109e1ac835b1b2a11b46d243c18962161440b842707810b9e17382a287830f0428586bb20ee3eec19583591e82305460884670c5614ac6cb43c186b60d7c28584910dae1e7c1e0843112050f06285835906b620a4460868109d61af423388c51832304461283c1096516462fa8408896322ec2c2850b06b60d7c248878b0dba12c4172443189d61b0c299442786b60d7c28584910f161c240c7842703620bcc23384e909d610c22c7c1cf1ee9163626e809c86df032c1b745878d820d422c2c00311f1160e1a888ba808b3dcc75b90af008a3f0a218c431118115c61af835b0ae1057e19f815e8aff) (ReplayFast.packedGroup 6 0x1bb4005414d89da0532004c461001115e627684e913e9159e18c82670d59157e18e819e8abb12fc76042e9866e0ba22adc4390845156627585351d7a41d22aac4c107ad152e1098c98847b181411e42e7866a0b3409081af0e0a1c0c74287290e721d34173446f8b1219243e1846e8a6f03b401444d18d7e2f9a266d0391405000e001859c838f000c0e3400b8006002a258c0030d9d001e00180068933000c3c9446f80061e42234c6bf0545109e73f9038883f0b345c8440f9d0a10063228b3880cf019c86143ff8faa1a0491d8f2d099a095a1e2c50d07950ba61998b3c847b0ba411e43c195f6151c5e9436b86e60d7e262929a86bb1a2c425435b87ae35f21acc2cd22d50d4e1e2869686073cd487842f18c160bc2180d025080d0bde305843d0ee50bae287843d07da1914063860b1d210ab6305903c85470cdc0b3c3151d0240e2047c4eb011d057e21e860b15c9023e83a8ebd180100b619a92810c8900260828ed4800b13f405a837d1f01000e00488bb055a129c1e0800500061614276818d06be0d74286815f0ffe023c2aa912d114a059c3a687810d8a00b2047c585055a057c3ff850d001222ec25383c1000a000c276818d06be0d7432d8673114a0cc404782cd02ce106c3a6811f0e6a1e0417b82a282bf0bac004408f8782002400284991ee50026156858511da142c25488cf011e237c004837302be240a039c5c300e5057e1e0800502be0d641ad86c51e3e44b4725860f00e5023e2c283c1000a057c001835b06ba023a156c8bb0b0a143415642f386120702175c00520ce0f02004c68102be000c2c284ed031a0d7c1ae8f27094e0022156c003062e057c2c284ed031a0d7c1ae8f2705e613220b3c003062e057c8e4408f887a3f0c0618eda8013000c192868102be1614276818d06be0d743c083030de61e6c3e980ef20f214d474d8699015210e432385ed20c1001641d800500061614276815f001200b42c64009800a0024016c68112050026002815f000606341ae835f0b0a13b4288877f0fba00b400486471d36240a016c5850a220014077830312050026001800500120c5c19288c08013129c23d8003031a0d741af858509da14443bf87dd000a057c00485ed221a00b447183730f52234c22e84a911e100b6001818d0b0a13b4288815f011e1e74600400980061614276851106ba0d7c0c684d10dfa067c05484a72536057c047879d0a6a10e43bf87dd000a3bf4004910d1802238a004c0030b0a13b4288835d06be063426886fd033e057c047879d0a6a0ff446f400580061614276815f0012163461483530012000c2c284ed02be163417685110a661e7437a819d01de0bcc119848106b20d6c60a8c1d092a00b400282eb117500261a9845d09fe129c00483c10a46005487c82990d42192c1568c031aaa059a156c2ad06d6126a14cc52305f60c0435b868d00250056291845d09fe1a1c34e8ec70ca20bec180801321e61ada004c0090d8a2422002c0050ab60a6445486ef00290f0e1a391f88783002448443538b0a14440af800309da06341af835d07860f04077819d0de61bd43c0874f05e60d4c45d43c380060c5c45d43c18b0a0f0447684ab0ffe129c288800309da06341af835d078602a40cf86f30dea3a143c0874f07fd0f0e2c283c111da12a446784a70a2210043d383c2880316141e088ed0952233c25587ff094e144400184ed031a0d7c1ae87090dba0f0c3cd878107ff0bcc0d8811f030a057c16185828787057c001858509da14d421c90f508010f06001858509da057c2c682ed0a220bcc26488ba8013002445d85850a1e057c00184ed06be0d748748683031a3c9c1e186fd0e9e0c5c19b83511cf605ac3ff400982b20f041ff883b0b0a0d7c1ae800321d21f9461384ed02be1a0c0c6850f1e4e0c5c29b80090dde11ba1ffc5850a1e057c00184ed06be0d74874879d0a6a1c043f2857f10510f06001858509da0d7c1ae815f0d0606342878f27094e0f0c37e90e90e9e103c09a83ff02be000c2c284ed031a0f02207c58502be000c276818d08d221ec2c2850f02be000c276835f06ba43a43ce8535087e0634234887f00061614276815f031a159c19e835f06ba1a0c2878f27094e0f0c37e90e90e9e0c5c1a88e7b058603bc782855f03090f06234887e82bf22ec20785850d76000c276818d06be0d6c1ae86c30d82240c484850d078214b420f86050c1e1834219888b0ee2057c3a3883b084e004c248c5fd08a313fc08e869c884f1aec896860d0c1e1614296835b00e613fc08e8c4d0c2e1a7220fc585078214b435d86c112123c7c41d815f11150f062c286bb081e1b04484850d000613b420f84b10c0a1adc35985230cb60f04476441f8b0a1aec20786c112121b0c481843d087e237c467865d1d66180417f8fef108a047426e860f0d6d103e2c282fb11761b0c3608903121212441a488df1076222c21e815e8787000c2c284ed031a0d7c1ae86830a1e13421e0c0030b0a13b41af835b180a4972039ced3072601cc7814303800606341af835d0a950bbe260809706e611241f54287862e04a428a8d1084d30d1c33586b884cb02c483d41678d121adc0b382fb04ca139c2f18ec684c718342f54037a2ba11742938f030b5e127a001c003006e23e20a3c44921e9045e1438026821342fc63f4037806e)) (q (ReplayFast.packedGroup 6 0x254489b8335004e2d1429d82c3162a0f0c586438182da49cc176c1e5086e09da0b6c2ed16660bb413b81e50d8a3c6c1e58605070205b45c54381a11224ea176c45b03ca09dc28884e90a6a161c3cd8e85226e148c58a87410ce6181419a851109d214d43cd8e850362047c765818f07da10cc1c084a1094a129c22c878105da3d4a2c3c95108b7079413b84e9086f031c9344277803e294c00f8277145900e6199803884ef13a40f2801f0666288418a82768797098c3628c031aaa19a418481f30e1d07965908ba9003e13a428685350f363a143228a44822b0cfc33340f197ba282c67a8b0481c317dc5ef40a186661c342eb401f803e17ac05086c3168a02842f5852907c6007c19980a10d861aec2f58f1f17ba181428683ed160a087c7e084368143028459980a10bd6007c2868bdd09d60c641e540a18bd6007c05080f101c20794274850d18021e9c36e8b45063215647268ac115660cdc2f18c3f0b0e0d140a4865b10c22ac2070c33301c103c600f85eb01e20794274850d18021e6c3d38ecb0dba045422d85590e59116e55f8b17062a47220f2c93103ca254a078c01f0bd6116c0784499a2821e9a22dc4e90a1a1c5c6008319062a1e6c3d38ecb0dba045473b8ad8807317d401c40f189d2143460087a70dba1c3477c894281c3437402586ed09d214340af8c010b3a1e9c36e80270b3e0d42050c0a109021cd407084e90a1a30043d386dd01e2272c4e6870b06320cdc2f18c3f0b0e0d140a4865b10c226ea078c4e90a1a30043ce87d50dea1e6c1f68481031a39ec81a80f1168a1a0491d91c70f0217c431c845b0f7e1922070c4e912221fcc4aa8953031a14341f6868315ca178c60086070c121e6c3ce87810dea1f5431d8e7b247603842f884988e6b0ccc274850d02be2834274929c8e5b39345594717866613a413b45d786a20b3456b40a189d21434600879b1d9604543d386dd0142175a385c9cb1c9a26f22f5c01f0bd61c2c3608b470e1617ac1b3801f0e1617ac22286c10d7613a4199898b141a114c38ac79716ed1c2e222870a8e272c1c386c33324191c2e00f870b166627e418b84ed07891c2e2f5801f09d21c342868c010f3a1bd4385470d866613a4286815f18021e9c36e85f7241a26e22fbccf5160d17ae38685eb0a1a01142fb801e8e23098c00985fd0e1f1bbc2f045f7966617dc4fc45eb8bd61c3635d912d0cd219bc0f980148bd713a42868c010f3a1bd402285eb0e17272487e8abc8c0726f42c889ba8bd7007c02280a18a1a13a460087a70dba1e6c7658115014217ac73b89de814325442f58918803f2ea438580a10a52007c1f186cd06cb012c301401f8e16028429281930d122ef422e850109ce1c3435d8f1f0c1a007c1fa800f06c91c36286855915c512663a284988e172ea405089e9177a30ac57146fb8dfa1e72248d039177d045629287410daa181408a40a18a5202845d48b2109222efc30586fb17021b5406186cf0ee21bf637a8e168df713a41a0860b1e0e1aec34189e9031a1e5c5aa8ae31c2e0c7412186fa89230d243628263225a004c33784908ddf0ca4329869e8ddb437402586ed00964374377859d20721f943ea9075126a0b1449946ef86320964797842712891bb64b3895d131a0b141898e1c88c70c5479744458a52028602284630141096618c825886171404292830b0172235a025c525088a012c05c80b30ae216960fc81ba8097149422280e70b4a07e42b8804a8aa7308481c411581861b3a073c327022a068a050c5250d0e41dc2838eb721de0284073836488c71b34283832b21de154c1b241e58a1a1562025ce8b060e118c46b404783ca012c02381aa8dd7324433c8ac48dd3092c0cf46e3896a3da201bc1490ce600da017c5231e3600ba370c4af16511b7e4748cca8d9f143482546bd8d12306a355c4d31edd1a8e29187408d2b170c31e406d80d201b4827468d89d613b4505438f9dbe0e3c15e454b9ada152c10491dc8a9735ac1008d7a87bf0f7c2a58ca30416386a0aac15518ca31bc0b58c768d1713ac2748b348d0b098c18480cd0c1e300a33cc31f063a27aa33ac3bd0762329a336c3ed018e4492333c0c70bcd160627f85808ccb044c908465f8612300a328c06d21cd164e32b85928937117424d80771ed1190632d85d48c4f0cc41998b148c3714341f6843d0869185e8b98c372421184e27584ed13d518463198c388bc7143c9384291826e14941488f5a892b12542f145e18d8a1782301d0dd05be0f4c6c945678f3a1e9c36e85668bf312bc44d45f789da17ae18b83ca8bcf144493345e3a2ba404c78140a58bce02941fa45e19e36178c1e9c5e107a62e022f0c3d30bc1052e0a581430051178e78d82df1b2517864b282d31699175e58a8b451c9a25422ead12d0c3e45722e9cb99059a26222e8cb15059a25422d0cd370b422d5a2e7c2490581173633a866d188516be19b8c3e8a97152c1ef45aba18a20fc4728e448b530cdc1a08b108b3b16744b482c512bd167e18c8b788b3b0b341698b4e873b0e74656459386f64b0a231c4d7014d007e00f84632045164618985928b0b04ec2c2458d89d22f7a2c2c13100510b9e1c483e4847b1814844412785be049a0d7c33302420b9c0d787051d0a196c394874d047a1ac229fc3170a7d160e18b831313a1118608f87588017) (ReplayFast.packedGroup 6 0x1d867fe874a8ebf18641c246f1854e1bc43ad8fc30192149c1a491e901a2163a047cadf008a2ecc286808e8eb71d6427487468eb3002c5d846f180161bc437dc4e90a1612ac37d47519c2a082c71c474b8ae6457208ac43d02291bc627485d70de11d1e522870316411c4606392628d431bd435046f193ca40d45a8435d8b7a0d722e0c0ab004d0a9e3a587470e2213a400582a717ce142c25585330f4e1b7495a86f1059a1702378cadb0e1a2c622e0c50b095614cc3cf86f1098e0c5418c8adb1612049490142a78e961d1c388800b0eb213a45f3850b095614cc3cd879d0f4e3a143ea86dd254a1d4423385c10a0e3adc05982a68b8317043868ef916111d6600587110e8e13a45f3850b095614cc3d386dd0eb22c3c16982e48eb30ccc3868027159d1d46512870d14611d2e3a38a0d0e8e002c5f384e90a1612ac299879d0dea1d1c87e8b068933142c25584990a651d1e388874709d212ac89d87a70dba0cdc90684e9095644ec3d386dd227e29c23a3c7110016057c59c474595722cec2a389c48e8326c401c8a008df71bec299428b8caa0a2a39dd03913911cd69418b808e5b3adc05990af08ce073a38bc34319d91c46274800b21b6496c299879b0e1f1f84248c49116411c2e592870314910f061e08be48e070cfc67646fd8e9a48321accaf3062a294c5c5851102cb0cd41ac415d862e13b4288833502ca14cc263815d04651bb63ce86f50dc327e481a8b62802b13fc87c80148da7250487e89188d9f2c1c3608ae28a57308c3ce4165862e1b3c29586ad0de6059460346cf9cf60c5c295816b0d591a8687889e88d0b299c3608a448cdb0c544c741e583ca27b22f9c6bb0f2e13a42f98a0d0bee19b22f9c6c113d217cc5aa440b85c6364c20582d51ea119e681a90fd159519b681a90fd159d199e2fa83008c930ce484d4041818e010231dd0750bea02c41804639a1fa110496046098152429c2034607a1fa02c436945f7887a4b022f9c43d23e517c61a08683124517be2758bdc8bd713b44fc45e38c1610fc78345e18f3a1f545a290751579175e2868ebf094117065a49075158116b62578b2c8b3f292c25789248b3b17048cb458d8dc225422c3c645133d0cee28684a083f71e6c7658fc1092d05760ae81fa85ef0d0417b415f89d2057a143c33b050d02de27e80b688270ca420945498d863a9a29dc68111d514ae276888e894313a46004497887a1b3a24ac497092911fe362868488b312042a443618d820d82222c3130cf10f2e162873a85f30c5417c4365862e3bd213bc3351a21091e28a8872848b13b474e422186660cd451441af86660cd451640ab86660cdc19a8a3080171164055800b087e2f12055c459035e08840e3822108b202ac0d78a5316661914742874d0e1a3c5c18c8af4847713ac11d4221835e088435d845901560d9c5298b3312f2148c78d80c704ee2e2a110c459048a08845ef848d166502b636282630159091622c80ab14a508ee18c84c684430f2c13186c50bc2183c056c3290532076c26a869f0bfa07cc1848220815702b422c81af0156071e3618bdc815702b422c81af0a5202ac3668365017e3714252850d12f22ccc4fc8bdd17be182c81c9059207a11fc3f240bf86320c5c4fd40ab815a11640d7800b12f202ac7b98fc3019202fa055c0ab06662cca055cdc513f2063418b8bdd006e2e2c57982cd204e47842f985ef015e02ac599868101421d3410f87230e7e091c12281c7214610b411d40ad888a11640d7800b015a1aec29583671e3e44b459989f912f21834307866906120ccc0f986ef08a62d8a056c459035e02b425044a586660cdc59b44a197be2ccc1518af288b713b418b84c688b310f40054437887a10fc5ce43c3847610b411c42998652076c35041af801610f45d440ad8d8a0d24388401f887a25b2005c00b003e02b43618b45001602b4360801f168e002c35d801f166600542e385ed13923cdc55e40ad9642007e005801f015a0a640d783818a520f8a0d7c2990d86262453286bb1e36148c3618b990ba6031c0d742998d821aec14c8a6706661b0435d898b0f2e2ddc1698313060732d41a642ed85a60c4c1a6429988ba13fc00a82630bfa0a64342856d052d09de16681ae815b02b45d5801f001625bc35d8529148a0f8c5d4833f1e3609dc5c0812110d212bc5d085010a221aec29483e31e362e0478c87030e721c043b485230cda196c3f78b550232456487280a906d21e5213bc00b0d7614a405683e31e36007c522851112de2e0478c816d8dfa1c02056c00b015a05b45df82eb06cd079687e8ae682db002c056896f0b8e1aec78d8511170227a43cb8f1906062d52056c01f1489002e0b682ed0016007c0568b330a222d142ac8abc815b28a45188a2f0a1e156450b403385a60c4c81e400b85da002c2748b32801700cc0f28277066a144417685350f4e1b740138b0d0b5a002a019c2ed12a1002e176800b09da13a44e1400b89020bb40f28277066a05b45a3800b0a2214d43cd879d0f4e3a1437a86dd03620e044e4400b866a14444a587f3122213a42f1853524d21e6c3ce87a71d0a1bd436e81b11cf64a2c00e80df00ba22a401980ad00150e0618b8e7b02ba1ab2176c16d003e0bb42c6848d09d2294a0b6c1e504ee144419a816d07021a2c29a879b0f4e3a1436e81b1023e))))) (q (q (q (ReplayFast.packedGroup 6 0xa6e28d821f0083182c02041b5853606d22f0c6050cbd166e27a84788aeb216c3a681a9866606a2295c32512150c76165896483530b2c1a64103864e43dc08182ab03510bd64c282f50aea0c744b6893b129611a44be431d930a0bd42ba8951128225bc16486bf13150bd64c282f5004a262217ac98505ea25ec49d894b1242013c030897c85eb14ac17a859b09f21b2c311892512b6254418e83291d8e17b448c808312810bd629582f50b37250c4a9892700c2263217ac62305ea249218ec9370932244a17ac25505ea0c744a48931182e244218ec33f1232250418e821f2292107c0eb89288a5742e4027894312a6249c48d849999e643f220fc0b123d643f2164c4ef05910be632280c70e0e0be20f6c4f1016207b48a443e1858a090c1f044159d2641ba1d9c2750d710d667278e67076632e217ac3db12dd000e06f800285930ccc672421d851e05bc35d80bf0072002c16482b3043a054417a428f807227e40b786bb017e00e4005828f1e3e183c1648359082a0ca4145441589da2f4c2558b8b024a07ec5b1435985920a3c05f816f0d7644b478f860d0c1e19ac0f9845085eb2f4c20a8498851f13b40b786bb0072002c1648bd314a60a3c38086f50f2e1b82164c16f0072071e0e38ba88517181c89641fb85920bd481a416f817e04640b7828b007201141ac8ba8823303c414580bf0d1200e4005816f17a604641a485271ee63f0c8f4916702a620643b081d0823317bc08c40f181e202fc0fd8045051600e400583d317a612ac2858b8b17520cc422d89f883f700e4145800b07a607ec5b18ba90a7a294a0fdcb87149e2d7c5d281210a220c4c13b40f1851602fc00581fb01e23dcc8b380bf1f86149c1a4828b0d12002c2808839014a0fd63a583f4882b04940918a3885170a2c04e816e881f3dcc2338fc3027e0aac073c0e70ae10b66275923a85331db404d42978d8a098c14c81278ac2049a145c28b04e605ba145c28b03f50a3e9528ddd22610a2e0b780bf048f1b1410ec26320ee3eec2cd875e83f700e40058bd3023213ac93a8bab0a7a2d920b7c039001627e45e98c4f0f4e1b740b78ba883b719ac13a81f30ddd049e30783848233026c3cd8e8517524a9452940f19b8a002c01c80f117a503de2768716817f00e45ef80bf00720d9c0058bd3023209cc5b180f71715046605f809d017e049c01c8367001600e45e98ba903b604641ac41db94a614f45b1416fa27e2a6a0a2c70d15e5049e01c8bdf024e00e40058bd3095605bc5ee40bf807217ac01c8367007227e40058039024e02fc343831702ba2f4c255809b0f3a1e9c37a871d0dba39ec81a91c901de051452b8b67171a0ca490d86550492453c2f68af7043a0a3a0a2c79d0dea39ec07783170f4e1b748e4836105861b841458b8a817f2f4c5ef80bf09560b62093c039175103c6376809a8073002c01c86bb01e207ec29581450f2e10f409384ab0a160acc27482470a62288451b87a705a61b7433e8a2c824f41dc2fe832b0566098c2748a5b087a076c6be8455052e183c1c2815117221e5c20f812683b71444298840f0f35051629581fb01e200e400582630d761bc478f912d0c1e1c5428584ab028a0ca40ed869f0bfa07cc13a85e0828b13a42cc879d0f4e1bd436e8679028a26d420a89d28e2b3c7c307826313fe2bec79b85ed08a11bc635d86f10f2e1434274843d0956091c4cd91f3146d1bc652d864393fe2bec87e840f0de514ae0fd80390d76190c83b85ed01e21b040058be70956490421e850b09d214ac298464383f600e407886c10d76002c5068be70a1612ac21e91f30e291056169867c83f700e4078800b082a190c21e86bb1e3e181436184e917ca142c25581fa8c87002c01c80f10d8610f432146859d0e19f618a87d88c8713a45f2824714c910560788415007117de2fb90fc85eb03d417a42a781d23ffa078c2a701e2002c01c86bb1e3e1814274925b0a1a10f40fdc1fb0a61181e33e85e19e3e1834896834903261a2432185e1061d17ce19285f5043e181a2f0c1d122c21bc224cc797093103c600580f08aaf054424c40f1976212ac2748b2101e2291224cc3d305be354a12fc43d25750516586903513910276233809d0192097c2c781cf05fa02e4155814520ad0a9e01c800b07020a9c24c8bbf176211643968b8089332efc005803909d21a1492d8bb102460d0c05043c183ae46b2153c00b00720e041e08be70a160a9a1e0c00b00720e042878bb1054f12ac2f940f182460cfc050c43d10d1026e2858c84811f034475b4039854e026c01c8045011e13a400580a10a1612ac299879b0f4e3a1436e92a514421c3451640a189d22bec52d8315087a155a01cc08f09d2002c05080390a1612ac299879d0f4e1f5436e90750e1a2d1201ccbe500722ce2050c08f00164ac457d80a109d21262050c4e90a1614cc3d386dd1df22c1204dc09b011e002c4ff84e90a1612ac29987a70dba26d438689c88137023c078800b0782313c3ce86f50f4e1b7404d90fd227e29a204dc09b01de0c5c274833306a2028433c82c305150f062098afa81e3023c00583c101e213a425584998a16178429940f189d2126407843c18e8a0f043a046fb8666009a378d1671e05023e153800b0de21d6c04782730df5023e56f808f13ca104e2eb90fc8233092408c841322b1) (q (ReplayFast.packedGroup 6 0xb0c01f804505c62a94049809701a605fc15486050c3e1dec78d808d07a10aa6351863507a23c8435d80a303ae34545744093808a0b7406e86890125028e5b88ac916c22c2c12c8b5281270b8c552873d2222443c05182a9211e0cb2046c08d012634341a5c1d700e10b560eb8e111bc634bc04ac2370b49024e5648b0b211228d2046ca6f1426422453d406b81260234014403f808a01ac88186190c52025401f82d4812b025415a86b285ab0bd403586290c320b741a386b709b6134c16a8097012205ec0bf8d2d08ed0b565528625210a1cf215dc2d505ae2d4a035c04522061894315806a80e3287c0638aba80d72a94842854b1ef201c403580dc856f42748b280dc852f0aec15b429181a23f0a142c67b0c7a12dc2e1841a81db43547ef857080c709f426a84d3037a06ec18280cb0ae20a140764045808a018c11fc601243506d61a18683043e182c06386d1036a08fa031caff00c62eda145c6c503b60a2a0f6c6c503d9018e031879700890a2e1948f1f015a183c14541ed8652098c833829681fb092486b813508ce0b6c06480ff02cd018e03180fd0d8a07b435d833717ae495450241ed808a1cb4025850680c7018c5db4167a4320602072c48d1775018e031804505ea15f48c780e503da059c0f9c6bb0f2d07b68bc87970d761b145ed9145141103962be82f501ca2cfa0b3c31506a903960c8804506521a1c0f686a70696059c7dd9077215e3adc07285e482cf45e435d816683db463c02280fd1f76194c3268beb08fe45e433e874d1d0a0a4452f408f8636087c0f64045808a2bfa023c601008d01165b78bb7008a16dc0478f4320e6018c300844f008e0b7437686ef0cf61d0c0f99221249637c2377c4b708ba07c411741f386362d0c5cb8a091552087c121818d03ae30f40f9435d83261b141ae45b7976e01140478063089e155c8399249172a2cfc1f08bea8aaf180436282630cba114417d860f0d6616dc31a406382b2018a047c04502b215f409a8467049e023c27f85568afb15f459f46ed83ce431a2d2c5a514f515f60e5857c849f093c08090568dc33f4c404401da33a00722e3c74f0cf9169621692b68afb2fac0308a5e82e70344834406380c62f5a0b1d0690842058c35a408f97ae018c5db404595fe2dbc5db804502e626140478b948aaf18042278222811f0b4c0cd8a04808f1b14131912d1e3e16f4228404595fe05cc02380451d6e43bc283808f016614942d2404796de011c0b985570dc22edc59f8a5f172a063c1f0455782e6171c126855686ab297c2be8b9483971b141318127039505ce0b98bb684e30b4c541417382e60b8c8e1898515fe2dbc5028355154905ce123872d24a2470c0b990af15fe03bc3238315069a3aa41388b6e8dc30b8c8e18aa916063ad45b94223816a088a342c3412159197e5418243150d192e04b84c1031517f62f887e48bc32d0c5cb81eb1551141e2838bea8b2f04fc05a45078cf648840004425889213042d343cb83ae2dba0cdc331062a0d340cd874e853b145c30586830fc21c8c14e873e87930ccc16283028337063407a824303350d5607a81d706aa3512137c1d7142509ae0f390850849095e1a78f2f066e2d0a111c42108460df41f8802883371cbc37a819d033609ac13784cb044e088c12b4355a0423592150c21f0e1a2ffc90f4291a26246445c7427995762b5478c81210795011e195850720fa011a117c29121a903f63628bea80c72cfc57f82f501fa018c2fe919b066645220f9c1eb0da21c9439b82390542030c86a922280c72bfc12a80fd06660bd40f985e100c507b6305881a80c72fac11780630d760c4c12a8a051e862e54283832b06aa3eec92080ef0c8e07b413c4063862609545028f43172a297c29f806317c108be5f58683043e0c4c199818f045e1aec5028b951d6e41dc12180a90bda4032117c18f04aa3d0c5ca84630be21d3a0f6c21f0e661cbc390874f045e0f2423140fd85ea07cc07e81ed0b162dba114c509146907b657f8333043e1bdc0f640fd85ea08a45028507065643bc1aa80fd0b2e297a114c2f503e608a417a85fd940a42cc5b7422995fe08a450245b39ad20ff46f542298626141c19583551d6e03bc054865f04521aec83b8fbb0bda191c85e871f0e6209c692582708453087c18984630e9e1c7411481d705362aa20f9cb3f03e62bfa00ac2630d8a00520f9c1f30b66281424c86c514be064c1aec52720ce3f0c8968f1f014a183c1ae4015802a11fc00983090c96362a2f0cf43229116ce8ba82630d8a141c02290b3065641dc1aa8fbb1d6e17b42fe80ef0c8e02a47a190bd0e361c7c74287230e6216cc51a8b4b018e495c7a385e116d116ce18a827904e2075c54341f3a0e62bfc59f91950b65072e13186c508a204742fe81cb03e516ce52f849914091366342864486bb098c34384ff22de0a7a14bc1931f860d248968f1f22c20d72056c6c50b6602b20edc2630d8a0a5c26c867103b51a7e09c81808a7f0cdc75045099d2e435c28480c321a113c6278853e8cf3022c014465fa48a2a92303c0a9208517ae10f85ea8b3b0d1c77d8fed0b3a1ae207fc0ff021e00a2267ce8522fd005625b845d00290f2e26783ca8bdf496487e451b95c202c44f341cb84ea33520e4c1c903961cfa20cc41908d61a72020c51b008117ae02b90910fa5) (ReplayFast.packedGroup 6 0x113c6b486350d6e41a435580d11ef61f2203dc02b089e00fc2f686ed0d761a4403d83491ee60a4410485d5006a3c7c0fe85bd0c1a058c046c20319120206704820b1bc501ee01f86910d0217b435d8b3f15fe0114015844f0dda075c03d8a5f211218147808635010210446f74081868e00ac22786ed008a3c0431a86b7055e104483480d105a901ee10f81d7066601146c4802b089e1bb416e8b95187648aa01fd245008a01ec5dc8b011682362401f407b8056023435d844f0d020c7c03d8ae1163e290c0eb821f031e0cfc115908b0e36090c3918b7f068e031c7a386051e021adc338866b09a613740ee84230dda0202046c44f1ee608242ea8211006a025415a86ed00b501ee03d8b3e81030344695407b95fe015e18f803f83ae087c115871d0b8d00ae01f802b00ae01145378a91151a2a0c53d8aa9032a0b4c10f8f430a120bd202bc03f008a141c02b8b0115922b8455d8b03063e01961688059884e095a02bc02b035a00fc022805716162dcc051821f1e8609c411482f480af0114103803f05a20c6c12b874f0faa015c3a687e100ca0c6c022820705a2095c3a787d500b2015a032d03917b501663a687e1008a41d481c8bec80af2d0483a8b30805700fc02280590c5e189480f802b154e29bc5488a831532284c53d8475032a1a0418f90750bea063c10f87d32122383a015c059203e1874312862f0c6200ac022850700f609c402b82f50402083403280d707ba022c77f8e411c4e387c67c83f9044e2bc2032c065197a33447d7842d18c501ee05182531be50166022850700b22a9c5378a831532284c53d847503be065202cc07b00b22b241688ae080b301ec0228507007e01645858a3505362dca03dc07b1fa6141c015803f008a028c10392511b120d3c3a687e10102359203dc507007e011403d808d154e29bc5418a99142629ec23a81df8d020c7c83a818f0bd5023602b820f041a1b34665405786aa0b445b88ac916c2015c585407b8a0e00ac01f80450146065410392511b120d3c3a687e1010201ec31983df203a37ca03dc02b007e141c02280a3032a081c9288d89069e1d343f0808100f6407436683de8103075c2d2407b98fe3e646f98d691bce187c2148dec80b3075c18d82d1174e2c7c5dd8bb91486323410f86830bea063c845822b04b61c84818402b858600fc02285070146065410392511b120d3c3a687e10b4a00fc01580db0a0e011416180a3032a081c9288d89069e1d4c38c8fd300fa075c6b4821b0d9a0b8c04b817f011a0edc702402b858600fc022807b0b9618c431786250c3a407c2a580a3032a081c9288d89069e1d3c3a9871d0e320b7414982e302b22bfc0eb8d691916085c0f4802b07460ebc7008f7b1bf100ae0eb8e0f1916384c6f2857d00b216c43bb877d1d2a1b940fa80810056480203dc2c3007e011403d81df03d23e6480e85070146065410392511b120d3c3a98719045a1154319808d04a6085c10a83a91c0108b602282c30146065410392511b120d3c3a7871d0d9a18d480880dd01522f5c57f84a30459081e57081d706a9077e03d803f008a141c10381e703c2077c2b08563001a16cc22a86331dce0e74046435595c20d545d345b3808a1b3433b42a987560aa2103c0450586141c01f86cd040d169655d9039160515f602281d71ad2110c1fe84a28a0f00fc2a5407b807e0114314862b2206141c7cc8f79001a152c03d929105c501ee0468d2d00f5152e02283e28a0f01148428629058600fc1f1820688ef0044006815684b3484c580422da0f608b4585420780aa06565538a6f151a2a6412c8a7a807f00fc1048194812b081c04a91970ac2078220dcffd14b108260698fc2832b00fc01a82110baa0a447b9819503fa011420d820901d207f41a481930d12011463f81e103be40842b1800f03a20c3c7ba832c8837081c55242118c3218a478f4195807e3dcc0ca85d484132a9c53785f51531080e10182050422325a101ce2d0406331a103c477040e08241098c94840f38ac1038cc2812b025420d820d041e330a20dcc9f042238f204acdeb1c0e084c643403f807e3d5404a8aa516de491475a8afe869731fc62d8f990696106a251c31b03ae17d45dc8b4108c62ffc900409585ba2dbc552803f1eaa036406884a30c5e187442482af15fe075c6b18d0b012a35ba251c2e3008a2a9401f8f5501ae0364068873d1f320ad42e2850709464a4457f8bd70bea10ec5e545078c3218a442444a39a3210ac6d443ab875619d41ac43ab87560edc1dc8caa88ff034c06d83d088ef38f464f820b1c310f2e65c8ddb074a32ba154d2b3196d09c615d8271151909be1378a1e811b2f2c5748b2717860b245cf403f807e02341548631203e0f2a154c08d0552036c23b81e103be15840068f7918be2a9223bcf5715490aa6154808d007e0f2e5528aff17ae0f2c5b740719a6601c40eb8ded012a376220dcf131ad10f2e92281d70b6633aa046c03f05ba0234318862f203e187478d8aa516de0f2c069825307a10f2e06e85b917ae2bfc0eb8d6907960ff4678842919dd0f2e70684291bf9023616e8347007e011404686330c42036c35b8f0109b6134c1578aa50796079c251902108f90f2e57f8bd70796377c2fa8be886ab2c7c5dc8057843e015a046c08d0553077c7e98093801e003488e408d85ba))) (q (q (ReplayFast.packedGroup 6 0x4c10e8988802704643618b05002645c450540138d861aec0098be5225a196c78f86050a5213b4136844f0522077a136c989095614341998b990ba6049433e874d0eaa1c8c3c1876d1e8e124c21585308027113c78f860f0c1a44b41a4804b0386004c3348a0b0ba617fc276867d0e9e1bd494581c1815201ea08cc3330232018c64881c11b8a14348ca87ab09923c4421c90671f8603241a4852723d203fc7b9827d0a1a0244253818b05860d443aa876d0baa00d429a807325223fcc13d873d152d07067b98fc3019209f409683490a4e47a422780b504220df421041198382046413682731231097621e89708383113c0e0825d0a1a45c41998c91141624644ff84eb1cf909760e083330096324450584eb0a1a1324253800483830704286816b09da129c9588d7d0e1a0f5c3aa8be5053226220e1c3490daa1a8c33981492022173a0e0c005094e14340b5c33304050016293868903263bcc1f883ef08ba164c18481c10936165408d800481c303840e140fd862a4802070c16b216603843608a0d0652038435d91b50d8205ac07e8333160e2f7c5cd914905962ab2070c16b2166097411f80e11419097611f82a304b905ae0b586bb0d82086e19491b5043505ae0b5826f04e205bc4c54271a1622832137c23f02de25f467a894482d705ac137816f0016250448c8981062a1cb44b28207125d09be85882a3136905ae19983170546182c0b5894084db05bc135c94119ea25e2134c31709da13c462083fd1e21096e21f83c4819f032406580ff051a096405a80cf025a060212bc4cd089627d20e1c52907c6070c12b80639d3e410c05c80b300c5095e12b825b160e09760af8af284b71c3415187550eda096c19d89fc84b733d45ef425784ae2c1c12b850d192226d458284ed2072182c3f2903d0dea1f541618e7b25160b643d780ef015217b43238259051908c6076810f0461095e199870d0e9e1bd41518a0d0a5213b494580a917de31042f6822704ae0966227921484af1b346b9423181da04dc04881828387070c1939127043a094c10e82a312fa0b244c641c39922070c11889b5089e0ccc1518a0f123a13ac8a88c410a1a132432385ed094e12bc2d389f28463087448a891b0592243a0e1cc910386087411882539276057c4a2423199ea0a8c4be41c389da0ccc22781c30462250c4a2860b20b23c1c253843f07ae24e2118c44f03862c1c199822d8c1605aa0e1c4ed06661c340e1874f01de1bd494580a9045a109c4c6850d22a2310426486470bda129c830422d8e1a1d543b6833309da313c1518be717de143430b92a1099105ae276850f20b240f4756816b255508a63618b748437086c112c28f056602fa10dc28b1315085e35d91b4841f1b34721420b8d86282a103c2cb0a7d080e276889e84030cd46eb41f583261a241a48f1f225a3f0c20d8f7280cb13cc340831b0162019483a87d30fba1cfc36d825c83bf1aec1f1912d036f19c4335819583ba01ea0b9c33f20a10256847810d0d3d020627986810dfa3aac11291e080f313f403c407186e2093c05a40658bea02c4118907480b3113c9274057812205ec29b40419eaa09aa01fc5ed234d00ae022803f00562d4c5418b731d462b245628b0b043e010402b81ad0452256415d805880af00ac01f8b73008a3a8c5648b0b053628d2020c02b16160114562803f1d462dcc5a98f4300b100ae5db803f008a36240158a6f04b22aec0328b02805701146c4803f00e200ac5f68aa700ca2d02015c071008a3624020803f0056113c04a8a7b15520ccc10f805702e60ffc2f68081013a24b45fb89a482e71f9481c40578d0200ac7a18a8700ae14fc0c68aa1134a028e1b7830a812b01146c4802b089e0b440eb82570e9a1d3c3f087230e3a2cfc199821f240208ac05485ed113240e4227842120d23bf41be83f1078617841a283ce81033a5c0b990d6808300fc0408ae1163e2eec521821f00e20102040c03f008a02045378a7b1552352414d8a12810301146c4803f05a201c412b874d0fc202045f6903916810206168803f00e201146c482570e9a1f8459f81c52072298a038c54b007f2dbc01f8aa480af2a341998f430cbe150c231403f8056015401f8bb680ab113c7b982090baa084401a81fd0dda06da01fc0a30056113c02b86ed05a200fc02a861f00e22bfc1a3802b089e0b440228d8903ae2cfc231874f0e3a480405490690d7209a4338807b88423bf41bd857680e318bc015844f05ba01c463f909d069501c630f862f089e034c8b2807080ab015c01f807b00aa2aec0e28a1e80ab3c6c1a3802b089e1bb416880451b12075c6f986e1167e118c3a7871d240202a483486b50d6e0abc30e805480f7015c16880451b1200fc03d81d704de2aec1e48ad480f700ac22786ed05ba37ca02bc2d1008a362401f802b0bda186431485ff0bf60e148ba834f0e9e1c7402b8b0107822d0202bc2d1007e01146c4802b0bfe18a430c85fb070a45d41a7874f0faa1d3474285ed221a2cfc02b8a1f136609e489c893e807f2a94922802b089e00fc2f686ed0d76011403d8ae11772075c348809506923dcc14882090baa00d478f81fd0b7a18340b18081258d02560228bb90d022c7c570821f0636075c015844f0dda290c0c7833f04da090c5bf8347018e08f404a407b80f6028e0228be8812b) (ReplayFast.packedGroup 6 0x3a1421f87d50e9a471c3868aec8577063c26584eb09da278417c89b6856b32447a942af9f1e0a2e153845d09fa09cc346828b0c8a129c3808e850e9a1c344da815d0a56250a153c0ad054b123414cc6451d0a1d34389428b818e432213dc0fb03da09ec2468bbe84f703ec0f680ad04e6184c27e845d0e22129c3228701177a14ac4f440fb800203ec13cc6bb0236086e52286c314c903ee0f6800114b61174522827901f6044c25b86650f52191c89982030666324428685491e2210fc526420389d613b44ce40fb89fa1174522827904e6080c253859f0b26111c8b983730c9e0e1c07d42038666086c27683330a1a080a13cca45015a299c1518a2084071324101866c84e3453473c4263891a27b212cc317067e4624322421b933a14341b141f99442266c67a8a5283e70ccc9068a2083db052458641c384920c9c08590430272059a0a4c1c30d1e04ac0008a2d16422af40a481c32266272401184a706320cd4444851109d6056437e85471d0a2ccc73c81b3089e000c1eb86f504f22ca2001c05d000606720e1c149000228b45a2858103e62ce4066858b168e46c458a40a1962a04a4050414982922c320dcc373230e48246254149800205240098b2112a245c4516815d1391052635d8149023604ae59086c31689046e19491b481f7077407d402389d6008a009c16f12a100060008013164104162b6922c80c702741b781050372475c06e40018002004c5aa400587063962000c0130002018c00240e180e63f1c8ae406383da09b403140cf9f86149c1a491611ffa0d5c8ae40639ee63f0c08f80c315c62e045478bbd043e0ce40f582390e4a1c9c3ea87390dae018c16186410549018e03189e909da0d248698bb10a1a3dcc7e180c904fa024429391e901fe047c0c584a7019e1aec896865b09260e0c2608ba0819f018c4f48ae3255e41d48868647019e2ea2066c6c50f2d0016000801312de0014139828f0692149c8f48f73089e03342cb80e0819b09cc147844f051613f492d83490a4e3dcc344852902a620e409583ef0176195c32780cd0c1e3c7c35d89e904f61e7408d8bbc800b070c3d580050015046e27e86f50faa47c483c8e9b0436443205dc4e104b1001627e844f0a4e0d2434481931de600141f883ef096a12540fc8011001a02ec08d837d0446312c2ff864f078e0c242da860f0b9107e60fc8f031f7a15c212cc4fd06d611f20a0c4ab12dd0006009814100022efa087cbb109522e82000c26d021e19ec39a8000819f17b4067422d887e12a42974141802605044b780bf22e227a20a0c01302820e041948217842e02fc4b7414180260504116896e844b0fb4112422d847e05ba0a0c013028108968748483086505060a0896e83eb138c6bb414182de13b45df83410c1641647838bbd094e12bc21c83d717410156253835a802701540098b0c825b04cc7b98fc30192149c1a486890326011c2ea832d06ae0a9a026d04502560134108886e81e30df41bd82f280ab004c078814100aa3dcc09683490a4e47a44e981638556423a02acf731f86032413e809101860ccc0cc84ed062e015435d8f1f0c0a058c2868b63087a125c3b887750db21bd436e87a11cf614c407784a703160b0c1a6416382c6065619681f480ab13b419980550a1a2d8c21e929c80ab01545424141802608b40098b7705462b2a078c013028203c435d86c3032a08944ad419596ca00e44ae40f181e2256a0b1cf1f225a16f41a4844f04c63acc300829102c505060ca81410463113c2ab4141802608a4009814112b60ccc5ba84eb0632143473e8b6a828305040cac013032a02fc4ad4195802608b40ca8013046242c44e94231866608c412c895f16da2de428584ab06c5096628782a320721fac3f6876d0dba24cc12c809d158a4724561425993aa274425584308463028c4e9419580260654116c6c116ed065600983170666256c1168b76821f12dc11840e1836e44b48ae860f0c2a01ec3278cd48027004c08780e1029209b459c8b33162a11645a38063139207b45a28abd0d86151a0a4c95100722cca070c04b01c2002a087c0130292043c7e180c91ee609f4048812d0692149c8f480b504da1eac53e8211006a096439e410fa2e2038413680ed968e2ce422c8b1481c303b483381370462024408784a7168e27240708180829345c400989c9002605240ca831709da14a4227828b12a22ce42868b45095610c4361879d0dea1f540cf8e7b0f5e0b6427e821b815203bc32385ed0846461c1af4195968e254459c850f0d820cdc255845b05ae29f20a4c0130292070c1458b450ba22c5436183310a1a09c411d41498026086c2768013032a05245a3827111de0d8432d82c30f1109c62c6861704df07c45a241958026113c292819304de09ec13880ef032a1744276826f0a1a14d421f84a7256a0c5c1a8874f0faa2d141a98b2884df4ad418b87a70dba09ba13dc4ed23cd0656343819484f310fc9514271a56a0c5c73d86f50e9e09be2e8835084371aec36086c304362d220efd0fd1279065628181de8283113c29383491ee647a40a080b50baa19bc334819484db0d1412482db1925038616183608027038400981ed0516004a0efc6552436117420b8ecc823311241eb401382321aec896865b0d86004c03191951f8632440618b990aea2aaa009c1190d86)) (q (ReplayFast.packedGroup 6 0x113c08585f100e22baa085c18d18ae10fc4f740818266000c000804106d60e1c076850d17360c7c275868104860ce45068b07031a087c91c87490f3a1f7c34c86970bda191c212822d179d01c6254810a80a30b14040404189fa3a5c86b8467026a13740648071049e01040148111012201421b5c36b06de2f941c3c525026e12dc22e849d1eb608bc34a917286df0dac5a2800102662fbc5058b99031a0d043418243205a1f9491c8b0486d70004099836b0dde0dbc1c2cbb117ce0e041518ad2870327fc0c683e115f50dbe377850d000204cc1b78bbf06821cd435487e5170227a40c685f115c50dbe286860106de0dc41518ad686e30ca4000436f973600041898333058a0dbc27684c723c212a40549187179d0dbe0998a0c86d71bbc076422f88ba08ba1b1c50917150d860018aca865f0ccc19b89cc860b000c09642a18a1e434c1978305026e43542768c1f08b603bc253909f0542060a194d02d1cfe164217bc2c522890a86048857084670b144ef41b3843e0ce4032419da1ae43740618ba505ee2c720a4c5fd207103e621e89c281bf087c28440c58226192a057c47725523b94060405d8f3a1e9c37a86dd0e1a49e2001c0af018a000c12a80fb0a1600040a4820300ba29944cd83230a8e294c522833301be1322062c02322660314276800304aa00044cd40c5804644cc32a800304aa008c08980fb0002052406284a7095211ec525837303f22912062c05d04aa000c07d850b0002052429987a70dba0d8a02ec25501f2000e02e80af0d1a000a057d1330045000e12a80fb015e01740a48481000606740e284a7018a27a20cec02d17790316087854702322ea2001c25501f602bc254805d02920cfc01181130a1605640018aeb0c8e457c08a8af2815f008c89980ae80072c144da832500063a6a057c05d0d1a09541b0405d84aa052419f80fb0046195490d858b0bda44cc057805d095203140ce870d05421d340ea8e852382452c16189df170a45148db8b8a833b008c2c58481021e2e048db816d82da452a062c25501f6008c2c58ad72362033458340af84aa008c899921b0bda19541948149067e063c08984cb09da27a44da821f0e1a0c54150874d0e7e07548ea405d84aa008c899858b02920cfc07d850b090205648808533046603143cd879d0f4e04a474286f50dba06cc38689d9033a4ab4057805c8367008c899858b036626aa07ec70d17fe03f21b1c70d148907d627281f486c31c440a442d5a2963a1c38641b384aa0b540a440f98002288206fc4a70952299408c8a4a80071f4c3ee8e850db6000a02ec1b30362017406f80f90dce12c444e81291165000e0d88e850d02063c0d981c900050d7e16d81c286b704a413b420d841a1b7c651420d841a47d46f9420d841a23a470542f388d60bca0f2c1e517590d5e4b786c313110d5637f8352833b27640ce8ad085b305bc4b741df80160b640ef8916869711ac210430b88923c72184c4fd25864b1420e845f03b90be627684e912290bce85f846d05190b8e913879c84ff0e8c72f42798d82262a11fc6d312f1008e12a8022833b0c84276819c81e311740c984fd0d7a0fbc07840e180ee03820d1c27f034507ce27584ed123506e6322892480ab06e40f984390a161204299898900aa24620f9c50b0a6a06e62758988804706e40f980230d761b0c3cb8988804706e40f68001124a008c246898a804700040f680fb037207cc4928481047e13ac0118d7d08aa09cc48c8055022a25e211fc0cd131107ce4b781b981f607b4000821d03e606e436183330d76046c10d91311d0a1d34582926f0cf906e60f9823f09560cfc091821d04e644c438087d50dea142c13c833f0d76046c3098869087227a419292bd20f203bc05482b503722e8213cc6bb02362ef211fc21d04f207ce11f82e3066607cc38191311d0a1d3489f857a83e708fc139820301361e9c36e823f03e60b8e522870304e6184a11fc23f04390b66147897685ab13b438842b58a22191421f8ed8855f024433c410b8a1e10fc2a940fb821603ec0f68001055e0ad416a8a5b054e1b0c5f290b313fe126457d42d58072260215ac10b17610abe08580fb17a509ee0b789768383057c4cf4145891a27f2085c0fb03da042c0e081450d8609ec15782b504160aee24c8b04856b1b040568a0d015a126436742afa266002a0a2c10b03da0514153c4e90229051608581c101f607b447d874d0289070608580fb001607b40e0827b226627a424c8ae284f7071c0568366838303ec00585811756042c5d4811503d9042e00081c102161b0410d80ad14cd042e00081ed01f607040fc800b02160a9c18c827b24ea0ccc7ef84872086129c155808b02760604161850d098d0a9e532827b815a294c0af8a668383000452240fb838203ec0f6827b054e1aec361811b17c90a9e15381c517c90a9e194865d054909ee5d881c181f607b413d82730d76046c15386c31922082c582821f09da1aec08d852907c63c6c3618b990a460cfc0639089099e1814379844f0d623554945866903ba0702153c33f018e191438287290d7614a408d83e31e362e045718a8f0517087c84041b5831e40e43f287e90fd61ca438381b484f709ec07d81ed054a07b407d827b054e0a2c2a282af05760ad4253845d09fa044c33284790c8e031c32292690e02) (ReplayFast.packedGroup 6 0x2547ba80a9023214440ad8be48233297450e830120e902560b580fd021600740018119062a0cd4285810d02b62dd405280951731056e19a907502b61f74253876d0861065e1998a2e823300a407e816b003a04347ba80a90232299207ec10b17a605ac18a810b003a00a4001850b0442294c5b180a517160256040810d062a3dd405481390556022c04a81830586129c263868b0af6075c07e416ba0e600720add0750bea1f4c8138e85058609c208cc66720e9042e89c801c82033ae433c80dc81f30d0c19f8b24810304bc12740518662014202ec6f30dea0404951401d8102007407c805d15c6042c3cd879d1d0a1bd432290fd1635042e19d8ba880bb03e4040805d003a113c2ab810b174213b40678b2080bb00740148119029201740ad816b091a104c58d416b937e0bac4f1405d9432289c02e8a3e829307942eb8bac823300a400e8a450232113c0a4855501da2c8c2468bc0829313b40a4814482b7123455a4149891a2c820a2cb25019e2e8a08cc029003a291413189be822b0d042f1410b8aaa2ef2080ce850fc215fa07cc01d13d103b6227809709820dcc1ec84fd0c02056c21240818052291400ec01d010203b407c8101021613b408a410b83da104c19d87a70ace1b7455f859103962aca080c259166503e60768081003a04042748511022a13a400180f9135214d42ac87a713961b740e58602820326bc01689c281db007401480ed020200a40fc8413142d040600e802903f228a2076c98f132e264402ec05d0675020600e8029020202040768b33005a123457b4081810213a408a89c8820304040768a2914360a8c52b4101932e07044c840ed86761e7437a90fd045a2c1a040c14513850076001844f003a155c3758081066a040404b8373098203b40a490d907d60f941ec830900ee176c32384110cb218fc22f8ed501de023c08581191cf6494c582410b8216282c11981ee8217000c0f681c513a90406040844f0aae0404085816b032e06740168aea833b13b40674197866a063c59484a916722af45a2883d00a22c520b5c4ed0a2214cc3cd856702233a143228b44821713b42278557000607b408884a7019e00b4085411183da14440b5410182021a3406789c8820327040e289f08103113c2ab8029010213044cd811914c902060148203032e0204088850d020214d2088c79d0f4e1b74930811105c9065e4c8825b1329052604b8373098203b423883e4826b047c13b401d826a05240cb82a5098204641228b47003a09bc59c401d83da144400e82d114f9065e0ce848d09da033c0cb419d965210fc7234197805a2bba0a4c135139212345064147939a27cc50784eb019d04d60148a6714420a8c516411184ce28ba002c43f0009040621f8a4a81db025c224837307ca1a2422e8523242203b41c481010083065c020401d862e09dc244801c82172b3408c8ac681db025c1b9844924220f941c4811081d313040a340df80522882067c33f018e10fc2f340c9895a4872028c31704860142052c2c506b5023e1a382c08103000c51b4065814a0a7a020c4fd09ce0fc403c4029805201048ca835d000615a47b980cf06921a240c9832d061e03a42ea4041860a00a609b8569008203b4040808f005200040ce8b8717262b4c4ed8b39031a0d040324029811e02040768041026e15a406f90d708ce04d428680c905d2093c088802901220f340c182c3094e08ea06fcb8715a6151c4ed408f810203b4020850b0216052406f808f21ae119c09a80c9049e044401480910306129c26084370f322b8a06fc041010205245df8b8b1636037c56e41498216142c04080ed0082052419b8269044905265a38bdf05922c1a085c0810292042a047c63b15ad02060768041026e15a40478001045e06cc0408b388367063457e8bd503662cf2117c9b104ae2712032c21f00c904ce4fc9075136903b6020813701da04cc1178b7d033b06745da422f808215a409b81330af203b400185831722435c23381350a1a0324174824f022200a404883cd03060b0c25384c6826703b4020850b026608bc13084ed1702435c23381350192093c08880290122060c25384c1086e14bc3cd87e120722c82130c22f026603b42b489d9135a037c4df422f826603b402083370292089492a822d82be2af2112caf31666087c1b141498ad226d44e480df13bd04ce5df810b0a1603b40208b9b21ae119c09a80c9049e04440148091079a060c16184a708b644d419984a50f3a37a456040ed808204dc2b4808f026605245d8813700062dac0768afa8293000c4e8814913c904ce047813702662ed209bd0d501960324088813682930e044e24133811e0a4c0208001026616443a787550dea1db473d80ef026e14342508bd4826f04dc25b848f045d04ce2b481931406283c29290d3026e12dc22e90d5045e1a1c27f86e305f6139c064828521821a92047c133029208940c680011642023c57142258ad204cc4f44149977e04ce1b883310082000c0858bdf16ee0bdc583410b8ad22832076c18d067a0b1415083e1228a2cba038c50b044901060018133000201041c38071070a2ce2040c9ff15f606340a44071800601041c3867b06d6000409980ed01020d0403889df20722b5c0c680010d021f943f08261247101c618f84eb0cc640b43f287d50d321a5c2f68647084a)))) (q (q (q (ReplayFast.packedGroup 6 0x142c09780a081ef072c06689df02d2274a074c0650072001411881cb02da2e02032c0390462001401c806501d203dc52981cb019a28f451b833103a6288207ec4ed0bed03de01c919506b903a64cd9195008e0d72032c03901c21aec01c848109fe019452240e1808e2912039c073225900e60958039000a03f407b821b066a058c18b86c309da113c35d80e11732191406387010e0a3a1437a87290e9a067c0548b0502160d1c10f867d1e8e08e4161860503d21adc12881dd20d1038601c800501ee086c0b183170d86452c742874d03522aaa01cc12b0d76001407e80390436058c276848115c6191438086f50dd24a6405480ef01d2038408782b481fb00140b180fd0d86071c35d812b00720aec10d40fd800a058c0c681c7025603f410d850b025e031c32287050e122ef436c853b0906186a07ec00501ef1aec01c40658d12064c2938349225a3c7c8ca8e8b0ae645bc3078064807300e400040df890a10d201cc2550329001600286bb254e00e405c80df04f2001401c80df0656085a06fd073000900e635d8005254e0acc0e580cd20e603ec492896f12b605a44b240058a520f8c01c80bd089e0134095821b067e001406f802306ae44c4742874d01ee1b0c1768b7481ef086c19f835722621c0409184810d762d54571821f06363c7426e80f7068e06dc35a40f796aa086c0c7815117020f4c16f82431819037e89c8038800b00e4026821b089e120435d85292272008c1ab84c51afa048c06f810b07160014070cba10d862f3201cc1c701c200e41ab40e1838e038436180fd01ee2f32097c4e904bd03f625484e9025615a415a821a81c3038407bd13301f903862b4821b038e04ac0638bbd17420e0c30d87710ed2423c57180a90bea101a06fc15107a60b7c6b04079825e3ec202cc2d3066608ea013c059004e01e407b80e1014a016401380df16e9038602c802700f2038407bc4ab0a1613ac299879b1d0a037c5aa80df254a28da070c0e1002602f402c802701be2dd4300887911ba11cc0d540e180b2009c03c80df01c228cc5ac80f7139d038602c802700f2037c4e9815d146d01e600080278026052407084eb00b201e4026874709d612ac28585330f4e1b740d780268293038427580590956142c29987a70dba228c4f480270666272209dc4ab0a1614cc3d386dd0b821c2a031d12705f6411405e806282331f8439d8a0c81c301e40528bbd00b201e405280e10026013408c40e180b201e445180a5141501e612a80590a5201e406586cd01c1046629e8a6481c3007420540cba162004a03cc059114628344e489b5054627a202cc01d12de00744a8805900f2029400e801f038a249202ac013003a24644c489250ace0152052c2310025016600e8023002601e4293834923d208242ea803500b207fc39e892e80f300744a8894113160a8c4b740718c3241a200fc01d1311004e00e82d9003a02544bc801f00260a9c0f64013803e00740098095131207bc03c4013803a007c005809500262534153813a802700740118013003e02540e5807103da24cc16a895680e3007400f80130396144404a831300e202944b04071803e144418980a50026025400e8071048e0a9c4a34013803e007404a80cb003e123400940cb92fa0a9c4aa407192a209ac48c401f803a082c00e809512de007404a81c1003e002c0388977019602741104071803a025400580e100e225340af898281c30074011800b1ee63f0c070843d01aa034c1488211006a17140f3806680e313a400e809512a2080c285801d0a6a1e9c36e81e4803f087400e809503820524189801f0c2208242ea80350232002c04a850d00e201cc1998f11099207e425384a907d209720a4c96d126e25244898929043e075c0b74071812a252c48884131261007e00e8095029a01c40a481e5003d052604a874d0fc210f481c897c80e3025428681190a6a1e743d386f50dba077c0f2896d029201c448941e5812a1c34129414d812a2524488893112aa07940a6422192fa25b4194896080270074009421d803a082e04a8924819714043448f73013a3f0c293834922ce032c41c858f1e120fd2101c095003a07ba0fcc43d027507be21e897883cb10f44a540718c16154c03890388383008c000891e80e31f943f486d900e106ce2d48b2506722e0a0d3c31320d901e627584648083010403c4005895200120cec4fd0445061619a834c82df0c8420f416b89fe10620b1c20b13d1056e24087348277002c13d413586720a2a093c4a7075503e619a80f88233015c17c410b8ad6049a07dc1590439037e0ac8022817f095407d40b982b202fa04ac15902dd00e61fb803880af056414740298a220b8c299401d812a2b8c04a810b003a000c014810d1eea02e402b80fd021d00a600e810b021a3dd405c802900af015c2d040298052042c04a801d20e62ea45d580df0a661e743ea9075177903f604b810d1eea1304325818302720b7206fc50b0a22290204ac0df012a042c00e816b15e613a40018d890a2204643aa876d0a6a14cc22084a701fa2baa08cc3610006362435682d114e103f604b810d0c96060c161813481bf025406f4057821a34dc02b8f7506f202cc2c24095803a025402b81310276058a02bc10d096e11740d38f75030a060c17e80b30116015a04ac10b003a00a408680fd02d6) (ReplayFast.packedGroup 6 0x161c18f84b506a9015e002802709d600740118013000601ec02b8b6d001202560678b5c80af0cfc2888005063e015a03dc0050026000c5da800902890166002801d00b101ae002848d00d6001400e8023000601ec4c68b79010b33cc878407b800a009c2768013000601ec0f88299028901ee0018be680d701ac002848c80d701ac0018a0c80d70014246833f0a22001400e80230026000c042807b216201ac5bc407b889e02f403d898c810b113c05e8bc100f7180443c81ab081a3bf2004c0bd08920022035c31300af0b4c02b406583da000c00289cd1146255202cc003131501560018bbe806f000c533401f968e000e0028003003e000400f81ed146e144402a8005004e004c227801f006e13ac18c805902ba05944e98b6b169a02f428285230d463c6c3398615018e033c437842321922d6c1bb84e107e2129c0a5849e80b3001400e801f12b500de01b801f16e9015600f8b54809b0b4c2758313000a144419a86ad04ee045c11d8755023e17b4253876d2196156c29a401f803e00de00280a480130c2c1f88008803f0154002801f009a00da02ac01f00aa00dc02c8065035e001404a80bd05a60c7c275850502b20d4408b874f0eaa17b43ea876d0d2e1434323823b0a6a129c21c842309c201ac8b9859e80d7148c13b811f093e19bc334807a80cb148c0c88005012a1a245228ef307e22c8400284eb019e2e84227800880b3007c02a831f00b20b4c286806509d6001404a8159013610c429a8a5b094e35f421c86ad0e9e1f541a94065800a4a5a02cc4eb000a1d1c5d84055803e00dc02a8a65000a0136026809480ab007c5de82d30626001435681110e99012621f8b2b0c8a2932004d211096a0dcc004806b05ce073a01cc335032d00de00f804900aa01940c9852300720b4c2758005012a1a2401b8ef307e203c43138db51392277c28683d500b2191c25392c480cb007c024803905a600142758445035e36d44cd89c90a22015e063926480ab007c0248039000a13ac02889ff1b6a0ccc59c4051800a009a01cc005012a27a44518bb10c2e00e45d04049803e00145de868d141636d41998b44808f001400e401f800a007400f8013128225bc4a8870d0e9a3a1402681b8803f001400e8919000a00740c68049003e009c4b78941008e01444b24049800a00740f98013003e25bc02a89250a1a26042b386170a6a10fc4b94047806e260201cc43f0bf1007e002801e805f3d5481081a4802b1a0c3408bee8017024406d80d30201001600286bb0a5200541f1802f0d822f9c005811b254e46d45bb86cf141a0bec01c80df131500e65bb90d314ce2d1c26c82d11559002e01786c1002a00145f3852907c60d9c0058039141a04dc2c08a6716ee0cd43678085155900e6839800a805f005429483e30d7600bc08d80e8805f00541b38bbf005e29141758b20805f00143ac81371761005600286bb002a00e4017811b0cba011c5b58a3705f62b2c694823d03d900be01780ad001600040f68a3716c641cc4e98499159500be05f8b6a802b00bc00286bb009208c402b80150015015e07d8bd31302015c52d864320ee3adc20085ed0c11015e89691950cb62e442308f72809300bc36180050d762f9478d812b17320b14582804909b2086a024c02f0d7600143618be504aa0c4c78d8b99058a0124582812d009a0d5c0cd8162809300bc361800517ca04ac005906704360ccc181402f800a00bc01c8049015a2d52024c0bf16a100be002802f04622ec400a8758805f1aec0028bb11e362e040958f1b04aa0b7401782c7151d00e605f80cc800b1aec03287970072001402b86c1141a2ddc367804904f2037e87882d30dea1d3c33e8b46809300e435d80650d9e015c00286c1141a142c06f844f0c0203b40248bcf095210fc27685310f3a1bd494580a90842226423582271cd1037e01c86cf00ae00143608a0d09da142c1b390fd0dea1e7406f843908aa14c42548bce81bf019401c8057000a1b0450684ff06ce03dc36790fd0df21dac28580df09522f3c04b852d094e28343678367016212043ca836907d60f9486c8fb3255201dc682848919b503de35d86cf0d3a17b479b40df81fa1b3a02bc0650072001406f896f00ae03a622786bb09fe180434e80f717420dcc8c38539023a176431a80d70b7e0f9a06fc065007203a422a810f0a5a037a087c005007227a403280e901da0d9c36790fd0dea1e74276850b0b3103a603280390d9e00144f4850b0902043c5d080e906ce113c07bc43f01bd03a6276863881c3056c5df40df96aa1b3c35d8a8f03ae35a40f090850ac2158c22840a184fa06ea032c52907c600e6002803900ca028406f823100ad037e0d680230902072c1e982df02a246144b240a18072008c05080cd84522d52050c00500720d5c032816309da4a1c095406580ca001401c80a10046072c11883d300ae08fc4a089510dea171a050c065007200140b1835704361a34000812b0666114a032c039000a0194070805712dd0196002803900ca13b435d814106ae086c02b912d0002113c0508b81052206da050c12503f50196489899300ae011c0b14039800a00e403280e901ee08c406681cb0a1604bc050852d01be2c542f78abc81bf0fb432280c709321c1456b8acb0db2037c6ae40a1839613b4050412f971605a45b140a1866a)) (q (ReplayFast.packedGroup 6 0x44e406640b382c640e405940e98c6e177c330846e813f064c08a406f822e03a408a854701f5012e193804b0d123dcc1a4806f02a6459c40c81a3013e17a43a541f986320c8c07d406f9ee601bc7e141658faa1c74191869b237608aa0aec1f902ca05740ff8cb0842715947f1420b820a1d8a102cdb9085636b2072c0f101f203942a380de84070fec770875d029104ce5e686bf179d02e60998a0a814b029406483410171029619b8333014903ae18a86bf01d60d420ffc165074232fa0fdcd691c46468c647416583f205741db839f196505761dd83b904fd051e064815d02c6051c18c851902c907e61e58ddb077a0e9c72d41f389aa3f620f8ca1114ea123454941ef83be2a3a0f6c751193507961a383b283b307642d5883f10a9078616b82cf1701077e16b82cd151107662d581d9075e0e5c65941d999560e8c724416f82de032419f811a8373036c0dc8f3c83af135c7dc41d389ae3d920e7ca3f175a2c6c5d28ea516f5072e85a91710329071e19b8414838313cc6da41bb808a00220dcc08b012205dc0be80d701a607320d7c0a7055d038639a80e11769063e2908e8282a305440c78d59040a3542076c14d01da032c16480e8819f372c6c98c7d1b42084c1da80ce835b03240f5813a835700040d3c31920c90696322801e83230ebc01881908337145c1784197889a0672000c00112fd01160008044832b000417a41938002146a0c8c0011ecd063e000824c830b00048e1416f800245e20b6c001233505a60008aba82c70004515415f8002253a0aec0011681056e0008bd8829b0004503414b80022f5a0a4c0010885051e0008b12828b00044ee414180022e2209dc00116fd04e60008af8826f00045e8412f80022eba096c00117c104ae0008be2824f00044cc41258002294208ec0011475046e0008a42822f00045dc411580022e9a088c001130d043e0008984821b000456a410180022c0207ec001143d03ee0008ae081f3000453740f78002284a07ac001151903c60008aa681db00044d940e98002279a072c0011349037e0008a98819f000454a40cd80022cc2065c001138d03260008b1e817f000453040b980022eea059c00114c502b60008bec814b00045a140a3a11e043404084bf016604e41578182813712f41f4409589ea153a042c6c91e3501ee18c82d7030901ae0008a0480c713ec87b405d80022c4c26c8ad480b340e473f81a680af144c19b8683031a13cc35f806280ab00ac02b805500b22f9c4ff8b6b031a017452d904117222ce42f8874f0b2213440128be480bb2f9c0308b3880b300ec028805500b20172032c4f3016241d42fa83ed0fb61f743b586db081240cc0d0405980ca115c25f84f50aba154426d86bb00d60164533406b80d62fbc0308b4480d713cc295874f0e1a076453e4065831a005451b8f9f16ea2ddc19a851509e6018e37e8e850fc2454c90e90ff212a122c217878080bb01545068a0b1336272435f829a80ab0154015c0010055015602a8b0700af115c28f855c80ab00040158acb066e015457d89b5160a115c27986bf00ae28848e284bf09ea157426d852b0e0215fc0648db280af1afc820805680b328b481c87ed0dba069c50a405786522b5a02ac001008a014625f9054809b0aa4093804d06b20ebc729404d87764a3a024d1bf0cf9011e0008bc8806f000458f80e5148500ce0008b9480530004552402780022bfa011c00114bd007e0008b3e803b0004912401380022eda004c00117d100160008bea80070a6c48840018006004c0048001003e00142d7874f0dea43c400e89c88027011c009401f8006007a009c00312a100165908003802600a42878009000200140018033000a40e435087e48007000c013801380120004014801d0026011c00282a31281004e1a08005008e244c3059039002613b478390590fca045421c84a70dea25ac691855f01de12e200ec009000a007401180128053000c02c80090002001401480550df61d3c37a90f1141900a60018059004f02e40ac80090047028c2278062801300245168009000a00740118a37006e00a4013850f001200140198005132631148784037800a00740118009146e001401480270a1e0024024831f006e2912024c029004e143c00480050066001400990b1148d00de16982ac8067182c0194029800a00740048924804f00dc004c0050a22009c0f68029001213ac02b8049004e27240028013004e00a400484fd00ae07b42888003017a014459085c1185e0132028c0270052002400284eb0686015c6768b38801300a401381ed0a220014032800909da012602e90f08013002401389c88013009c03281ed000a004c001805100d6002403d85c10e9a1d54742876d21622cac02487ba80f7001400990b1164501ae002801321622cea032c02700af001400e89508053009c0f6800500260074001895500ae2d24275831f00d6273403280f5167a00a430b85ac80d7000c013800503da00744aa8057169213ac288801301f22c9409d82d304762cf425780091659015e002801d004e000c4aa8057139a05745924057800a032a013c005091a01ac2758005003a008c0098003004e015c03d808516da185c04a407b89d60014009801d0006260c30b80cf12e9015e00280270026113c03584eb0d1e0074011800300b2015c4eb8a03028e) (ReplayFast.packedGroup 6 0x9404b801d0492020490c82af05fe029c26e83f31dda167432b8274803b009406b80db0056044c1398009037605bc03d81f913ee012c00e8647051a42fc7c88066803b3d2c07d80c9043e00ca005c02b04e60024022844f006201f406b87570042044c0128097051a0c34323800b1fbe02047de8107037605bc03d924d003a00a40bb831100823d2c27980cb03aa0512010c0d7089e1d5c0698009008a061402480370042187c35182e1026245946c740218042364a01bc009008a00ac22780d301ae1d5c02481850d9a029401b8dbd1b26347c17282e10e9a026474287e1016614640d8811f00e210848348efd033a0dec1f785cd0ca101c630c842d1ba501261e880490d9a36f468f8ce900e218946e5818b085636846d8837306fa4b32038d187098a3c846e181c11b6101260c280491b260b841a38073036e01c435a40498c3e18a43179187084241a477e837d06f60fbc7ce81e502a200a2018c44f00560114018861f0c5218bc36680490112092435180b5098a03a47cc90192076023a05ac3470d46092427e837323161aac29c81f503ca195c1ba8281017502260c28009008a0b8405a813101f203d401680f6809300ac00482730c5218bc02286cd0cfe113c04480bf018e020c85f82f308d60b0c16d81bb003e00a439e804103d20adc1728027214602a43a7820500921bd434986e900d5031e25b802b01123e641c6838b001a15840f1873d005102fe089844f017e03a40c390190f8e148c08b4031889e00246de8c7d006207fc0cf81d91b42372c7bd8db080630fdc1b981491b421de40188ec5041d02fe22782c305b606ec00f81f902de004c0dd8f2f0e9e00fc885812680db092485f8dff1da1012e0b780df022a05040668125026e145409491a9035100ce07d81150bea02fc303920480470d14233810309a606f4745813f01a2039a004c04500120114014804b00d60f8c35d803300da008a05fc0fb022a027c9364023808a0f8c279824b0d76007c0138023034a422424c87010c0a052c37a844f237201ce0858bf91e0241a433581dc80db042c78d82090c2200d47b985d500e6465c158805d8212020a019c029009601ec019805d05c20114014807b009601ac12583e3089e01b40b780b501a645946878d75035a007c11b8132816b361c63780b5217e36140c88d8d0c4a448415b8c5e816b30b42dd8f5680db113c1048291006a08443d58109084100ce022802907c61aec036844f0066419c0b18209052200d41088f7300e6108407481790211010607d813b0082046a036c02900f6012c05a40418192044c34480c7026a1cac383925702e604bc08f8523096e3f7c22e804100da060a019c0450052012c009806b049600a400f80330352008c3a68e850349012e015804b058606140e1807b82da004a025c02b00f645c4025407b808a0f8c35d835f081e3c6c03d8bbd017e04040958111062a080203dc1f90026008c0968201021d012e00981bb03f21a040158327008a0f8c00f814b0066009c27785f5043e04740ca82e10096008c03d81210e9a1d3c11a824102c9047600f80270056410c0548048816b06ec02ec06b016a007c199805c816b03ec08a85f3019101760a59149004d0096012809700ba05d40bf817b0116414c22b81f30086047405a86290511009604b805d02fe05ec27a8fc509b607cc22e854d1e4218b40128da71b7e068c6cd41b386fe13d40e68212804b06cc0f080251b2906ce6d281b31b31073628f86c90a99010e02184f525a902e63a787d50171047693b8fb105b9017602e82db00550176009817b02fe05d4014809701160b748b2804501220b0c03e801f01b6035c0699043039a32440ea805d023907560f581a90ea61c6410c82150b96075468b81931af105261ca8148841f0e541b6402587620092101c43b004907fe1d7802483df0ee401241e1874a00920ecc3a30049071e1d0802483830e7c01241b3873600920d1c3990049067e1dd802483270edc0124117896e045a0c5c3ad0405058e8ca87aa82bf4ad40d9401b803601120aec6230089056e82a804482ab0ce414e414f97be1afc5ee4147828e2d1c35f8b44828f051c35f860b14ca42245824147960e136453341438d7e2622099c34d0e9a3a14391813301fa03dc08e864902c504ce02e86452322057a098c14702bd045e22e849b1ed204c4020409982863ef2034c06923ae1f340a74019831605540ca40118022006404c404d809a0fac012401d803a083a056c0ad03c20c744b740ad83de24ba02fc0ad022e04040ad833700bd01fe03f802481d30fa40ae802481070f9c0ec8024807f13f427983250dea1f54295819f221a138401f4047859a1afc19b831903823aac1b281c701d240f2012c04703262f3427c84570d9641c40238193179a1b2c0128a4b01062f3c5d08133178e1e5c3118b5b00aa14f44b9419395d600945258083179e2e840c98bc501062f3c5d0813303fd00960418bcf174204cc02381a316522f140128bcd05922baa041cba104362f345758217178a17d402390b91652020c4f7421b809e011a10bc0470d92011c28f888c83ff011c0ff907f179d07fe0d18a4b091a2ca20d1c04719f62ca43648bcf05462baa099c0470d4e04cc0d180251495068e57580611651064e35f833509de3392075c33701d5032e27980cb09de))) (q (q (ReplayFast.packedGroup 6 0x74c01182af01fe01e2011c2db0492029c18382ff243205c48f14021832a002c00f82db1d31007e00f81948037013c000400b832a007c0054019936a17d44f1401180122912005c001001600440e582dc8023000400c851d003600640058195002200042a882c3004a417c31791cd009a42fc0144019801600040ca8457004a002416e81130032060a00eced31f16007200cc0af1f120372005c001032a005c00c80510116025c06d80010012007c2a8905f0d7618bc314838d0046002c5798b3317be0a6c529400b8406008418a802b0bea002c5a28a65036a2e62015ce691cd6078472e4021960a0c6401040238cf600245de80e1039e00546e7401f897e000200cc195000212fc00b8001032a00240c4801901c6055c03b845720a618bc0744017802e0002004c0010012005e22b8f3a801300040c78008802b17d457140098012004622b80008013005400b8199000214840048f231d160d14008805f00760002008c0010a4200247458307002203740dc809109ae029c0504009800200ec46880d101a6007c00a81950066234406980170002148400d824b005600bc0a7802300fe31cc63e8c75038e0022017c0b1005e29cc101807f18e900be55e8afb0a262c1453886bf05ae0ab2015c015002e2ea40588ae280233c8c06e801100d1008e5368a77153e11a454e401f99be33840ec8c58802b0004290888d0c52010400084f71f46057c0118521111a006c00b801f06421aec0c68015005621345568a7d1512087c305802f02aa1f943f4874d0da21ca414a834e80570004290801b09ee3e8c00a815f0046223422680350c5e005c00f83210d7641ac0c6802b069e1d343f08723039200bc5a38b9b043e07ac09a83c301863c8c843808703d900be28b90390d522d1458a80470cc625448548b3880570004290888d089a00d4317906b09ee0b0c05683bf098642a41c681f700b9008e0008521111a13dc7d1801f0d76008c5df8b210922066c3f4860b01861ca47458649068a2e02011c0170002148400d8bbd09e62234226803509ee3e8c00f86bb152629d40cd903901861f9406e86f501521ba200fcae30002148444680170036092c27b8fa30d76007c74b90a9004329c45838ad7040e2bea00fc0010a42223400b801b049613dc7d186bb157a25045388b0705ae387200bc02b15c600ac55e8001005626d400f81610c5e13ec7d180311ebe0084000802b136a007c0b084fb1f461aec00b8acb14e201645834017800200ac4da84fb003e005c0b0862f0062008c08180631e7201dc04d402b8002148401b802f089a2234835803d0062444c317802a807b0004290802f111a1aec019803d0c5227a418a8041134e28344ef820713fd0106290834508ce06f409f8196807b0004290802f111a1aec835803321ba12ec0af80ad13d20c541a781190e9900be01b80330002115c020862f009200f40188021a2263cec0188001013a421c04384fb0cf600ec13980ad02a600bc15f8c7f008a008455140498082000435d8521003627a40249041032a27244d382d700cd012601989e9065e0004290801b009227344de89cb1386268416584ef009501264d389e90002010435d852100360124033c0b908c5017e8b381530181012e4e589c30bea1afc0d340498596277a022ce3b1942076471b40418002115c2908094806f063c00040358002034c79180d70a42223483586291ec61082019c0010c221502015c001224e411401581be8063000479180f301a21012015c0d308da020a014c73d15362aac5568a7101d62a3a013c2db0492059c17d829680433484544401f800213ec29080d901aa235a00ed2a901b9004e10f817321061a12007d0bf1f7e4484764400d94e229f40308aac80172f7c5f785f5160d00263178c78800b12f405b4001801200ac1398001000a052c00582090c2200d42938f73069217540dd800f001a0e4c074808323660bca006c07b03fa0114170800c801f06ec0fe804504da0ac40c2800d81ca01bc172874f03da473c076400b805609cc002814b00120114006826d032a002c078805f0299002e0c280a50015003605281bb00f6002e4fb8013034e17d401340058052113c27e800504120a4401a82111ee617542108f6d036e07f41be810909660b82002c009003e009c00982a300090006015827300120114005800d030a01bc6488001001e03348858124801f011403781850002324400e8169221603f2006c009005609cc005800d0296003c00e8026801f02942a2816e801b002401582730016003c00680a5004e052c00ec045003a2ef492a814c803b07e483a85f50fb61c8400f826500d5003e0dd807b03f227dc025800f20ea17d43ed81ab0e42032404f907a801f03ec086813901fa0a1c4da400d803a00ac089800904e60114072824905b60d1c006828d217e11ec2608021242e060400790990105008685f802b05b6002480481e30126003e3198631019d003601582db022600240628657068e0924010806d0b46003c00680330b3a09d4338860d0bba0e440188bf880671a2426f830f071a07442b585dd1ef20f7c018c6330105008632b834704920a0c010803105723fb47cc80751dfe083431980e908d6020a018c6af0ce2177410640218b3a4b2c13a86710c1a17745fc8c7f0c663e6c2018082803b00ac08980d301ae) (ReplayFast.packedGroup 5 0xc6416b8201001e1a3c000845709020024055899b144213cc8a4834d028e45448f081a714a61d3c32380a90bda089c37a8005104201fc85f847f18d5003e00580070006002400090b9001e285416b8a2d0026299a003c007001200440ae8a64800f0044004801514ca002c00480031336288450a80ab05ae4524529800108ae1b2c00381d70aa212f40b59000800f0004365800b000600244cd8a210156115c16b914914a6180400340158006002c00a82d700020044004801b0072288c4ce914920fe295200ac01100122852008c00b00060564007927f04020f6c0ef82d71556076c006400f8006002c19a800f0d761454000845709f642e42a884a700220b5c006401386321afc70e4011824608045f983112099003e9528e850e9a0b9490682d714e1002e00084f50006004409184570f1a2c845718013177d001e0008fcb06960052001c001000612fc4b7801d0016001c4a0829b12a1001e00580070285002e000800b089a13dc4c5851f12a215bc4a0802d0039001e0058001003a1134003894100c22542003c6c71315000e0008003001611342a880bd0c5231b2001c00712de001c00c8003001e056c4a1806112a5003e0038001001e002a001c0070002002c00786bf003249fc0038001001611340018f17007e1d3a001c003136900760048924803300240038924802b424c000400f9e52262a003c0010016001c0e58001089a154435d81d31e5241ac27b90a50012056c314862f001e41a406b80e908e2005439e8a15003229e45408a7f14d2015c4d04019891a07145574015800211342a886bb1e5200240f8800109ee113485285510c5e41ac314906901ae03a423881d3001e1cf2003c001001611342a881d320d613dc852815b0c52187c317800f20d2035c05e80e900aa11c4177903b071640641c681050312014c16e8293151e320c0fd805b011a07bc0c98589199231a466286370912001a005c001032a002c010801f08ae000479d80150046009c06b8f550152015407480010aa21aec0f98f9902b6417c31486eb177a007408284f50b3603bc012805b011a006434981a10e1e1bca012c029151500560118027004a000479d805501a601340ad8bbd01d23e640f386eb0002154431486bb03e62ea427a8029002a016a014c9a300ca29aa012c0dd012e0094014838f027a3c82014c00103e600a428e8ca8805302440128097000207cc014804306fe06cc0b885611f4e0af2014c0250002417c0ad81d301023c54014820b020a3e9c7d6402981a606ba013c00108ae1f8a011c0a30001008600581950042022c011817702fa009a011c08b01b6035c069800103e6)) (q (ReplayFast.packedGroup 2 0x140058001000e296a005c017000a2bea001c005002e2ec2000c00305ae0002003c4d9167100060018159015a00040028009142a2a8c042800c800b000c00480010016001400381df142a00345388a7d068e147c36491d92111001e0048003000a002c003831904022852002c00108ae1504001800b000e) (ReplayFast.packedGroup 0 0x18009002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26920 : (runProg 6 (evenMask 217) (s26920,get4 s26920 0) p26920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h72 h80 h88 h103 h106 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s26920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4112 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z991,Z5181,Z991,Z991⟩,⟨Z1945,(R (R Z6111 u16 16) u80 80),Z1945,Z1945⟩,⟨(R u120 Z2774 120),Z7538,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z163 u8 8),(R Z4382 u87 87),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1350,(R (R Z5339 u84 84) u87 87),Z1350,Z1350⟩,⟨Z2189,Z6795,Z2189,Z2189⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u106 Z489 106),(R (R Z4722 u60 60) u124 124),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1487 93),(R Z5501 u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7011,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3462⟩,⟨⟨(R Z612 u80 80),(R (R Z5044 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1765,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2523 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4198 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5219 u60 60) u86 86) u124 124),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1973,(R (R Z6318 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7600,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4479,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1382,(R Z5403 u84 84),Z1382,Z1382⟩,⟨Z2239,Z6837,Z2239,Z2239⟩,Z3207⟩,⟨⟨Z518,Z4928,Z518,Z518⟩,⟨(R u29 Z1508 29),(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),Z7082,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3531⟩,⟨⟨Z696,(R (R Z5074 u84 84) u87 87),Z696,Z696⟩,⟨Z1824,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2556 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4247,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R Z5262 u96 96),Z1254,Z1254⟩,⟨Z2041,Z6536,Z2041,Z2041⟩,⟨(R u113 Z2933 113),Z7726,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4547 u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1412,(R (R Z5430 u86 86) u87 87),Z1412,Z1412⟩,⟨(R u106 Z2283 106),Z6868,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3274⟩,⟨⟨Z551,(R (R (R Z4963 u60 60) u86 86) u124 124),Z551,Z551⟩,⟨(R u29 Z1568 29),(R Z5579 u87 87),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2472,Z7166,Z2472,Z2472⟩,Z3591⟩,⟨⟨Z776,(R Z5105 u87 87),Z776,Z776⟩,⟨Z1846,(R Z5752 u96 96),Z1846,Z1846⟩,⟨(R u113 Z2614 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4328 u86 86) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1317,Z5305,Z1317,Z1317⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6743,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3017,Z7781,Z3017,Z3017⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4612 u60 60) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R Z5459 u86 86) u96 96),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2322 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3352⟩,⟨⟨Z573,Z4993,Z573,Z573⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5620,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z7346,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3641⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z5136,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1864,(R (R Z5854 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z7497,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4128 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z998,Z5186,Z998,Z998⟩,⟨Z1949,(R (R Z6173 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u39 Z2804 39),Z7554,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z167 u8 8),(R (R (R Z4409 u60 60) u87 87) u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1355,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1355,Z1355⟩,⟨Z2199,Z6803,Z2199,Z2199⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z496,(R (R Z4727 u60 60) u124 124),Z496,Z496⟩,⟨(R u93 Z1491 93),(R Z5508 u86 86),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z7033,Z2382,Z2382⟩,Z3467⟩,⟨⟨(R Z616 u80 80),(R (R Z5054 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1800,Z5675,Z1800,Z1800⟩,⟨(R u49 Z2527 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4211 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1116 u24 24),(R Z5226 u87 87),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1983 39),(R (R Z6323 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7612,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z247,Z4510,Z247,Z247⟩,⟨Z1388,(R Z5411 u84 84),Z1388,Z1388⟩,⟨Z2247,Z6841,Z2247,Z2247⟩,Z3234⟩,⟨⟨Z531,(R (R Z4941 u84 84) u96 96),Z531,Z531⟩,⟨(R u93 Z1533 93),(R (R (R Z5548 u60 60) u87 87) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z7089,Z2435,Z2435⟩,Z3540⟩,⟨⟨(R Z721 u80 80),(R (R Z5088 u86 86) u87 87),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1828,(R (R (R Z5722 u60 60) u96 96) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4256 u84 84) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),(R Z5267 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2069 72),Z6544,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2970 u42 42) u60 60),Z7735,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u72 Z328 72),Z4555,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1416,(R Z5438 u86 86),Z1416,Z1416⟩,⟨(R u45 Z2299 45),Z6872,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u120 Z3298 120)⟩,⟨⟨Z557,(R (R Z4968 u87 87) u96 96),Z557,Z557⟩,⟨(R u93 Z1595 93),(R Z5586 u87 87),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2482,(R (R Z7195 u16 16) u80 80),Z2482,Z2482⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5112 u60 60) u87 87) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,(R (R Z5780 u60 60) u124 124),Z1850,Z1850⟩,⟨Z2626,(R (R Z7477 u16 16) u80 80),Z2626,Z2626⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4336 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1327,Z1327⟩,⟨(R u106 Z2174 106),Z6773,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3037,Z7798,Z3037,Z3037⟩⟩,⟨⟨(R u65 Z446 65),Z4620,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),(R Z5468 u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R (R Z6945 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3417⟩,⟨⟨Z580,Z5001,Z580,Z580⟩,⟨Z1712,Z5638,Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3672⟩,⟨⟨Z936,(R (R (R Z5145 u60 60) u96 96) u124 124),Z936,Z936⟩,⟨Z1869,(R (R Z5866 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2720 113),Z7516,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4155,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R (R Z5197 u84 84) u96 96),Z1005,Z1005⟩,⟨Z1960,(R (R Z6309 u16 16) u80 80),Z1960,Z1960⟩,⟨(R (R Z2839 u87 87) u103 103),Z7561,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨(R u72 Z178 72),Z4431,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1359,(R (R Z5371 u84 84) u96 96),Z1359,Z1359⟩,⟨Z2211,Z6811,Z2211,Z2211⟩,Z3169⟩,⟨⟨(R u106 Z500 106),(R Z4907 u87 87),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1500,(R (R Z5521 u87 87) u96 96),Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3493⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5059 u87 87),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1815,(R (R Z5695 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4219,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1120,(R Z5234 u87 87),Z1120,Z1120⟩,⟨(R u39 Z1996 39),(R (R Z6336 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7623,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z267,(R Z4520 u96 96),Z267,Z267⟩,⟨Z1396,(R (R Z5418 u86 86) u87 87),Z1396,Z1396⟩,⟨(R (R Z2266 u42 42) u60 60),Z6849,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3258⟩,⟨⟨Z542,(R (R Z4952 u86 86) u87 87),Z542,Z542⟩,⟨(R u29 Z1554 29),(R Z5554 u87 87),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2457 u16 16),Z7094,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3566⟩,⟨⟨(R Z747 u16 16),(R Z5096 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1832,(R (R (R Z5740 u60 60) u96 96) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2588 49),(R (R Z7460 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3793⟩⟩,⟨⟨⟨Z87,(R (R (R Z4303 u60 60) u84 84) u124 124),Z87,Z87⟩,⟨(R u93 Z1293 93),Z5280,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2073 120),Z6576,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u106 Z2989 106),Z7747,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4580 u60 60) u124 124),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1424,(R (R Z5443 u86 86) u96 96),Z1424,Z1424⟩,⟨(R u45 Z2312 45),Z6880,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3323⟩,⟨⟨Z561,(R (R (R Z4976 u60 60) u87 87) u124 124),Z561,Z561⟩,⟨(R Z1629 u16 16),(R Z5602 u96 96),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2486 u80 80),(R (R Z7294 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5121,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1854,Z5802,Z1854,Z1854⟩,⟨(R Z2651 u56 56),(R (R Z7484 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4359 u60 60) u86 86) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1333,(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),Z1333,Z1333⟩,⟨(R u106 Z2180 106),(R (R Z6783 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3043,Z7811,Z3043,Z3043⟩⟩,⟨⟨Z460,Z4687,Z460,Z460⟩,⟨(R u29 Z1475 29),(R Z5476 u86 86),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),Z6955,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3434⟩,⟨⟨Z593,Z5012,Z593,Z593⟩,⟨(R Z1736 u42 42),Z5645,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2514 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3682⟩,⟨⟨Z959,Z5155,Z959,Z959⟩,⟨(R u109 Z1906 109),Z5990,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,Z7520,Z2751,Z2751⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4180 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1014 u24 24),(R (R Z5211 u86 86) u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1968,(R (R Z6313 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7583,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4460 u60 60) u124 124),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1370,(R Z5385 u84 84),Z1370,Z1370⟩,⟨Z2235,Z6817,Z2235,Z2235⟩,Z3182⟩,⟨⟨(R u106 Z504 106),(R (R Z4918 u60 60) u124 124),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1504 29),(R Z5531 u87 87),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7077 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3512⟩,⟨⟨Z671,Z5068,Z671,Z671⟩,⟨Z1820,(R (R Z5705 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2552 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4242 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1169 u24 24),Z5249,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2030,(R (R Z6348 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u49 Z2901 49),Z7706,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u72 Z284 72),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1408,(R (R Z5425 u86 86) u87 87),Z1408,Z1408⟩,⟨Z2273,Z6857,Z2273,Z2273⟩,Z3263⟩,⟨⟨Z546,(R Z4956 u86 86),Z546,Z546⟩,⟨(R u29 Z1564 29),(R (R (R Z5574 u60 60) u87 87) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2461 u16 16),Z7144,(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3575⟩,⟨⟨(R Z771 u80 80),(R Z5101 u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1836,(R Z5745 u96 96),Z1836,Z1836⟩,⟨(R u113 Z2604 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4315 u86 86) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1310,Z5298,Z1310,Z1310⟩,⟨Z2083,(R (R Z6716 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z2994 u124 124),Z7769,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4599,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R Z1437 u60 60),(R Z5452 u86 86),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2316 109),Z6900,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3335⟩,⟨⟨Z565,Z4986,Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5607 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3620⟩,⟨⟨Z895,(R Z5127 u96 96),Z895,Z895⟩,⟨Z1858,Z5809,Z1858,Z1858⟩,⟨(R u120 Z2660 120),Z7490,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4374 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1346,(R (R Z5334 u84 84) u87 87),Z1346,Z1346⟩,⟨(R u106 Z2185 106),(R (R Z6787 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z483 u42 42),(R (R Z4699 u60 60) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u29 Z1483 29),(R Z5494 u86 86),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),Z6970,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3455⟩,⟨⟨Z601,(R (R Z5026 u60 60) u124 124),Z601,Z601⟩,⟨(R u106 Z1753 106),Z5652,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2518 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3690⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5162 u60 60) u124 124),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1936,Z5998,Z1936,Z1936⟩,⟨(R u120 Z2762 120),Z7530,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4116,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z992,Z5182,Z992,Z992⟩,⟨Z1946,Z6136,Z1946,Z1946⟩,⟨(R Z2785 u86 86),Z7546,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R Z164 u8 8),(R Z4386 u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1351,(R Z5347 u84 84),Z1351,Z1351⟩,⟨Z2191,Z6799,Z2191,Z2191⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z491,(R (R Z4723 u60 60) u124 124),Z491,Z491⟩,⟨(R u93 Z1488 93),(R Z5502 u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),Z7012,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3463⟩,⟨⟨(R Z613 u80 80),Z5046,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u39 Z1770 39),(R Z5662 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2524 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R Z5220 u86 86),Z1101,Z1101⟩,⟨Z1974,(R (R Z6320 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u120 Z2878 120),Z7606,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4502 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1383,Z1383⟩,⟨Z2240,Z6838,Z2240,Z2240⟩,Z3208⟩,⟨⟨Z519,Z4932,Z519,Z519⟩,⟨(R u29 Z1509 29),(R (R Z5540 u87 87) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),Z7084,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3536⟩,⟨⟨(R Z718 u80 80),(R (R Z5077 u84 84) u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1825,(R Z5716 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2557 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),(R Z5263 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6538,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u113 Z2934 113),Z7732,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z300,(R Z4550 u96 96),Z300,Z300⟩,⟨Z1413,(R Z5431 u86 86),Z1413,Z1413⟩,⟨Z2286,Z6869,Z2286,Z2286⟩,Z3280⟩,⟨⟨Z554,(R Z4964 u86 86),Z554,Z554⟩,⟨(R u29 Z1569 29),(R Z5580 u87 87),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2473,Z7169,Z2473,Z2473⟩,Z3593⟩,⟨⟨Z830,(R Z5106 u87 87),Z830,Z830⟩,⟨Z1847,Z5756,Z1847,Z1847⟩,⟨(R u113 Z2615 113),(R (R Z7473 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4331 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,Z5306,Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z6747,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,Z7786,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4615,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨Z574,Z4997,Z574,Z574⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5622 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3642⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5139 u96 96),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1865,Z5855,Z1865,Z1865⟩,⟨(R u113 Z2713 113),Z7498,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4146 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R Z5190 u60 60) u124 124),Z999,Z999⟩,⟨Z1950,(R (R Z6234 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u39 Z2807 39),Z7556,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z172 72),(R (R (R Z4411 u60 60) u87 87) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1356,(R (R Z5364 u84 84) u96 96),Z1356,Z1356⟩,⟨Z2205,Z6805,Z2205,Z2205⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z497,(R (R Z4728 u60 60) u124 124),Z497,Z497⟩,⟨(R u93 Z1492 93),(R Z5516 u87 87),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3488⟩,⟨⟨(R Z617 u80 80),(R (R Z5055 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1812 u103 103),(R (R Z5677 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4215,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1117 u24 24),(R Z5230 u87 87),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1984 39),(R (R Z6326 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7618,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z255,(R Z4515 u96 96),Z255,Z255⟩,⟨Z1391,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1391,Z1391⟩,⟨Z2249,Z6842,Z2249,Z2249⟩,Z3235⟩,⟨⟨Z536,(R Z4942 u84 84),Z536,Z536⟩,⟨(R u93 Z1536 93),(R Z5549 u87 87),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2449,Z7090,Z2449,Z2449⟩,Z3542⟩,⟨⟨Z722,(R Z5090 u86 86),Z722,Z722⟩,⟨Z1829,(R Z5723 u96 96),Z1829,Z1829⟩,⟨(R u49 Z2578 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4280 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2070 120),Z6570,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u106 Z2978 106),Z7740,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u72 Z331 72),Z4556,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1418,(R (R (R Z5440 u60 60) u86 86) u124 124),Z1418,Z1418⟩,⟨(R u45 Z2300 45),Z6873,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u120 Z3304 120)⟩,⟨⟨Z558,(R Z4970 u87 87),Z558,Z558⟩,⟨(R (R Z1604 u87 87) u96 96),Z5593,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R Z2483 u80 80),(R (R Z7200 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5113 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1851,Z5781,Z1851,Z1851⟩,⟨Z2628,(R (R Z7478 u16 16) u80 80),Z2628,Z2628⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4350 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1328,(R (R (R Z5316 u84 84) u86 86) u96 96),Z1328,Z1328⟩,⟨(R u106 Z2176 106),(R (R Z6779 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3038,Z7803,Z3038,Z3038⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4682 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1471 29),(R (R (R Z5470 u60 60) u86 86) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z6948,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3424⟩,⟨⟨Z581,(R Z5002 u96 96),Z581,Z581⟩,⟨(R Z1733 u42 42),(R (R Z5640 u60 60) u124 124),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2511 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3675⟩,⟨⟨Z941,(R Z5146 u96 96),Z941,Z941⟩,⟨Z1870,(R (R Z5867 u60 60) u124 124),Z1870,Z1870⟩,⟨Z2731,Z7517,Z2731,Z2731⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,(R Z5203 u84 84),Z1009,Z1009⟩,⟨Z1962,(R (R Z6310 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u120 Z2867 120),Z7563,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u72 Z180 72),Z4435,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1360,(R (R Z5372 u84 84) u96 96),Z1360,Z1360⟩,⟨Z2214,Z6812,Z2214,Z2214⟩,Z3175⟩,⟨⟨(R u106 Z501 106),(R Z4910 u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1501 29),(R Z5527 u87 87),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5062 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1817 u103 103),Z5697,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z7443 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4231,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1121 u24 24),(R Z5236 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1998 39),(R (R Z6342 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7626,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4529 u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1402,(R (R Z5419 u86 86) u87 87),Z1402,Z1402⟩,⟨(R u106 Z2269 106),Z6850,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3259⟩,⟨⟨Z543,(R Z4953 u86 86),Z543,Z543⟩,⟨(R u29 Z1555 29),(R (R (R Z5556 u60 60) u87 87) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2458 u16 16),Z7096,(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3568⟩,⟨⟨(R Z748 u16 16),(R Z5097 u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,(R Z5741 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3794⟩⟩,⟨⟨⟨Z88,(R (R (R Z4304 u60 60) u84 84) u124 124),Z88,Z88⟩,⟨Z1304,(R (R Z5282 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u72 Z2074 72),Z6588,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2990,Z7748,Z2990,Z2990⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4583,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1425,(R Z5448 u86 86),Z1425,Z1425⟩,⟨(R u109 Z2313 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3325⟩,⟨⟨Z562,(R Z4977 u87 87),Z562,Z562⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z5603 u96 96),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R Z2487 u80 80),(R (R Z7296 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5124 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1855,(R (R Z5804 u60 60) u124 124),Z1855,Z1855⟩,⟨(R Z2652 u60 60),(R (R Z7485 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4360 u60 60) u86 86) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,(R (R Z5326 u84 84) u86 86),Z1343,Z1343⟩,⟨(R u106 Z2182 106),(R (R Z6784 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3044,Z7814,Z3044,Z3044⟩⟩,⟨⟨Z465,Z4688,Z465,Z465⟩,⟨(R u29 Z1476 29),(R (R (R Z5478 u60 60) u86 86) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2339 45),Z6961,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3451⟩,⟨⟨Z594,(R (R Z5018 u60 60) u124 124),Z594,Z594⟩,⟨(R u106 Z1749 106),Z5646,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2515 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3684⟩,⟨⟨Z960,Z5156,Z960,Z960⟩,⟨(R u109 Z1917 109),Z5992,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2752,Z7521,Z2752,Z2752⟩,(R Z4065 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4188,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1015 u24 24),(R Z5213 u86 86),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1969,(R (R Z6314 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u120 Z2872 120),Z7587,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4468,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1374,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1374,Z1374⟩,⟨Z2236,Z6831,Z2236,Z2236⟩,Z3183⟩,⟨⟨(R u106 Z505 106),Z4919,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1505 29),(R (R Z5533 u87 87) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3527⟩,⟨⟨(R Z692 u16 16),(R (R Z5070 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1821,(R (R Z5706 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4243 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1170 u24 24),Z5253,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z2031 39),Z6357,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2907 49),Z7710,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z286 72),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1409,(R (R Z5426 u86 86) u87 87),Z1409,Z1409⟩,⟨Z2275,Z6858,Z2275,Z2275⟩,Z3264⟩,⟨⟨Z547,(R Z4957 u86 86),Z547,Z547⟩,⟨(R u29 Z1565 29),(R Z5575 u87 87),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2466,Z7147,Z2466,Z2466⟩,Z3581⟩,⟨⟨(R Z772 u80 80),(R Z5102 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1837,(R Z5746 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4322 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1311,(R (R Z5300 u60 60) u124 124),Z1311,Z1311⟩,⟨(R Z2107 u42 42),Z6734,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2999,Z7770,Z2999,Z2999⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4603,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1442,(R Z5453 u86 86),Z1442,Z1442⟩,⟨(R u109 Z2318 109),Z6924,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3337⟩,⟨⟨Z567,(R (R Z4988 u60 60) u124 124),Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5614 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3633⟩,⟨⟨Z906,Z5132,Z906,Z906⟩,⟨Z1859,Z5810,Z1859,Z1859⟩,⟨(R u120 Z2666 120),Z7494,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3877⟩⟩,⟨⟨⟨Z139,(R Z4375 u87 87),Z139,Z139⟩,⟨Z1347,(R (R Z5335 u84 84) u87 87),Z1347,Z1347⟩,⟨(R u106 Z2186 106),(R (R Z6791 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z484 u42 42),(R (R Z4700 u60 60) u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u93 Z1484 93),(R (R (R Z5496 u60 60) u86 86) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z6995,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3456⟩,⟨⟨Z605,Z5027,Z605,Z605⟩,⟨(R u106 Z1755 106),(R Z5654 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2519 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3691⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5163,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1937,Z6000,Z1937,Z1937⟩,⟨(R u120 Z2763 120),Z7533,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4120,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z993,(R (R Z5184 u60 60) u124 124),Z993,Z993⟩,⟨Z1947,Z6140,Z1947,Z1947⟩,⟨Z2787,Z7551,Z2787,Z2787⟩⟩,⟨⟨Z165,(R Z4387 u87 87),Z165,Z165⟩,⟨Z1353,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1353,Z1353⟩,⟨Z2197,Z6800,Z2197,Z2197⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u106 Z492 106),(R (R Z4724 u60 60) u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1489 93),(R (R (R Z5506 u60 60) u86 86) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z7014,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3464⟩,⟨⟨(R Z614 u80 80),(R (R Z5048 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1789,(R (R Z5669 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R Z5221 u86 86),Z1105,Z1105⟩,⟨Z1975,(R (R Z6321 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7607,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4503 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1384,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1384,Z1384⟩,⟨Z2241,Z6839,Z2241,Z2241⟩,Z3209⟩,⟨⟨Z522,(R (R Z4934 u60 60) u124 124),Z522,Z522⟩,⟨(R u29 Z1510 29),(R (R Z5541 u87 87) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),Z7085,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3538⟩,⟨⟨(R Z719 u80 80),(R Z5083 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1826,(R Z5719 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2558 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4250,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1266 29),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2067,Z6540,Z2067,Z2067⟩,⟨Z2942,Z7733,Z2942,Z2942⟩⟩,⟨⟨Z314,(R Z4551 u96 96),Z314,Z314⟩,⟨Z1414,(R (R Z5432 u86 86) u96 96),Z1414,Z1414⟩,⟨(R Z2293 u124 124),Z6870,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u120 Z3292 120)⟩,⟨⟨Z555,(R Z4965 u86 86),Z555,Z555⟩,⟨(R u93 Z1591 93),(R (R (R Z5584 u60 60) u87 87) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2475,(R (R Z7191 u16 16) u80 80),Z2475,Z2475⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5109 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1848,(R (R Z5758 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2616 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4334 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,(R (R Z5310 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u106 Z2165 106),(R (R Z6749 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3023 u60 60),Z7793,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4616,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R (R Z5462 u86 86) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨Z575,(R (R Z4999 u60 60) u124 124),Z575,Z575⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5623,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3649⟩,⟨⟨(R Z933 u84 84),(R Z5142 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1866,(R (R Z5860 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2714 113),Z7500,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4147 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,(R (R Z5191 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1956,Z6251,Z1956,Z1956⟩,⟨(R u120 Z2815 120),Z7557,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u72 Z174 72),(R (R (R Z4412 u60 60) u87 87) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1357,(R (R Z5368 u84 84) u96 96),Z1357,Z1357⟩,⟨Z2209,Z6807,Z2209,Z2209⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u106 Z498 106),Z4730,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u93 Z1493 93),(R (R (R Z5518 u60 60) u87 87) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7069 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3489⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5056,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1813 u103 103),Z5679,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1118 u24 24),(R (R (R Z5232 u60 60) u87 87) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z1987 39),(R (R Z6328 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2883 120),Z7620,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z256,(R Z4518 u96 96),Z256,Z256⟩,⟨Z1394,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1394,Z1394⟩,⟨Z2251,Z6847,Z2251,Z2251⟩,Z3237⟩,⟨⟨Z539,(R Z4947 u84 84),Z539,Z539⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5550 u87 87),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2452,Z7091,Z2452,Z2452⟩,Z3543⟩,⟨⟨Z724,(R (R Z5091 u86 86) u96 96),Z724,Z724⟩,⟨Z1830,(R Z5724 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4301 u60 60) u84 84) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),Z5275,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2071 72),Z6571,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2979,Z7741,Z2979,Z2979⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4567,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1419,(R Z5441 u86 86),Z1419,Z1419⟩,⟨(R u45 Z2301 45),Z6874,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z559,(R Z4973 u87 87),Z559,Z559⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5595 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2484 u80 80),Z7250,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5114 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1852,(R (R Z5786 u60 60) u124 124),Z1852,Z1852⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7479 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4351 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,(R (R Z5318 u84 84) u86 86),Z1329,Z1329⟩,⟨(R u106 Z2177 106),(R (R Z6780 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3041,Z7807,Z3041,Z3041⟩⟩,⟨⟨Z455,(R (R Z4683 u60 60) u124 124),Z455,Z455⟩,⟨(R u29 Z1472 29),(R Z5471 u86 86),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),Z6949,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3427⟩,⟨⟨Z585,(R Z5003 u96 96),Z585,Z585⟩,⟨(R Z1734 u42 42),Z5642,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2512 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3677⟩,⟨⟨Z953,(R Z5147 u96 96),Z953,Z953⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5868,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2734,Z7518,Z2734,Z2734⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4178 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1010 u24 24),(R (R (R Z5205 u60 60) u84 84) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1963,(R (R Z6311 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u120 Z2868 120),Z7580,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z182,(R (R Z4458 u60 60) u124 124),Z182,Z182⟩,⟨Z1362,(R Z5377 u84 84),Z1362,Z1362⟩,⟨Z2223,Z6813,Z2223,Z2223⟩,Z3180⟩,⟨⟨Z502,Z4912,Z502,Z502⟩,⟨(R u29 Z1502 29),(R (R (R Z5529 u60 60) u87 87) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5063,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1818,(R (R Z5699 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4234,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,Z5242,Z1160,Z1160⟩,⟨(R u39 Z1999 39),(R (R Z6344 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2887 120),Z7629,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4531 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1406,(R (R (R Z5420 u86 86) u87 87) u96 96),Z1406,Z1406⟩,⟨(R u106 Z2270 106),Z6855,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3260⟩,⟨⟨Z544,(R Z4954 u86 86),Z544,Z544⟩,⟨(R u29 Z1556 29),(R Z5557 u87 87),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2459 u16 16),Z7102,(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3572⟩,⟨⟨Z750,(R (R (R Z5099 u60 60) u86 86) u124 124),Z750,Z750⟩,⟨Z1834,(R Z5742 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4308 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1307,Z5283,Z1307,Z1307⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6616,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u106 Z2991 106),Z7753,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4584,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1427,(R Z5449 u86 86),Z1427,Z1427⟩,⟨(R u109 Z2314 109),Z6887,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3327⟩,⟨⟨Z563,(R Z4978 u87 87),Z563,Z563⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R (R Z5605 u60 60) u96 96) u124 124),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u49 Z2490 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩,⟨⟨Z883,Z5125,Z883,Z883⟩,⟨Z1856,Z5806,Z1856,Z1856⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7486 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4367 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1344,(R (R (R Z5329 u84 84) u87 87) u96 96),Z1344,Z1344⟩,⟨(R u106 Z2183 106),(R (R Z6785 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3045,Z7845,Z3045,Z3045⟩⟩,⟨⟨Z471,Z4691,Z471,Z471⟩,⟨(R u29 Z1477 29),(R Z5479 u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6962,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3452⟩,⟨⟨Z599,Z5020,Z599,Z599⟩,⟨Z1750,(R (R Z5650 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2516 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3688⟩,⟨⟨Z962,Z5159,Z962,Z962⟩,⟨(R Z1920 u103 103),Z5994,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,Z7522,Z2754,Z2754⟩,(R Z4079 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4194 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,(R Z5216 u86 86),Z1042,Z1042⟩,⟨Z1971,(R (R Z6315 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7589,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4469 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1375,(R Z5388 u84 84),Z1375,Z1375⟩,⟨Z2237,Z6833,Z2237,Z2237⟩,Z3205⟩,⟨⟨Z506,Z4920,Z506,Z506⟩,⟨(R u29 Z1506 29),(R (R Z5536 u87 87) u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3528⟩,⟨⟨(R Z694 u16 16),Z5071,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1822,(R Z5708 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4244 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1172 u24 24),(R (R Z5255 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2032 39),Z6359,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2921 113),Z7718,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z288 72),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1410,(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124),Z1410,Z1410⟩,⟨(R u106 Z2279 106),Z6862,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3267⟩,⟨⟨Z548,(R Z4960 u86 86),Z548,Z548⟩,⟨(R u29 Z1566 29),(R Z5576 u87 87),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2467,Z7151,Z2467,Z2467⟩,Z3582⟩,⟨⟨(R Z773 u80 80),(R Z5103 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1838,(R (R (R Z5750 u60 60) u96 96) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R (R Z7467 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4326 u86 86) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1315,Z5301,Z1315,Z1315⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6737,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3011,Z7771,Z3011,Z3011⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4610 u60 60) u124 124),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R Z5455 u86 86) u96 96),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2319 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3339⟩,⟨⟨Z568,Z4989,Z568,Z568⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5616,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2502 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3635⟩,⟨⟨Z907,Z5133,Z907,Z907⟩,⟨Z1860,(R (R Z5814 u60 60) u124 124),Z1860,Z1860⟩,⟨(R (R Z2678 u84 84) u124 124),Z7495,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3878⟩⟩,⟨⟨⟨Z141,(R (R Z4378 u87 87) u96 96),Z141,Z141⟩,⟨Z1348,(R (R (R (R Z5337 u60 60) u84 84) u87 87) u124 124),Z1348,Z1348⟩,⟨(R u106 Z2187 106),(R (R Z6792 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3049 u124 124)⟩,⟨⟨Z486,Z4703,Z486,Z486⟩,⟨(R u93 Z1485 93),(R Z5498 u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7003,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3458⟩,⟨⟨Z606,Z5028,Z606,Z606⟩,⟨(R u106 Z1756 106),(R Z5657 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2520 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3696⟩,⟨⟨(R Z986 u84 84),Z5164,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1940,Z6004,Z1940,Z1940⟩,⟨(R u120 Z2771 120),Z7534,(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R (R Z4110 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4124,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z997,Z5185,Z997,Z997⟩,⟨Z1948,Z6156,Z1948,Z1948⟩,⟨(R u39 Z2801 39),Z7552,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4402 u87 87),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1354,(R Z5358 u84 84),Z1354,Z1354⟩,⟨Z2198,Z6801,Z2198,Z2198⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u106 Z495 106),(R (R Z4726 u60 60) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1490 93),(R (R (R Z5507 u60 60) u86 86) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z7015,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3465⟩,⟨⟨Z615,Z5049,Z615,Z615⟩,⟨Z1799,Z5674,Z1799,Z1799⟩,⟨(R u49 Z2526 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4210 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5224 u87 87) u96 96),Z1114,Z1114⟩,⟨Z1976,(R (R Z6322 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u120 Z2880 120),Z7611,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z244,Z4506,Z244,Z244⟩,⟨Z1385,(R Z5410 u84 84),Z1385,Z1385⟩,⟨Z2242,Z6840,Z2242,Z2242⟩,Z3211⟩,⟨⟨Z530,Z4935,Z530,Z530⟩,⟨(R u93 Z1532 93),(R Z5546 u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),Z7086,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3539⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5085 u60 60) u84 84) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1827,(R Z5720 u96 96),Z1827,Z1827⟩,⟨Z2574,(R (R Z7455 u16 16) u80 80),Z2574,Z2574⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4251,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1267 29),(R Z5266 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u120 Z2068 120),Z6541,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2946,Z7734,Z2946,Z2946⟩⟩,⟨⟨(R u39 Z320 39),Z4554,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1415,(R Z5433 u86 86),Z1415,Z1415⟩,⟨(R u45 Z2297 45),Z6871,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3293⟩,⟨⟨Z556,(R Z4967 u87 87),Z556,Z556⟩,⟨(R u93 Z1592 93),(R (R (R Z5585 u60 60) u87 87) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2478,(R (R Z7192 u16 16) u80 80),Z2478,Z2478⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5110 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,(R (R Z5776 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4335 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,(R (R Z5311 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u106 Z2171 106),Z6757,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3025,Z7797,Z3025,Z3025⟩⟩,⟨⟨(R u65 Z441 65),Z4619,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1469 29),(R (R Z5463 u86 86) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3412⟩,⟨⟨Z579,Z5000,Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5624,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3671⟩,⟨⟨(R Z934 u86 86),(R Z5143 u96 96),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1867,(R (R Z5861 u60 60) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z7513,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4148 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,Z5192,Z1004,Z1004⟩,⟨Z1957,(R (R Z6293 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u120 Z2818 120),Z7560,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z176,(R Z4428 u96 96),Z176,Z176⟩,⟨Z1358,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1358,Z1358⟩,⟨Z2210,Z6810,Z2210,Z2210⟩,Z3158⟩,⟨⟨Z499,(R Z4906 u86 86),Z499,Z499⟩,⟨(R u93 Z1499 93),(R Z5520 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3491⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5058 u86 86),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1814 u103 103),Z5693,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4218,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1119 u24 24),(R Z5233 u87 87),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1993 39),(R (R Z6330 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7622,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z264,(R Z4519 u96 96),Z264,Z264⟩,⟨Z1395,(R Z5417 u84 84),Z1395,Z1395⟩,⟨Z2260,Z6848,Z2260,Z2260⟩,Z3243⟩,⟨⟨Z541,(R (R (R Z4949 u60 60) u84 84) u124 124),Z541,Z541⟩,⟨Z1553,(R Z5553 u87 87),Z1553,Z1553⟩,⟨Z2456,Z7092,Z2456,Z2456⟩,Z3564⟩,⟨⟨(R Z745 u16 16),(R Z5093 u86 86),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1831,(R Z5738 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),Z5279,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6572,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u106 Z2982 106),Z7742,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4579 u60 60) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1421,(R Z5442 u86 86),Z1421,Z1421⟩,⟨(R u45 Z2304 45),Z6877,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3317⟩,⟨⟨Z560,(R Z4974 u87 87),Z560,Z560⟩,⟨(R Z1628 u24 24),Z5597,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2485 u80 80),Z7258,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5116 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,(R (R Z5787 u60 60) u124 124),Z1853,Z1853⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7481 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4358 u60 60) u86 86) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,(R (R Z5322 u84 84) u86 86),Z1330,Z1330⟩,⟨(R u106 Z2178 106),(R (R Z6782 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3042,Z7808,Z3042,Z3042⟩⟩,⟨⟨Z459,(R (R Z4684 u60 60) u124 124),Z459,Z459⟩,⟨(R u29 Z1473 29),(R Z5472 u86 86),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6950,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3430⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5009 u60 60) u96 96) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1735,(R (R Z5644 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2513 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3680⟩,⟨⟨Z954,(R (R Z5154 u60 60) u124 124),Z954,Z954⟩,⟨(R u109 Z1905 109),(R (R Z5872 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,Z7519,Z2743,Z2743⟩,(R (R Z3963 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4179 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1011 u24 24),(R (R Z5208 u86 86) u87 87),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1967,(R (R Z6312 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u120 Z2869 120),Z7582,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4459 u60 60) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1368,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1368,Z1368⟩,⟨Z2224,Z6815,Z2224,Z2224⟩,Z3181⟩,⟨⟨(R u106 Z503 106),Z4915,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1503 29),(R Z5530 u87 87),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7076 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3509⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5064,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1819,Z5701,Z1819,Z1819⟩,⟨(R u113 Z2551 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4235,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R (R Z5244 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u39 Z2001 39),(R (R Z6346 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2895 49),Z7703,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z282,(R Z4534 u96 96),Z282,Z282⟩,⟨Z1407,(R (R Z5422 u86 86) u87 87),Z1407,Z1407⟩,⟨(R u106 Z2272 106),Z6856,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3261⟩,⟨⟨Z545,(R (R Z4955 u86 86) u96 96),Z545,Z545⟩,⟨(R u29 Z1557 29),(R Z5558 u87 87),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2460 u16 16),Z7122,(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3574⟩,⟨⟨Z768,(R Z5100 u86 86),Z768,Z768⟩,⟨Z1835,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2603 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4314 u86 86) u87 87),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1309,Z5284,Z1309,Z1309⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6621,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u106 Z2992 106),Z7758,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4588,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1430,(R (R (R Z5451 u60 60) u86 86) u124 124),Z1430,Z1430⟩,⟨(R u109 Z2315 109),Z6893,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3333⟩,⟨⟨Z564,Z4979,Z564,Z564⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5606 u96 96),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u49 Z2494 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3619⟩,⟨⟨Z894,Z5126,Z894,Z894⟩,⟨Z1857,(R (R Z5808 u60 60) u124 124),Z1857,Z1857⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7488 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4368 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,(R (R Z5331 u84 84) u87 87),Z1345,Z1345⟩,⟨(R u106 Z2184 106),(R (R Z6786 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R Z3046 u124 124)⟩,⟨⟨Z476,(R (R Z4698 u60 60) u124 124),Z476,Z476⟩,⟨(R u29 Z1479 29),(R Z5480 u86 86),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2357 109),Z6963,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3454⟩,⟨⟨Z600,Z5023,Z600,Z600⟩,⟨Z1751,(R (R Z5651 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2517 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3689⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5160,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨(R Z2757 u56 56),Z7525,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4080 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4195 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R Z5217 u86 86),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1972,(R (R Z6316 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7596,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4478,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1381,(R Z5389 u84 84),Z1381,Z1381⟩,⟨Z2238,Z6834,Z2238,Z2238⟩,Z3206⟩,⟨⟨Z512,Z4924,Z512,Z512⟩,⟨(R u29 Z1507 29),(R (R Z5537 u87 87) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),(R (R Z7081 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3530⟩,⟨⟨(R Z695 u16 16),Z5072,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1823,(R Z5712 u96 96),Z1823,Z1823⟩,⟨(R u113 Z2555 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4246,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1174,(R Z5259 u96 96),Z1174,Z1174⟩,⟨(R u39 Z2035 39),Z6534,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2928 113),Z7722,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z291,(R Z4546 u96 96),Z291,Z291⟩,⟨Z1411,(R (R Z5429 u86 86) u87 87),Z1411,Z1411⟩,⟨(R u106 Z2281 106),Z6863,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3268⟩,⟨⟨Z550,(R Z4961 u86 86),Z550,Z550⟩,⟨(R u29 Z1567 29),(R (R (R Z5578 u60 60) u87 87) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,Z7158,Z2469,Z2469⟩,Z3589⟩,⟨⟨(R Z774 u80 80),(R (R Z5104 u87 87) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1845,(R (R (R Z5751 u60 60) u96 96) u124 124),Z1845,Z1845⟩,⟨(R u113 Z2613 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4327 u86 86) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1316,(R (R Z5304 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6742,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3016,Z7776,Z3016,Z3016⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4611 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5458 u86 86) u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3351⟩,⟨⟨Z569,Z4990,Z569,Z569⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5619,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z7345,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3639⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z5135 u60 60) u124 124),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1862,(R (R Z5815 u60 60) u124 124),Z1862,Z1862⟩,⟨(R u49 Z2682 49),Z7496,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3879⟩⟩,⟨⟨⟨Z161,(R (R Z4379 u87 87) u96 96),Z161,Z161⟩,⟨Z1349,(R (R Z5338 u84 84) u87 87),Z1349,Z1349⟩,⟨(R u106 Z2188 106),Z6793,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3050 u124 124)⟩,⟨⟨Z488,Z4706,Z488,Z488⟩,⟨(R u93 Z1486 93),(R (R (R Z5500 u60 60) u86 86) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7010,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3460⟩,⟨⟨Z611,Z5042,Z611,Z611⟩,⟨Z1761,(R Z5658 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2521 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3697⟩,⟨⟨(R Z988 u87 87),(R (R Z5180 u60 60) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1943,(R (R Z6110 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u120 Z2772 120),Z7535,(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R (R Z4111 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26920 ok26920)
