import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s25108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 53328528777241) (lf 954849988058808350) (lf 53328528777241) (lf 53328528777241)) (node (lf 59928820162573) (lf 1108015261108060268) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 9076870048736472842308) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188989885655097348) (lf 83570400452632) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1482805) (lf 112155286831150) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 8781623031379431981064) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664461525)) (node (node (lf 46731190542357) (lf 1144030862041055299) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548467) (lf 9298077847537477845046) (lf 1548467) (lf 1548467)) (node (lf 119311441666201) (lf 9002893894868871446548) (lf 119311441666201) (lf 119311441666201)) (lf 1148555359906676926)) (node (node (lf 31337759301641) (lf 8264852999531353325596) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630279) (lf 116555749425230) (lf 1630279) (lf 1630279)) (node (lf 6510288929) (lf 1071965570347876384) (lf 6510288929) (lf 6510288929)) (lf 3326245))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 1008893185466564638) (lf 12148056197) (lf 12148056197)) (node (lf 130305886822541) (lf 8707529810309797806088) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 8707836094666878156880) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 86868935335966) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460757) (lf 117655261069358) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 936825693675978764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310421687)) (node (node (lf 99516339626117) (lf 1144052852273938499) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 109958679560256) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608356753915930) (lf 9002758787979561713686) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 794689)) (node (node (lf 119309428007063) (lf 7527091322972686172188) (lf 119309428007063) (lf 119309428007063)) (node (lf 57729796874311) (lf 1144031961552912470) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925349) (lf 7674674287159932289060) (lf 1925349) (lf 1925349)) (lf 3522863))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 1908903) (lf 5235015724) (lf 1908903) (lf 1908903)) (node (lf 100949364644899552838074382) (lf 1098953083653980168) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 9076870070726705397868) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918820095354028164) (lf 112155286855744) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 1144013269854847028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 8560226075896518934540) (lf 122610110881991) (lf 122610110881991)) (lf 7986815033)) (node (node (lf 84022336846697872777953286) (lf 954846689523777560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8523341879) (lf 116555749425216) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 8707836062781040951318) (lf 6241820749) (lf 6241820749)) (lf 3227913)) (node (node (lf 18143888187405) (lf 7822338307344378200092) (lf 18143888187405) (lf 18143888187405)) (node (lf 99135164195684672269221896) (lf 1098960780705824790) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 8707746009480191049784) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 1135023662652096556) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101206729) (lf 8707745983091911983112) (lf 15101206729) (lf 15101206729)) (lf 13577312605488510992464)) (node (node (lf 1155209) (lf 139651063988288) (lf 1155209) (lf 1155209)) (node (lf 35737953558553) (lf 9372080995515052818484) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288983) (lf 7674521155976508391444) (lf 6510288983) (lf 6510288983)) (lf 2072827)) (node (node (lf 100615985488007) (lf 1134990677303099416) (lf 100615985488007) (lf 100615985488007)) (node (lf 1663171) (lf 954873079682203720) (lf 1663171) (lf 1663171)) (node (lf 6510338135) (lf 1044936275599491104) (lf 6510338135) (lf 6510338135)) (lf 3440925)) (node (node (lf 86440483642843358226989070) (lf 86866653462558) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 119311039013001) (lf 138005219033120) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 8560181070686570725444) (lf 16443547813) (lf 16443547813)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 10625756950164884652056) (lf 1134993975837982750) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 100344827939109294114947084) (lf 5460866824533992112136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161865) (lf 8781587036667273412678) (lf 7584161865) (lf 7584161865))) (node (node (lf 10268778629) (lf 878288799225069596) (lf 10268778629) (lf 10268778629)) (node (lf 33538930286629) (lf 123151745286190) (lf 33538930286629) (lf 33538930286629)) (node (lf 117112149942421) (lf 8781713103371979554824) (lf 117112149942421) (lf 117112149942421)) (lf 1135041812513980628)) (node (node (lf 83418980840616371656237060) (lf 1144031961552699459) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564851) (lf 954863184077553718) (lf 1564851) (lf 1564851)) (node (lf 123709622395033) (lf 9002947938064399990804) (lf 123709622395033) (lf 123709622395033)) (lf 8523849793)) (node (node (lf 31338296188949) (lf 85769423519772) (lf 31338296188949) (lf 31338296188949)) (node (lf 98531217821732469624815622) (lf 123152819290190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 1107999865461932064) (lf 123709890961617) (lf 123709890961617)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199943) (lf 98960341893164) (lf 30239724199943) (lf 30239724199943)) (node (lf 8707854109071898132620) (lf 8707538817509052563464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 9003056057440805912656) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143932939) (lf 7516741676) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857885867424759956) (lf 1144052852273938478) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1107962482066194444) (lf 65426915254343) (lf 65426915254343)) (lf 1144050111280365782)) (node (node (lf 7822122132367603810436) (lf 7379400274593406222360) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8389107741) (lf 963882476215304256) (lf 8389107741) (lf 8389107741)) (node (lf 2056413) (lf 8560117995003019984918) (lf 2056413) (lf 2056413)) (lf 3195139)) (node (node (lf 828746454143238280) (lf 9371765730346996776988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729259986953) (lf 1144052852273938544) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 8560226089090658467876) (lf 1925351) (lf 1925351)) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1908901) (lf 7516717100) (lf 1908901) (lf 1908901)) (node (lf 62127843434573) (lf 7305658325498614562824) (lf 62127843434573) (lf 62127843434573)) (lf 61029808201775)) (node (node (lf 43433863536651) (lf 117653516083264) (lf 43433863536651) (lf 43433863536651)) (node (lf 105015642742935) (lf 7896125296833490157620) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 666610812324053006) (lf 135804250415255) (lf 135804250415255)) (lf 958521)) (node (node (lf 87421443301523) (lf 7379508360984463310872) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292319) (lf 117655261069376) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 9076861016248450646038) (lf 6241755165) (lf 6241755165)) (lf 3244303)) (node (node (lf 85837127663781805736280084) (lf 8265096193911231774748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 119311039013063) (lf 107762541953056) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693605) (lf 7969885253729721565240) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 878287699444989976) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 1144031961552699436) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 7674737322161552801800) (lf 14295916691) (lf 14295916691)) (lf 16443662547)) (node (node (lf 1543675923) (lf 1144024269602144328) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 954863182198341686) (lf 4362543157) (lf 4362543157)) (node (lf 5973401625) (lf 882786895388737556) (lf 5973401625) (lf 5973401625)) (lf 2072701)) (node (node (lf 6715326495144419672198) (lf 7896161310237346398232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926681079912863791333380) (lf 1008916275210747976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523604055) (lf 1107986671322202144) (lf 8523604055) (lf 8523604055)) (lf 3359007)) (node (node (lf 855771350710796430) (lf 810734798640676894) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8560226109437932765320) (lf 1107986673805738040) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 9076689904751377694788) (lf 7047274567) (lf 7047274567)) (lf 3490125)))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 918821192918990878) (lf 319523) (lf 319523)) (node (lf 114912724082829) (lf 7305541231908302716936) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542600) (lf 8707836089169320017990) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1646729) (lf 89620667564060) (lf 1646729) (lf 1646729)) (node (lf 64324987297813) (lf 109958679560238) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 9076437672385918910476) (lf 119311307415701) (lf 119311307415701)) (lf 1135041811574325428)) (node (node (lf 99516339626131) (lf 123152819290179) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056371) (lf 9371954895824997842998) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 972859988789952534) (lf 778333) (lf 778333)) (lf 8523751489)) (node (node (lf 48932092846101) (lf 85766202310684) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486466154191170060422) (lf 963886876006727764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709958062288) (lf 1108004263508508704) (lf 123709958062288) (lf 123709958062288)) (lf 3391789))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 100059853537324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535523106831) (lf 828737101985218568) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590605) (lf 8707908156658962727000) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 98963563241524) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 9371765743541136310324) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 8560117989505461846028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1144050110474928310)) (node (node (lf 7822230220957885309060) (lf 711652308303462424) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 138551150149788) (lf 1144026463994478656) (lf 138551150149788) (lf 138551150149788)) (node (lf 2056415) (lf 8560172038198548529174) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 237595) (lf 954848888547180572) (lf 237595) (lf 237595)) (node (lf 57730333745221) (lf 137998104789004) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 9076734923155465437220) (lf 1990891) (lf 1990891)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 1908873) (lf 1144024264971190316) (lf 1908873) (lf 1908873)) (node (lf 62127843418185) (lf 7969822176946659196936) (lf 62127843418185) (lf 62127843418185)) (lf 17047609574)) (node (node (lf 10671480971) (lf 10939662400) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925142) (lf 98963563331636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 972855590743441422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 860217)) (node (node (lf 100615985504407) (lf 7379517368183718068248) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543137) (lf 1135030259721961536) (lf 4362543137) (lf 4362543137)) (node (lf 15101304989) (lf 1107975676205760544) (lf 15101304989) (lf 15101304989)) (lf 3162391)) (node (node (lf 846763051944411276) (lf 1008892085954936860) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 119310502125705) (lf 138001997414432) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906709733) (lf 9002983986652628320312) (lf 15906709733) (lf 15906709733)) (lf 3211591))) (node (node (node (lf 7305658333200028598407) (lf 83567380529176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 98960341893166) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 9002902895471056437256) (lf 48933972369477) (lf 48933972369477)) (lf 7852679221)) (node (node (lf 10134659219) (lf 112157702848579) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 1135007169977516086) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973385241) (lf 1062930883167911956) (lf 5973385241) (lf 5973385241)) (lf 1139548161054572732)) (node (node (lf 7896026205551489900678) (lf 1134990677303492632) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 125907571875973) (lf 9372081006510169096264) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321431) (lf 1044942872669356064) (lf 15101321431) (lf 15101321431)) (lf 3490079)) (node (node (lf 8191210140077751713934) (lf 9297969747952281223198) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772262603) (lf 1071965573368102982) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 9002947964452679057476) (lf 7986798663) (lf 7986798663)) (lf 3440975)))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 954849989938020382) (lf 1466531) (lf 1466531)) (node (lf 130306155323589) (lf 666607513789169672) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 9003074066341757288518) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 86865915412510) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 139646433083438) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406084) (lf 9002686724887965515788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986667575)) (node (node (lf 117108525703317) (lf 138551552344176) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362575917) (lf 109956397858880) (lf 4362575917) (lf 4362575917)) (node (lf 1007711) (lf 1107967979624333334) (lf 1007711) (lf 1007711)) (lf 1024065)) (node (node (lf 48932092846089) (lf 8264952078723155656732) (lf 48932092846089) (lf 48932092846089)) (node (lf 48933166964805) (lf 1008923971792142422) (lf 48933166964805) (lf 48933166964805)) (node (lf 843843) (lf 1108015258624950304) (lf 843843) (lf 843843)) (lf 3408175))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 1368229) (lf 1135007169977434156) (lf 1368229) (lf 1368229)) (node (lf 100949364644900102929465414) (lf 972852292208558088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554371817676) (lf 9003074085033454960744) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 10537246853) (lf 100063074869302) (lf 10537246853) (lf 10537246853)) (node (lf 65424633258023) (lf 954862082686713908) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 8707745985290935238668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986913337)) (node (node (lf 47830836387863) (lf 711652311524687896) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362592287) (lf 138546787237952) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 8560226081394077073430) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 1302683) (lf 1134992876326354972) (lf 1302683) (lf 1302683)) (node (lf 48933703852041) (lf 1071941933398343700) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990819) (lf 9002947947960004640806) (lf 1990819) (lf 1990819)) (lf 3391803))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (node (lf 24741897609229) (lf 138546787237932) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771784) (lf 7305793433487435923464) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 62129856913489)) (node (node (lf 1171597) (lf 138546787147840) (lf 1171597) (lf 1171597)) (node (lf 1515577) (lf 963869283820683316) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 8560117990604973473806) (lf 1777753) (lf 1777753)) (lf 1024123)) (node (node (lf 118209782161559) (lf 83568118726680) (lf 118209782161559) (lf 118209782161559)) (node (lf 614467) (lf 1144052852273938496) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 882806686598234144) (lf 16980353229) (lf 16980353229)) (lf 3424537)) (node (node (lf 8117414155484147122316) (lf 918821190502809630) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455598217) (lf 130852286480416) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 9003074058645175894072) (lf 16443613413) (lf 16443613413)) (lf 3375433))) (node (node (node (lf 9740205143286557491204) (lf 918841536568459288) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 900819985864507438) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 9002947931467330224136) (lf 64327135043605) (lf 64327135043605)) (lf 7852433461)) (node (node (lf 7748434236364146507923) (lf 963886874261880899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 8265042165009354391606) (lf 516147) (lf 516147)) (node (lf 119311441764553) (lf 7674674278363839266836) (lf 119311441764553) (lf 119311441764553)) (lf 115457101795695841518534718)) (node (node (lf 13745439023113) (lf 7379409283991684235292) (lf 13745439023113) (lf 13745439023113)) (node (lf 7822338331541218279556) (lf 1008918474234003532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038111) (lf 936857579513495584) (lf 14967038111) (lf 14967038111)) (lf 3195173)) (node (node (lf 35736342749209) (lf 819742001116659742) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535388921925) (lf 1098992666072973339) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 8781623064364780814404) (lf 16577798375) (lf 16577798375)) (lf 3178833))))) (node (node (node (node (node (lf 90117) (lf 3473749) (lf 90117) (lf 90117)) (node (lf 53330676293661) (lf 963857187447767070) (lf 53330676293661) (lf 53330676293661)) (node (lf 59928551661581) (lf 1108015258960576620) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 7969930297422576746566) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778631) (lf 107212585173016) (lf 10268778631) (lf 10268778631)) (node (lf 31339638579237) (lf 5235015726) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400518164) (lf 8707908112678497615880) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139104664461493)) (node (node (lf 46732801155093) (lf 117655261069379) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548459) (lf 963870381587415094) (lf 1548459) (lf 1548459)) (node (lf 123709622493385) (lf 7674737328758622568468) (lf 123709622493385) (lf 123709622493385)) (lf 9408965512754617893054)) (node (node (lf 48929945346057) (lf 711654510547943452) (lf 48929945346057) (lf 48929945346057)) (node (lf 47834058006599) (lf 1135023662652096590) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510223393) (lf 1107994367903711264) (lf 6510223393) (lf 6510223393)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 1134993975838375966) (lf 15369412773) (lf 15369412773)) (node (lf 8707854109071898132676) (lf 6124994647185017716744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 8781623070961850581072) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7453250302387237781643) (lf 107212987826206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 1144031961552699438) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 972854491231813644) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204310323415)) (node (node (lf 117108525670533) (lf 1144052856904466556) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107765) (lf 1135017065582231616) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 7231952421693516349462) (lf 1827037) (lf 1827037)) (lf 7584096321)) (node (node (lf 119307280490633) (lf 819740899323330588) (lf 119307280490633) (lf 119307280490633)) (node (lf 44535120453641) (lf 1135030259722092640) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990885) (lf 7674728330355460833316) (lf 1990885) (lf 1990885)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 15637880999) (lf 116553870213164) (lf 15637880999) (lf 15637880999)) (node (lf 1712209) (lf 1107960283042938888) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 9076897092324469669996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 5235040320) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 900818889037381684) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 8707836057283482812428) (lf 122610110881943) (lf 122610110881943)) (lf 7986683961)) (node (node (lf 84023517438318590189256710) (lf 963853888912736280) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243487) (lf 1135023662652096576) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 8781623039076013375510) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 51129505521677) (lf 918820093407363100) (lf 51129505521677) (lf 51129505521677)) (node (lf 114912455614661) (lf 91269867290656) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 8781532985775163473976) (lf 7047258181) (lf 7047258181)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 1144030862041055276) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 8781532959386884407304) (lf 1728595) (lf 1728595)) (lf 1990771)) (node (node (lf 1712269) (lf 109962102440008) (lf 1712269) (lf 1712269)) (node (lf 4362543159) (lf 900819985864589366) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348761) (lf 8559964871516177481748) (lf 53332287348761) (lf 53332287348761)) (lf 2089211)) (node (node (lf 118208171532423) (lf 1143997876692058136) (lf 118208171532423) (lf 118208171532423)) (node (lf 1728707) (lf 9371900862525073948744) (lf 1728707) (lf 1728707)) (node (lf 6510338127) (lf 1062950674377408544) (lf 6510338127) (lf 6510338127)) (lf 3473693)) (node (node (lf 86441664369572614550798358) (lf 963857187447619614) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128107668906121) (lf 936838892849070116) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 8707755023276515573828) (lf 15369543845) (lf 15369543845)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516225560) (lf 1144001175226941470) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 100344827939107644646129676) (lf 5534653800828964536328) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960349040712) (lf 9002947965552190685254) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13490004101) (lf 85766403784732) (lf 13490004101) (lf 13490004101)) (node (lf 31339638464533) (lf 7516717102) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237829) (lf 9003074032256896827400) (lf 121510599237829) (lf 121510599237829)) (lf 1135041812513980596)) (node (node (lf 86321931657363) (lf 1144031966183538774) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564827) (lf 8265105215404137693238) (lf 1564827) (lf 1564827)) (node (lf 8265118743802991411352) (lf 9003074038853966594068) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 1040497)) (node (node (lf 48930482233365) (lf 1134992876326191132) (lf 48930482233365) (lf 48930482233365)) (node (lf 1035945575462789314) (lf 138546787516494) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1013431976714764496) (lf 1044953867785797664) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3195235) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 918833285130780716) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898083468) (lf 8781325793804024987656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016382146554406048989228) (lf 9003074071839315427408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957888517) (lf 4496818222) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002839869819446395028) (lf 819754092523339828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 7674584201973245181964) (lf 48934106488855) (lf 48934106488855)) (lf 1144050111280365750)) (node (node (lf 7822230220957885309074) (lf 8264843990133075312664) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685058205) (lf 1008918473160097856) (lf 12685058205) (lf 12685058205)) (node (lf 1810587) (lf 8781478923887937257494) (lf 1810587) (lf 1810587)) (lf 3219847)) (node (node (lf 972861642219094152) (lf 900805692213428252) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 48933703852101) (lf 118757658681432) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990887) (lf 8707800041680603316260) (lf 1990887) (lf 1990887)) (lf 3522869))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 15637880997) (lf 138546787123244) (lf 15637880997) (lf 15637880997)) (node (lf 53331750412361) (lf 7674593206973476683784) (lf 53331750412361) (lf 53331750412361)) (lf 69826438094895)) (node (node (lf 43433863667727) (lf 123156241842240) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968320663) (lf 918833287546896436) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 828740400520101902) (lf 135804116164759) (lf 135804116164759)) (lf 7852597337)) (node (node (lf 100615582834835) (lf 8264952076524132401176) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325175) (lf 1135024762163740736) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 828752495148040224) (lf 15101305045) (lf 15101305045)) (lf 3424531)) (node (node (lf 85837127663781805736280076) (lf 954848890426392604) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128107132035271) (lf 107760394469408) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 8560226100085774745656) (lf 7852564549) (lf 7852564549)) (lf 3195205))) (node (node (node (lf 11208417415) (lf 878288798956634136) (lf 11208417415) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 123152819290156) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134419) (lf 7969885227341442498568) (lf 14430134419) (lf 14430134419)) (lf 16577880275)) (node (node (lf 3422724115) (lf 954875276826345539) (lf 3422724115) (lf 3422724115)) (node (lf 3825639449) (lf 963870381587300406) (lf 3825639449) (lf 3825639449)) (node (lf 6510288981) (lf 936830091722489876) (lf 6510288981) (lf 6510288981)) (lf 8389566573)) (node (node (lf 7895918115861830975622) (lf 8265096191712208519192) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926681115941660810297348) (lf 9298167929425630068808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054815) (lf 891820483057057824) (lf 6376054815) (lf 6376054815)) (lf 3408159)) (node (node (lf 999886538786652302) (lf 7822230222052832739358) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262142083443769480) (lf 1044942876092203076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 7969930296323065118788) (lf 7047274535) (lf 7047274535)) (lf 3539277)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 9298077834343338311710) (lf 1351843) (lf 1351843)) (node (lf 112713566560397) (lf 7674476113383164837896) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 9076770970644182138950) (lf 1925227) (lf 1925227))) (node (node (lf 13490135177) (lf 85769423708188) (lf 13490135177) (lf 13490135177)) (node (lf 93089501971846011145191444) (lf 1144024264971190318) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771093) (lf 5534689831825006821388) (lf 134704738771093) (lf 134704738771093)) (lf 2023543)) (node (node (lf 117108525670547) (lf 123158389456992) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150015983770) (lf 1135007169977909302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761939) (lf 1044917583901622294) (lf 761939) (lf 761939)) (lf 8523620417)) (node (node (lf 31338296188937) (lf 85769423536156) (lf 31338296188937) (lf 31338296188937)) (node (lf 1035945575395639430) (lf 1008922872280514644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709823844560) (lf 1071984262045827104) (lf 123709823844560) (lf 123709823844560)) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 12282290311) (lf 918834384642424876) (lf 12282290311) (lf 12282290311)) (node (lf 61028331806735) (lf 882780298318970888) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598604) (lf 8781695132953935151192) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10537246859) (lf 100060054945846) (lf 10537246859) (lf 10537246859)) (node (lf 34638441930791) (lf 900818886352961588) (lf 34638441930791) (lf 34638441930791)) (node (lf 103366625961301253300994070) (lf 8707691942095406694412) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 974965)) (node (node (lf 1237015) (lf 7379409281792660979736) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 117653516173376) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 9002893895968383074326) (lf 1826971) (lf 1826971)) (lf 3449251)) (node (node (lf 253979) (lf 963856087936139292) (lf 253979) (lf 253979)) (node (lf 48933166948361) (lf 1071941932861472780) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 9076861023945032040484) (lf 1925315) (lf 1925315)) (lf 3473719))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279761125512) (lf 112155421147180) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 62128917192781) (lf 8560117987306438590472) (lf 62128917192781) (lf 62128917192781)) (lf 139654017663206)) (node (node (lf 10671480967) (lf 7516741696) (lf 10671480967) (lf 10671480967)) (node (lf 9076626847213796245654) (lf 1144013269854961716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 1071934784021987342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 729145)) (node (node (lf 118208171548823) (lf 8264961083723387158552) (lf 118208171548823) (lf 118208171548823)) (node (lf 11806208975238779568160) (lf 1144037459110920256) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 14832804045) (lf 828753594659684384) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 990878240020267148) (lf 1134992876326748188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128106595147913) (lf 118757658394656) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 9076770962947600744504) (lf 16443580645) (lf 16443580645)) (lf 3227975))) (node (node (node (lf 1122313) (lf 107212584779800) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 98963563118638) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 7969930263337716285448) (lf 64327135158293) (lf 64327135158293)) (lf 8389566549)) (node (node (lf 14161191059) (lf 117653516173379) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 1144014369366474806) (lf 12416639129) (lf 12416639129)) (node (lf 6510288921) (lf 1098959680723746836) (lf 6510288921) (lf 6510288921)) (lf 1139548160517701820)) (node (node (lf 7896026205551422750854) (lf 1143997876692451352) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377247941) (lf 954875278705459276) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114603743) (lf 1062957271447273504) (lf 17114603743) (lf 17114603743)) (lf 3522847)) (node (node (lf 18144022470681) (lf 819741997895434270) (lf 18144022470681) (lf 18144022470681)) (node (lf 13758980235) (lf 1098987168514752539) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 9076734940747651481668) (lf 7986798631) (lf 7986798631)) (lf 3457359)))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 9298113863140357341214) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 6789068426640514777096) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 9076861042636729712710) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 107212987432990) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 963886874261880878) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 828739301008474124) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 65428660084791)) (node (node (lf 99516071190661) (lf 139648916504688) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575901) (lf 954873077803057216) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 7674584207470803320854) (lf 680011) (lf 680011)) (lf 8389533761)) (node (node (lf 84628054252200188107210772) (lf 810733702350274588) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729259987013) (lf 9298167937122211463254) (lf 57729259987013) (lf 57729259987013)) (node (lf 843811) (lf 1108016358136594464) (lf 843811) (lf 843811)) (lf 3440943))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 1144014369366392876) (lf 15637733541) (lf 15637733541)) (node (lf 100948774286038799349235726) (lf 1044909887320227848) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554371768524) (lf 9076861061328427384936) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13758472325) (lf 1144021519950659638) (lf 13758472325) (lf 13758472325)) (node (lf 34638307581975) (lf 1008905279020466228) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 7674737324360576057356) (lf 119311441748167) (lf 119311441748167)) (lf 974953)) (node (node (lf 47830433718279) (lf 83567179055128) (lf 47830433718279) (lf 47830433718279)) (node (lf 8523358271) (lf 139646433083456) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 8707800033984021921814) (lf 6510321749) (lf 6510321749)) (lf 3383707)) (node (node (lf 1269907) (lf 1144000075715313692) (lf 1269907) (lf 1269907)) (node (lf 57729796874249) (lf 1098959681194197012) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 9076861025044543668262) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440955))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (node (lf 33538124849165) (lf 139646433083436) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556937) (lf 7674728314962298044424) (lf 123709085556937) (lf 123709085556937)) (lf 7584194665)) (node (node (lf 14026924173) (lf 138551552344128) (lf 14026924173) (lf 14026924173)) (node (lf 35737953558581) (lf 1008905280094470196) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 8707745986390446866446) (lf 48934106603593) (lf 48934106603593)) (lf 1040507)) (node (node (lf 100615985488019) (lf 954846689523925016) (lf 100615985488019) (lf 100615985488019)) (node (lf 680003) (lf 9371864833728054919240) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 891813885987192864) (lf 14832738461) (lf 14832738461)) (lf 3522841)) (node (node (lf 1302559) (lf 86868935147550) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 135247849324571) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 9076861034940148318264) (lf 15906676933) (lf 15906676933)) (lf 3408201))) (node (node (node (lf 1188989884648439812) (lf 107212584894488) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16308936883) (lf 100063074762798) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 9076734907762302648328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329169461)) (node (node (lf 1220629) (lf 116555749425219) (lf 1220629) (lf 1220629)) (node (lf 1007667) (lf 900819988549009462) (lf 1007667) (lf 1007667)) (node (lf 119311441764505) (lf 7969822183543728963604) (lf 119311441764505) (lf 119311441764505)) (lf 1148555360443678942)) (node (node (lf 31337759301653) (lf 7526983236581629083676) (lf 31337759301653) (lf 31337759301653)) (node (lf 8412634141899923931268) (lf 1135019264605814860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587295) (lf 972886377069330464) (lf 17114587295) (lf 17114587295)) (lf 3227941)) (node (node (lf 53328528793625) (lf 900806791725056030) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535388921869) (lf 1098992666543030352) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257863) (lf 8707908145663846449220) (lf 15638257863) (lf 15638257863)) (lf 3244369))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 1008893184392560670) (lf 53330676293657) (lf 53330676293657)) (node (lf 100344827939109294114947140) (lf 1130538762238869612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781959) (lf 8560226107782356140102) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004103) (lf 1134990677303123992) (lf 13490004103) (lf 13490004103)) (node (lf 29140480991253) (lf 116553870213166) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530437) (lf 9003056017858387312648) (lf 119311307530437) (lf 119311307530437)) (lf 139104664330421)) (node (node (lf 46732801187861) (lf 117660831318102) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548443) (lf 100063074959414) (lf 1548443) (lf 1548443)) (node (lf 123709622493337) (lf 8560181044298291658772) (lf 123709622493337) (lf 123709622493337)) (lf 1040509)) (node (node (lf 48932092846103) (lf 85766202294300) (lf 48932092846103) (lf 48932092846103)) (node (lf 98530627489893313900199942) (lf 1008923970718318670) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106389051217826615441096736) (lf 1044949469739221024) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 1026919682161262724) (lf 1144001175227334686) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8117504253868195217548) (lf 7305586267904576503816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930605) (lf 8707908152260916215888) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 1144001175226966046) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 123152819290158) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1062926485121400844) (lf 1761367) (lf 1761367)) (lf 140204310323383)) (node (node (lf 117110136348821) (lf 5829873772398985314328) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 1144024264971190336) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 7674674279463350894614) (lf 1810643) (lf 1810643)) (lf 3162371)) (node (node (lf 119309428007061) (lf 7896026204447548293148) (lf 119309428007061) (lf 119309428007061)) (node (lf 57730333745223) (lf 1144037459111051360) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876163) (lf 7674737337554715590692) (lf 1876163) (lf 1876163)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3506545) (lf 13221666949) (lf 13221666949)) (node (lf 1515685) (lf 117653516058668) (lf 1515685) (lf 1515685)) (node (lf 44535523156041) (lf 7674584199774221926408) (lf 44535523156041) (lf 44535523156041)) (lf 62129856700463)) (node (node (lf 25840603750411) (lf 13086867520) (lf 25840603750411) (lf 25840603750411)) (node (lf 100617327796375) (lf 9371846808334429126708) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 9076861010750892507148) (lf 135804250415303) (lf 135804250415303)) (lf 958569)) (node (node (lf 84023517546404981246148614) (lf 6715425574329711493144) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341871) (lf 1144030862041055296) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 9076770944255903072278) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 85835946946058649289785356) (lf 9298077833243826683932) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 119310502125765) (lf 101158828113947) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258149) (lf 9002893914660080746552) (lf 7047258149) (lf 7047258149)) (lf 3408193))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 25841409253391) (lf 117655261069356) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167571) (lf 9002893888271801679880) (lf 5839167571) (lf 5839167571)) (lf 7986913395)) (node (node (lf 1712265) (lf 109964249923656) (lf 1712265) (lf 1712265)) (node (lf 3825655833) (lf 918834384642506806) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 8707538824106122330132) (lf 5973401673) (lf 5973401673)) (lf 2056435)) (node (node (lf 118209782210711) (lf 8265042148516679974936) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 963880278936961096) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 1071957873766367264) (lf 6510338079) (lf 6510338079)) (lf 3490077)) (node (node (lf 86441664369572614550798350) (lf 86868935163934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8560262142083443769540) (lf 1130517866685792292) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 8781541999571487998020) (lf 1892455) (lf 1892455)) (lf 3440973)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516209176) (lf 900806794409476126) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 114912724082885) (lf 630578716770140168) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 9076734941847163109446) (lf 15638257865) (lf 15638257865))) (node (node (lf 1253513) (lf 107212853215260) (lf 1253513) (lf 1253513)) (node (lf 64325255864357) (lf 138546787123246) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007239381) (lf 9076861008551869251592) (lf 134705007239381) (lf 134705007239381)) (lf 1135041812513849524)) (node (node (lf 99516071190675) (lf 123152819290147) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056383) (lf 963870383332311094) (lf 2056383) (lf 2056383)) (node (lf 1008925627905638552) (lf 9076861015148939018260) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 1040481)) (node (node (lf 31337759285257) (lf 1144000075715149852) (lf 31337759285257) (lf 31337759285257)) (node (lf 963880284776317062) (lf 139646433361998) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123709958095064) (lf 1062968266563715104) (lf 123709958095064) (lf 123709958095064)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 98963563118636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535523139655) (lf 9002686722688942260232) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824868412175078228012) (lf 9076861048134287851600) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217805837) (lf 98960543318068) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 8264961099116549947444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003799) (lf 7231952416195958210572) (lf 65426781003799) (lf 65426781003799)) (lf 1144050111280234678)) (node (node (lf 7822230218758660702340) (lf 702645112269930520) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980091061) (lf 112157702848576) (lf 16980091061) (lf 16980091061)) (node (lf 1827027) (lf 9002839852772854530070) (lf 1827027) (lf 1827027)) (lf 3293443)) (node (node (lf 972878684850667656) (lf 918820090991345692) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 57729796874309) (lf 1044920334828765192) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 8781587017975575740452) (lf 1892547) (lf 1892547)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 1515657) (lf 139646432968748) (lf 1515657) (lf 1515657)) (node (lf 62127843434569) (lf 7231952413996934955016) (lf 62127843434569) (lf 62127843434569)) (lf 16040935654)) (node (node (lf 9961593097067773902854) (lf 123151745310784) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7010591510958326464662) (lf 9298077846437966217268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 882783596853854222) (lf 122609976533143) (lf 122609976533143)) (lf 7852597305)) (node (node (lf 118207768879251) (lf 810731503327019032) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325151) (lf 1144031961552699456) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 936838887815544864) (lf 15101305037) (lf 15101305037)) (lf 3195157)) (node (node (lf 85837127663780156267462668) (lf 963856089681149980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 114912455614601) (lf 138001863180320) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 8707800052675719594040) (lf 7852564517) (lf 7852564517)) (lf 3342661))) (node (node (node (lf 13355901063) (lf 810731500307120152) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 138546787516460) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929188018558074372242) (lf 8560181037701221892104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577880243)) (node (node (lf 5570207763) (lf 954875284275494988) (lf 5570207763) (lf 5570207763)) (node (lf 4362543129) (lf 1008906378532094006) (lf 4362543129) (lf 4362543129)) (node (lf 5973385289) (lf 972858889278324756) (lf 5973385289) (lf 5973385289)) (lf 114852565098911132447113276)) (node (node (lf 7896026205551489900690) (lf 954846691403137048) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 117111747322053) (lf 1135017065582559304) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 936856480001851424) (lf 8523604047) (lf 8523604047)) (lf 3440927)) (node (node (lf 999903581552459926) (lf 7896017198347805163550) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8560262142083443753096) (lf 1098986069473263684) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927751) (lf 8560226106682844512324) (lf 7449927751) (lf 7449927751)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 86868935426078) (lf 1368227) (lf 1368227)) (node (lf 130305886871693) (lf 8559919828922833928200) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 8707908146763358076998) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 107212853608476) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 1144026463994478638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 666609712812425228) (lf 121510330671253) (lf 121510330671253)) (lf 8523800663)) (node (node (lf 86321931657349) (lf 138549404860528) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548349) (lf 1144014369366868022) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 1062931982679539734) (lf 761931) (lf 761931)) (lf 1024113)) (node (node (lf 48930482233353) (lf 810733699129049116) (lf 48930482233353) (lf 48930482233353)) (node (lf 1646665) (lf 1135023662652325972) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 1108013059601661984) (lf 843877) (lf 843877)) (lf 3506477))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 963870381587218476) (lf 15503646887) (lf 15503646887)) (node (lf 52232104501263) (lf 891787497707929608) (lf 52232104501263) (lf 52232104501263)) (node (lf 138554371817700) (lf 9076861052532334362712) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13758472331) (lf 963870381587324982) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 918833285130879028) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 9002839847275296391180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986913385)) (node (node (lf 47830433718291) (lf 711652309242986520) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362592311) (lf 123151745400896) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 7674737329858134196246) (lf 1728715) (lf 1728715)) (lf 3482023)) (node (node (lf 221203) (lf 1008892084880932892) (lf 221203) (lf 221203)) (node (lf 57729259970569) (lf 85221680873486) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 7674674288259443916838) (lf 1925283) (lf 1925283)) (lf 3506487))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 123151745400876) (lf 3154485291) (lf 3154485291)) (node (lf 12396644407632502292552) (lf 8707691939896383438856) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 62129856946281)) (node (node (lf 86871016292486) (lf 13087146048) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651826838) (lf 8265096207105371308084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 1107963581577822222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7047159865)) (node (node (lf 100615582834823) (lf 819738702581776408) (lf 100615582834823) (lf 100615582834823)) (node (lf 565315) (lf 138546787516480) (lf 565315) (lf 565315)) (node (lf 16980353237) (lf 972868784883023904) (lf 16980353237) (lf 16980353237)) (lf 3375385)) (node (node (lf 990895282651873428) (lf 1144000075715706908) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 119311039013061) (lf 127553751547936) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241477) (lf 8707908139066776682552) (lf 15638241477) (lf 15638241477)) (lf 3293511))) (node (node (node (lf 40133852209159) (lf 900803493189935128) (lf 40133852209159) (lf 40133852209159)) (node (lf 3691405331) (lf 1144013269854748718) (lf 3691405331) (lf 3691405331)) (node (lf 64327403610181) (lf 8560226073697495678984) (lf 64327403610181) (lf 64327403610181)) (lf 8389566517)) (node (node (lf 12013723795) (lf 13087146062) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 7527172402059630149686) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 1107966880112705556) (lf 5973286937) (lf 5973286937)) (lf 9335178535360133824700)) (node (node (lf 1253401) (lf 711654506118758428) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 963882477960216652) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321375) (lf 1098986069003108384) (lf 15101321375) (lf 15101321375)) (lf 3244321)) (node (node (lf 35736342749213) (lf 7379517371482252951582) (lf 35736342749213) (lf 35736342749213)) (node (lf 1053954476615417994) (lf 1062963869524000848) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 8560262135479863541828) (lf 6912794663) (lf 6912794663)) (lf 3490127)))) (node (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 963857189192777758) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130306155323533) (lf 7674512142180183867400) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 9076870049835984470086) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 918841536971112478) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 116555749425198) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 882782497342226444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69826975031351)) (node (node (lf 117108257235077) (lf 139646433361987) (lf 117108257235077) (lf 117108257235077)) (node (lf 8389140541) (lf 963880277192015936) (lf 8389140541) (lf 8389140541)) (node (lf 1007699) (lf 9002749780780306956310) (lf 1007699) (lf 1007699)) (lf 925793)) (node (node (lf 101715094462613) (lf 9297969746852769595420) (lf 101715094462613) (lf 101715094462613)) (node (lf 40136939708425) (lf 9371954913417183887446) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 1108019656671526944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 1515687) (lf 109955995140140) (lf 1515687) (lf 1515687)) (node (lf 100949364644900102929465358) (lf 1062924286098145288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 9003083092232709718120) (lf 1957999) (lf 1957999))) (node (node (lf 13758603405) (lf 109955995164736) (lf 13758603405) (lf 13758603405)) (node (lf 65424633159703) (lf 98963563216948) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 8707754992490189996044) (lf 135804250415315) (lf 135804250415315)) (lf 974937)) (node (node (lf 47832447000599) (lf 900803493190025240) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 963886874261880896) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 9002947939163911618582) (lf 6510321741) (lf 6510321741)) (lf 3178761)) (node (node (lf 1269899) (lf 900805694897848348) (lf 1269899) (lf 1269899)) (node (lf 57730333745161) (lf 82471626735638) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876069) (lf 7674728341350577111096) (lf 1876069) (lf 1876069)) (lf 3506491))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 963886874261880876) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432137) (lf 7969876220142187741192) (lf 14027432137) (lf 14027432137)) (lf 62129722695761)) (node (node (lf 1171593) (lf 139648916504640) (lf 1171593) (lf 1171593)) (node (lf 31339772813337) (lf 1135006070466281524) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401685) (lf 9076861011850404134926) (lf 5973401685) (lf 5973401685)) (lf 1007731)) (node (node (lf 118208171532435) (lf 1008889885857677336) (lf 118208171532435) (lf 118208171532435)) (node (lf 1614019) (lf 109958679609416) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 936849882931986464) (lf 16980353181) (lf 16980353181)) (lf 3375389)) (node (node (lf 18144022421519) (lf 1134993975837818910) (lf 18144022421519) (lf 18144022421519)) (node (lf 119310502109321) (lf 135250333057056) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 7674737355146901635140) (lf 15906676901) (lf 15906676901)) (lf 3424585))) (node (node (node (lf 9740205143286557491204) (lf 954846689523949592) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282388627) (lf 1144014369366392878) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 8560262102494514708488) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576213)) (node (node (lf 15944596496403) (lf 116561319690324) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124558540946620442) (lf 9371846809433940754486) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509769) (lf 9076626827968315326484) (lf 123709622509769) (lf 123709622509769)) (lf 1148555360443678910)) (node (node (lf 18143619768329) (lf 711654508266242076) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412670170696942895236) (lf 1144026463994773580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 1044943972181000224) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 53330676293663) (lf 918821190502973470) (lf 53330676293663) (lf 53330676293663)) (node (lf 59928820162629) (lf 1108013062084804712) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 9003074065242245660740) (lf 15638257831) (lf 15638257831)) (lf 3375445))))) (node (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808796184) (lf 86868935311390) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 100344237589254090412032012) (lf 1108016360619688046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 8707800060372300988486) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268778631) (lf 1143997876692082712) (lf 10268778631) (lf 10268778631)) (node (lf 64324987412517) (lf 117653516058670) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 9076842994153359736840) (lf 134704738771155) (lf 134704738771155)) (lf 134705544077493)) (node (node (lf 83418980840614172431630340) (lf 1135024762163740739) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056381) (lf 1135007169977630774) (lf 2056381) (lf 2056381)) (node (lf 119311307448473) (lf 8560226080294565445652) (lf 119311307448473) (lf 119311307448473)) (lf 8523849841)) (node (node (lf 18143619751945) (lf 918820090991181852) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217785703672605851654) (lf 117655261069390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025179345) (lf 1062963868517138464) (lf 123710025179345) (lf 123710025179345)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 4295344172) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 7674521149379438624776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722466349) (lf 8781695128555888640080) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740957888523) (lf 4496818220) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002857885867424759972) (lf 139646433361966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 1071933684510359564) (lf 48934106587207) (lf 48934106587207)) (lf 140204310192311)) (node (node (lf 117110136283269) (lf 702645109048705048) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107757) (lf 112155421147200) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 7969822184643240591382) (lf 1810635) (lf 1810635)) (lf 3187075)) (node (node (lf 119309428007049) (lf 819740901605031964) (lf 119309428007049) (lf 119309428007049)) (node (lf 48933166964745) (lf 9372081019704308629600) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 7969930278730879074340) (lf 1876131) (lf 1876131)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 1351817) (lf 123151745286188) (lf 1351817) (lf 1351817)) (node (lf 53331750412365) (lf 8560027915313891016712) (lf 53331750412365) (lf 53331750412365)) (lf 61030076637231)) (node (node (lf 43432789794827) (lf 116553870237760) (lf 43432789794827) (lf 43432789794827)) (node (lf 135801968418967) (lf 7822338320538517733428) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 9076870017950147264524) (lf 119311441649815) (lf 119311441649815)) (lf 958553)) (node (node (lf 84023517546408279848181766) (lf 810731500105793560) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8523341855) (lf 1008923970718318656) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 9003074039953478221846) (lf 8389369933) (lf 8389369933)) (lf 3195149)) (node (node (lf 85837127537679366701088780) (lf 85769423798300) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 128106595147973) (lf 101163324604448) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 7674737348549831868472) (lf 7315693637) (lf 7315693637)) (lf 3440961))) (node (node (node (lf 11208351879) (lf 702645109250031640) (lf 11208351879) (lf 11208351879)) (node (lf 34637770711055) (lf 1135024762163740716) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 9076680864566774104072) (lf 14430150867) (lf 14430150867)) (lf 16577896691)) (node (node (lf 114358739894408) (lf 1135017070347386952) (lf 114358739894408) (lf 114358739894408)) (node (lf 35737953542169) (lf 100060793143350) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106505241) (lf 828743699054985236) (lf 48934106505241) (lf 48934106505241)) (lf 2056427)) (node (node (lf 118209782145159) (lf 900803495874592792) (lf 118209782145159) (lf 118209782145159)) (node (lf 46734412161093) (lf 9371909869724328706120) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 1098979471933243424) (lf 6376054863) (lf 6376054863)) (lf 3522845)) (node (node (lf 86441664369572064459407374) (lf 1144001175226794014) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7969930299079227113608) (lf 936849885817864248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 9002902928456405270596) (lf 7449944167) (lf 7449944167)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 918821190637289502) (lf 303139) (lf 303139)) (node (lf 130306155323595) (lf 6789032397843495747592) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241481) (lf 8560262136579375169606) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490135177) (lf 963856087936163868) (lf 13490135177) (lf 13490135177)) (node (lf 64325255864341) (lf 139646432968750) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 9076870015751124008968) (lf 134704738771141) (lf 134704738771141)) (lf 1103514964915290292)) (node (node (lf 117108257235091) (lf 123156241973344) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466523) (lf 1008906379606097974) (lf 1466523) (lf 1466523)) (node (lf 977398781112287384) (lf 936831191234117654) (lf 977398781112287384) (lf 977398781112287384)) (lf 1040449)) (node (node (lf 48929945329673) (lf 819740897712652316) (lf 48929945329673) (lf 48929945329673)) (node (lf 1035937878814244998) (lf 1144052852273938510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123709958095056) (lf 1071975465952673824) (lf 123709958095056) (lf 123709958095056)) (lf 3375405))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1135006070465789996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028331806791) (lf 738665108095631368) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639757) (lf 9076870055333542608976) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797112474035109892) (lf 900818886352986164) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9002857885867424645268) (lf 819754095744565300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 7674674273965792755724) (lf 65426780905495) (lf 65426780905495)) (lf 1112522164304265398)) (node (node (lf 7822230220957683957892) (lf 6715326495137909162008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16980091037) (lf 1135019264605519936) (lf 16980091037) (lf 16980091037)) (node (lf 1827019) (lf 9076626829067826954262) (lf 1827019) (lf 1827019)) (lf 3326211)) (node (node (lf 972878684850651272) (lf 85767141982236) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 44535120437257) (lf 85221546655756) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 9002947946860493013028) (lf 1892515) (lf 1892515)) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 1908921) (lf 109958679560236) (lf 1908921) (lf 1908921)) (node (lf 62128917192783) (lf 7674674271766769500168) (lf 62128917192783) (lf 62128917192783)) (lf 17047609578)) (node (node (lf 9961593105863866925062) (lf 123158389325888) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361651925158) (lf 963869282075787316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 891790796242812942) (lf 135804116066455) (lf 135804116066455)) (lf 860249)) (node (node (lf 87421443301511) (lf 819738699360550936) (lf 87421443301511) (lf 87421443301511)) (node (lf 139650796011678) (lf 123152819290176) (lf 139650796011678) (lf 139650796011678)) (node (lf 16980386013) (lf 972867685371379744) (lf 16980386013) (lf 16980386013)) (lf 3277077)) (node (node (lf 103914386137229) (lf 9371909845535072895004) (lf 103914386137229) (lf 103914386137229)) (node (lf 128107668906183) (lf 108862053597216) (lf 128107668906183) (lf 128107668906183)) (node (lf 6778560549) (lf 9002947957855609290808) (lf 6778560549) (lf 6778560549)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 819738699561877528) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 139646433361964) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1744981) (lf 8707754990291166740488) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 82814444134824463330082835) (lf 963882483530252364) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416639157) (lf 100063074844726) (lf 12416639157) (lf 12416639157)) (node (lf 48933972287513) (lf 1044916484389994516) (lf 48933972287513) (lf 48933972287513)) (lf 1139548161054703836)) (node (node (lf 7896026202252887867526) (lf 1008889886931681304) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 112713432342661) (lf 1144024264971518024) (lf 112713432342661) (lf 112713432342661)) (node (lf 6375989279) (lf 972885277557686304) (lf 6375989279) (lf 6375989279)) (lf 3473695)) (node (node (lf 999903581552459918) (lf 810734801861902366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302231115) (lf 1044943975603830854) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 8707800059272789360708) (lf 7449927719) (lf 7449927719)) (lf 3408207)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 1144001175227056158) (lf 1400995) (lf 1400995)) (node (lf 121510062301381) (lf 8707493781512778776584) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 9076843028238220197958) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 1144021518205829148) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 138546787237934) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 7674521151578461880332) (lf 134704470204565) (lf 134704470204565)) (lf 8523800631)) (node (node (lf 99516339658901) (lf 138546787516483) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575925) (lf 918844280247222336) (lf 4362575925) (lf 4362575925)) (node (lf 1007709) (lf 1071939182068498454) (lf 1007709) (lf 1007709)) (lf 1024097)) (node (node (lf 48932092911641) (lf 7527082315773431414812) (lf 48932092911641) (lf 48932092911641)) (node (lf 44535120453701) (lf 1144030862041284692) (lf 44535120453701) (lf 44535120453701)) (node (lf 827427) (lf 1099008059235991584) (lf 827427) (lf 827427)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1008906378532012076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028197523471) (lf 936823494652723208) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307833233612) (lf 9076870059731589120088) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 112710479093899) (lf 963877534855512118) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 98961281515572) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511405016791359471638) (lf 9076626823570268815372) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986913369)) (node (node (lf 30238650343447) (lf 8264852997332330070040) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592303) (lf 7516831808) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 7969930271034297679894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3514795)) (node (node (lf 1286299) (lf 85769423683612) (lf 1286299) (lf 1286299)) (node (lf 57730333810761) (lf 81372115107860) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990851) (lf 8707745999584586399782) (lf 1990851) (lf 1990851)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 128654337392778) (lf 7516831788) (lf 128654337392778) (lf 128654337392778)) (node (lf 12396716465226540220488) (lf 8781478916191355863048) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 7584211049)) (node (node (lf 9597722761) (lf 138549404860480) (lf 9597722761) (lf 9597722761)) (node (lf 9076653868811560468630) (lf 954862084565925940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 7674584203072756809742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13872483031964266987576)) (node (node (lf 118207768879239) (lf 900803493190172696) (lf 118207768879239) (lf 118207768879239)) (node (lf 581699) (lf 139646433361984) (lf 581699) (lf 581699)) (node (lf 14832803997) (lf 1107976775717404704) (lf 14832803997) (lf 14832803997)) (lf 3408153)) (node (node (lf 990895282651873420) (lf 86865713922078) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128107132035269) (lf 138004279394336) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 8781695115361749106744) (lf 15638241445) (lf 15638241445)) (lf 3342663))) (node (node (node (lf 1188963496369373188) (lf 918817891968114712) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12282405043) (lf 100059853537326) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 8707800026287440527368) (lf 48933972254741) (lf 48933972254741)) (lf 7852564533)) (node (node (lf 14161207443) (lf 139651063988302) (lf 14161207443) (lf 14161207443)) (node (lf 101717040857240) (lf 900819986267308086) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622509781) (lf 7674584206371291693076) (lf 123709622509781) (lf 123709622509781)) (lf 2089087)) (node (node (lf 18143619768341) (lf 711654507326717980) (lf 18143619768341) (lf 18143619768341)) (node (lf 8412670172896167502018) (lf 9298122895628379537484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 1107993268392067104) (lf 17114587351) (lf 17114587351)) (lf 3178789)) (node (node (lf 53328528793629) (lf 7896026205547059920926) (lf 53328528793629) (lf 53328528793629)) (node (lf 1679437) (lf 1071971067906097179) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 8707836088069808390212) (lf 16040927463) (lf 16040927463)) (lf 3539279)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 9371909846634584522782) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121509793800333) (lf 7969660047360073564168) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 8560262142076933308496) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 89620801781790) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 1144030862041055278) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 891789696731185164) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204310421719)) (node (node (lf 117110136316053) (lf 139651063988336) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074925) (lf 1008916274136809536) (lf 4094074925) (lf 4094074925)) (node (lf 1007691) (lf 7305658333195195957270) (lf 1007691) (lf 1007691)) (lf 925761)) (node (node (lf 119307280507029) (lf 819740898383806492) (lf 119307280507029) (lf 119307280507029)) (node (lf 48933703852103) (lf 1135024762163953750) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 7674593222366639472676) (lf 1892581) (lf 1892581)) (lf 3506479))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 1368201) (lf 112155286831148) (lf 1368201) (lf 1368201)) (node (lf 100949364644900102929432590) (lf 1071931485487104008) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929839) (lf 9076870068527682142312) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112710479093893) (lf 109964249595968) (lf 112710479093893) (lf 112710479093893)) (node (lf 93694038668630720082395158) (lf 1135006070465888308) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 9076689873965052117004) (lf 119311441748119) (lf 119311441748119)) (lf 974905)) (node (node (lf 47832447049751) (lf 83568118579224) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 1008922871206674496) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 8560262110191096102934) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 1286173) (lf 9371846795140289593372) (lf 1286173) (lf 1286173)) (node (lf 99135754527527676485877828) (lf 1071941933532561430) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726437) (lf 7969876246530466807864) (lf 7315726437) (lf 7315726437)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 11068316684945203691532) (lf 116555749425196) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15101206733) (lf 8560172030501967134728) (lf 15101206733) (lf 15101206733)) (lf 7584161873)) (node (node (lf 1712271) (lf 139646432993344) (lf 1712271) (lf 1712271)) (node (lf 3825655861) (lf 1144013269855240244) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 675621310113693716) (lf 48934106603545) (lf 48934106603545)) (lf 1007723)) (node (node (lf 118209782145171) (lf 83570400428056) (lf 118209782145171) (lf 118209782145171)) (node (lf 1630403) (lf 1144024264971239496) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 972878680487821344) (lf 1826911) (lf 1826911)) (lf 3391773)) (node (node (lf 52229017165847) (lf 86865713938462) (lf 52229017165847) (lf 52229017165847)) (node (lf 128107668971721) (lf 135248185573408) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 7969885260326791331908) (lf 16443547845) (lf 16443547845)) (lf 3457353))) (node (node (node (lf 1188989885655097350) (lf 963853888912908312) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8929043885775664726162) (lf 109955995140142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 8707836055084459556872) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576181)) (node (node (lf 29139004497941) (lf 1135023662652096579) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564861) (lf 918834387058524214) (lf 1564861) (lf 1564861)) (node (lf 123709622509721) (lf 7674728321559367811092) (lf 123709622509721) (lf 123709622509721)) (lf 1148555360443547838)) (node (node (lf 31338296188951) (lf 7895918118056491204636) (lf 31338296188951) (lf 31338296188951)) (node (lf 8412670172895966150788) (lf 963886874261880910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332287299617) (lf 1062958370958917664) (lf 53332287299617) (lf 53332287299617)) (lf 3309861)) (node (node (lf 35736342732825) (lf 86866653610014) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535388872717) (lf 1108015258624950299) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 9076861041537218084932) (lf 16577847527) (lf 16577847527)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p25108 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3de63338f778d9236ba34dc46f09220dac6d14653804600ac0138f768c2736c42fa821106ae2f9439f87450e86213c3e0881f10561f5c3c583890462129434d816d0b3a184c30a8dad0bee194c1a6857b0dfd3dde67b8da309220d742ea8f7587b60df2780c21103020ad4780807e9ee7064c6a64f559b4e1b4c6d08f551ee3090c6cf4f559b4e36947aa87ce9eaf17e47ab4f558bf2014c7aa807f0e8a1d0c3e0881f0fae1e2c7b586671edf1b1c6d74f6b86ae08442fa823107120ac425286ae9eaf17d410883570e7e1d1442787c110561f5c1c484a51ed51f3e6d28da700a636c425487cf109a1cf47ab4f6d8faa3d6c1174f6b8d5e16c4331864d0b3a18546d644a986ae17c425483889ed30d347b3c57b03d93d9600380170bbe123c1be4f63892204a27b0ce870fa13d7e3628dae9ebb1aec6d84f5b903e1e2a261c4c3097f12fc29b4f599dca20c27abc07f1eab06546a64f53842217ac2ce4f518b621a2223ac3550b9611d41b54f4f85021a3a7a6c06f1d313d2e27d846709a93d262ef848f1dd939561ae8e549e8f05f46a64f45857a3cd27a1c029004a32aa7a0c5f1095e0e2279fc07d05ab207c3a142d385a60c2416a405580aa07740a14edf841e3b7a79ac2111e693cf63c38749908e1d2279dc4c707213ce6003816a9e6f08441178eff00f93cd62f5805b04613cce1af838a9e630844074817b056a08c40a28789107a1d4a797c069071d0abe110812705570abc18082aa9e5b152c795c5710b153ca60a9857909a93c9e08c855709393c96262838a9e47116c3464f2187ae17543084c4198822afc1938a2898830c7418b8319145d30be0b88ce7031e357a0b8c18d033233b20b6c171002605b2348cc1918820a44617468d8a96140c2c5463b8d22168c34640b7803202dc73046398c76168431c4307860e0bfc380479390861e4a78fc6750cf22d0a78ec25504dd3c6e2f182249e33122429b4f178cce1a2a0f7c30505fe15d40f74f1581e205aa789c7c110711de61088f0b0fa21f54427881f0ef21e2c10f82df04610876107802f04ba0872737c0f102591ac6333868e8d5b1ab42d586b08b2706e473785368b23164c29185908f7f0bf43e487be8f63212c3d841d7836e075a788c5750b153bd60298ef49e1f0adc1184f0d8bea3c2e1ab83869e130d741bd800907e93c1e1ab805f07113c160228128842b085430185ba9e0708440be82bd00ee3c061188eff8ca21cf277ec0f7097e11b277dc07b1df31de477bc84f0e7d3bc67758ef100f51fe677287f89deb0d5c1c3807b1de71f3c778c84d0e793bbe42a880190962002776c35d07ba00ec1be4eeb86ae08443c187cf04621a641c4484987b61842399c73310913ba634c8e0c9dcf0d541b44ee5909a1f3a771cb21141a07e44b34979841e0872372c9ab12f207e449446698dca19a2770c3550b860eb41b446698cd214da76fc28b0b8a00cc10f4edd8d0a1bc276dc0f102513b662bd834d0e0139661a48e589daf154c1b684249dab1b8c2bb86a70dfd3b4e0d9833f026e078a768c1b30686032c0f24ecf8d0219f42dd41ed837207b2766c4b51d973a0c3b64ba7974e2d4c5a7870716a12e9e5d38ba50e122e8a5d3c7110e362e9a379c5590de504c637086f10de6199c2ec85ba825704ac00581309d9301141bc472b800a1cac3944ec78c3a0fd21c9c06d07251d66425875887270d7c267860507253b162ea83769d87171410e478186be1e02760c34b0df93afe2a984289d7b09dc1674ebb808a04b275cc32d04493ade078816e8e071b8c3814ea786be3a9a75ac35d0426011c0104eb388ce14da758c3c71d453abe427874c9d5b178c023837a9d57213c3bc4ea98cce1aba753c4c707920e32752c3cb1d4717ec74e4781898e0f241c847318e621e02051c1bd01453a861af838c9d3b0d7c1c74e9986be3a7252ac5650ade29523b4ce990ed13a7e21d8e538e6a1dba3f9ce530fe53a76303838e846f085411b4e9b88b6162a74cc85f1041048e091811300413a5e087811d004107562ab81d48937154c24d4e9586be0e4a749c35f0c0e0e4a748c54d08b61092747c78f0fdb217c3f6474f907a1d3a41dc84710751eae33386888e731ce43d54e8d8a9e3a2e1968e898dc21bca743c84f0f95201e42f88069d0b1d7c41147358e6a1fca3c8c8530f21203e413880e9d071ccc4054e81901e209c3da4e7d836e39f23d3c7a710961d8273ec55d1cf91bf637186fc9cff1f2c42788329cfb0cbc0eb4e7b8f4e212c42a4e798e661ec41604e778bf21842355c59f0d5539d639b885890831cd44204e73842e08641894e5f866a397a738c7c50ebf214c3af4e6f81ee07b23d2c8530f4939b61b083630a6d39ae13982949cd31374232847e9ccf119425a4e6585da0ba44a44e638656045c722473b8e76201c25a4e6183ae074c195812c9cbf09cc1604e5d85e606b272dc11f035d39660dc815103d9395e2e986109cab177c1be48298eee194642687828c9f193c2d486508f431ce43d047278e4e20a42ce4e539086218a043c2f3010e05540d64e5184de218c3cec8430f391e5e42f87969c9f03c40104e4d837207ba725c467093939263e1885d90be1da23b8c8270ee11d9642f885c8e6f1cdc3b241d5836e04640ea4e478b6216a40dc81ed02a605443574e45836e0752049c093035d) (q (ReplayFast.packedGroup 6 0xac03d47cf99ee3d7c33385df1edd1ede6d886bb01011e0e3a28f130c151d4678987448e9b3aa47af4729872a3a7234dc06d195517ce1af806d099e0e421c7c05b1e61031e2fd835f071d02060408da90bf6031c1ca835f0be60e3e031838e8be73dc46cf8c4500a202046d4869b00da346c39485d51b4600ac3a68db10be63c0c6a6474d818e36a42ea8da30766369c04085fb06be0e547924729810236a42fd85fd018d1a6e04080c7072a3a8c6d440818102093c6d4465383423bc2040cf791b5202041288c44810336940638da9073a368c04085978baa165a040cda51ee2367c6d48da10ca6017c67b818d0d3617e46d885cb01011a6e6d28da9018e0e746d185d50bfb0e5430845cb8f06213439e80768b3715cc2c7459789222f8a121c85f0f6e0bf2063cda9018e093c6d082431ee90da62fd8368848736842fd83cf0c22174c7bb40c79b52031c12143858bea0d5c3a287430f82207c3eb878b071204f430942b78cce1aa2063c24f04a2031a103c4ab0f9d031e6d28c45056e3de46d0804b018e01ac0328d9f19ae194c7b985f506ae3cdc03e82690e8a1d0c6d687c1103e17dc3eb878b0712020430984a51b620ac432685b10d5d031e3298da10096346c10380c71b3d081e0c08f8c818f368468d81810ca60d5c02580070026019c66b8d4d03ba01e439f8741018e213c42387cb0eea0e1409481bf06a2081a254c5d100fd0e162cb869a828717b421b8f0a818f33dc074806719ae17f46d083570096005400b873f0e8a1cf442787c1109a1f2c394874d0fae1d447a08db109520f6c6d180c7094a172c237836b020e0a3c2ca85bd0b8e36bc7858dab0cce10dc78785ba818f1cf442687510e8a1f043eb873f109e1ca41ab838902860e142cd80c7000912a667b80e900ce335c2fe804b10ea3e24002866704661abc49e84a5018a050a15bcda500963df4035806502ae05546cf8da1188a335c15b8da7095236c42fc81750d5e16c400087450f821f5c78684371ea10ade2fa821102ea194c79b807d04d21d143a18dad0f82207c15b85f70fae1e2c6d88f6b1f1716c432647cf86ae1f3a7becf7d1b49172e67b8f8b1b5e172c23c836a9f17174c333868f0d121abc13b832d05493df668d8c451b42012c7c58f7c9f1b01f477f84a29f1717d478047cf8bea1f3c251c2b50c250f4e1af85fb07a60e3a24fc49f0a4a128a254c05f09513e2667b8da11b5e0aac14789488487090c62282511b513e162ba858e9eff0d741be47cf8f9e0e227bdc55703a53d6e2d0864c9eaf21343a84f55856a08c235ec35d00821af22cbc4910926165c6d14ef189920b0c0b644a989521f3c040c211010132ae2fd835f079e3cea3e7cf5b0fa91af6210837a883f107c209853686d317547ab42439b52090c1b442b780a20adc1188783109a1cf4000807b033232aa2cbc5cb1b5d13367798000848713341218f550d7a369a266c59504863d546d385970f9e367c02884cd0e7e1d0c427881f0f961e2c11882b1049e3dfc6d084cf1e02346a3e7cf851ef6090e2ca8da500a63bc46d28f890f9e36c4029865300f61d0c40f878b0486367c30982b71f15090e6d882430d7e36827c4cda51f123e2e1278da09f133dd402985bd0ca601ec3a287430f82207c3eb878b0482367c7b586671b5e172c4248da29de317f42fc8d9f1b621f3c3298ef09f0f10a47c0c52f0b1d3de67ba8da09edf125c14f868e8d6333dc0c38d4c86d336a435883689e1f185c6d646b19eaa369c35886bc8da7084402880818be63c3a03fc6170c6d000603f800101011ac67aa8da70bf60d7c7c38d9f00a2133439f884f0f961b4c6d086b11f013d5e1e386109e870d54015836a9dd7185c3264eb7833a3ada3c6c5f70c990da66d4878d06d12f8e1ae8f568f1b36942e88be31b42090c6cf878d004600ac0138f430ca6368c67b8da706ba10841bf84971edd1e362fa821100a61e34117835700f63bd439f87450e7a213c3e0884d10561f5c7758db10bf23dac2d886630b3a191c7a8c64d1b591e3602983570f1a1e0c3e0884d0fae1cf41c4807f00f613a4655c6531b4d2f8e02986d31b4e194c03d87450e861cf43e0881f109a1f5c3c582411b3e17d47758db10bf23de47b545f19ea218ca1b4cda91b5617c47aa8da71f0e367c0288f7b1b42133439f884f0f963e2475183c71b460d54015836b06d211d423b86b108de100c6d78cf71b6232ac14f82bd007a346c0ce8e6e8d630d5435844cd8bf60d7c5f28be300fe01ec0c1818f004600ac7a18d1b19ee368c1e385d506fa0dec1c88467092a104c26685369f130144108873f0e86213c40f87cb0f1608c42cc85f31b623a8c1e38da30d6300ac1b5847508ee1ac46d7829f19ed3e1e7bd8f858486368235ec6bd1b613e0e3af876a9eff17ec1af83910d5e0f1c3338da31efe36ba7c0cda3078e0e3a77bcef70f95073e0e7812e9eff00ac23a46b180560dac23a846f1b5e174c3584f7b9eaa3dd63698da69eab17ec1af83cf071d17c66d58da91b4a3d540298da90ca601ec3a1881f0f1617c415886131b3e3dc61208da89eaf01147ba4613842217d411845f180a6194c03d87450f821f5c1ab85f11a363d047ab8db08be31cf442685f11b4206847ab86131ee13d5e1208f571b3d17c67bd8db10be23bac7bec2411b3d3dee2fc84c90d5e) (ReplayFast.packedGroup 6 0x38d2778c6d11bb53b867a486cd1c853b7636a8dda9db31b2c7214ed5872a0f141e48dff1c5a19646d04ed18bd608ba215c7af0581109e21385270855397e2f483a11e161f4c77287fb1062397a11bc603046d172e07885cb1e2936966d28852828303a40bd81408c7f017431f40998c360262764c0f11d753b1e13b82a49d8b125c1bf46338b5218ca761c61f0133026410b47f987fa3b8222ac82b0ff2115275cc34b06253ade18181d69d5b180474a4ea9869a15ec7264ea78cbe3682429c03110a53a4e09e83889ce312447bf4e5f88ae182c1fb8e5e9cc307744974e5f8b7a0dea72ac5f9056d36c67b083889b5f14d42124dad8ee614826d5c57503d536a624b8e5483e315ec0f84da787fe3b9a6d2ce7f1b41368e2f48f0a9b43170c30549378c0209fa42fc65904d22a42429c3ff1dc1213e2ed837a909b0bfc167484b81660082424c5751c99211e2a8832b03ad210e2a881d2905f257449b81f5125520b6496820312bd209e303827e903f17ec13f40c5818a1caa07bce6d01ed20760db8e60870f17b41c3420780be081a35ec35d0d79128e02f84a29037083c7614171832605c240cc6e11db91fd62ea8848839306c40e441e1836607820f2c1b303c91bb636c86ec843f083c10f41cb8362072a0e6c1b1039907160d881c4838f06c40e347c985b6397a0f3c1b303cd078e0d981e2845b0844116438986ae0e22117c211045d1be636d86f88ee71f243b947678f921d9a3adc7c90eb51ee641387b88fd3209c3fa47c1904e1fa2397c7c10e5d1d163e087448e5b207c39647d5903e1f523f3c8430fcd1f7e42187de81df212c07747dd90961f723a5c8530e951c9642987248fc7214c3f147bb90be1eea3d6c85f0f591fee42387fa8eeb211c3ba4747909e1d1a002c84d00091676417859c902f20b42ce4521903a148240ac8170a41204e40c85208f77204c29047b9903614823a5c8150a410bf63dd82fc8e4b1ee417e40ef8e9603ba002c72500091cb639680048e5f1cbc0024d9f8b6218d26a6c5f500be346e2188f0a99ef06dc7bd4cd78c023cca0a1c059028532ae2a88f10988b13dc796461380be184a5f2c35f1e5d20f61098f1a843b172410e483986c63bf2415c05f1e190c1e2b983068fff0d8476346f38dc21bca3e5c56f1da11ef61ae8ec88f6f01b4753478184263ae2380c35d1d89095e036878081f306ec07c4217842e095a37dc6e30df51bfe37186fe8de31b8c38043f586c20fd20e8c1b703a1074e0db81d283b306dc0ec4225842608921bcc35d06f10dfe1ae837e8ddf1b8437843918dc21bba13fc35f0721086610c827e88db0d8c23641eb837207aa0f8c1b903e107a60dc81e88deb1b8437a437b86ba0dea1bbc35d06ed17ce30285f28ea70d2c76a474d8dc63b623a1c35d1d591af620d837a8d6b119c2684667829200822e5c0d100410a5e14b8312857b148417e82bd10350e36031838b8c023a721bec5db0d790af641387bc846303c476d8021017a156c1f9842881033c0c1268080828b3d6430540b78ab602da040cc45010208c41ca83b507520ef46d18da51b4e0d740a2804b00a2013c6cf8d1b0c0e3cea0a2cc45010208c41da8da306ba0ef46d383a91b4a0e540a28491008a0df42cf85df1b5e0e2c26286b4828b31140408231076a368c1de8da7075236941ca8145098e0d746d44145988a33dc0138667010208c41de8da7075236941ca8d1b01d205e41c684a5098a36c415e81450ea620f43c48f351e9a367a1c6c081188a08c41de8da7075236941da8da3072a1d0c6d8838d00de367c2e58f44871b02046228231075236941ca83b51b460d741c6474386ba1b063028f248ccf36846228231072a02041da8da3075236941de86671b4d1ac642987fe8ccf0d7404086cd0d8236bc6d88f65098a18141c846639ce20d4a118c2311de2369a31fc3571b5512560368e9281ef19a429b80f708d90e1624a8f18857b0af431f4231810208c46a6838484633114781823100a218fe11e8d9e846302047ae8231070a18fc68d806d1e06311416186670d6108c61c2863f1a3601b47818c4501021cfc3a18be5109e207c6cf87cb0f1608442f5823105623adc67b80270f6e01b475b8cf7010218142f98ea9078a36bc6d185c108f20dae1aa836a8c7f311431f8f470d6118fe1c2835f01021cfc3a28743109e1f0440f882b10721e2c5f28d9f042217ac7a2822f1e6a36c415886051d521abc6d786630b82182c3a68dad04d218fc66b8f5300d20d54655839097cb08f478147cf8cae182a358c0011889194e1088230899b08442f58f54870b02041c284cd09923d72266cd1b188a36941c284a51e8e02042f48357188a014c2668388870b1edc781838505861d34781865305861ab42bd834d17ca1c02333ceb70d610e1e108814304d23db21c2cda51e0608f46cf8d1b188a3d1c68d83851e063114029808100fa00ac01387cf1b450e161088c4500a602042f483570e8a1d0c1c287c1103e1f5c41c878b07120e1c79a822f056204fc3a68f030d5a02042f48be51b5a191430585bd0b82170c6d78da30cce123c3478ed905ea24e23a6c0810bfe1d32787c5ff1dd53c0e04086d11b413bc636780809b5712ac1c44da980da0e32405c4b10a42202c42588169a9b13147ae4cab878a368a5f1c09b0a6d1ad635a8db090eb))) (q (q (ReplayFast.packedGroup 6 0x38ec36a82451bb520d62458e410e9e38ec2f3860b1b4216f42e08dff1c860f542478459808e3dfa0a1c73d1dca19440318c8d009e122c06d8cc51c82037c66e81431dfe386c6dd845907923a623fdc95100f91e0e01285e70cb21af63c1807a892b1d3c71d85c500c63234027848b01b633140128e410bce125403d448b8e9e38ec35e8d490ff636cc2e2848a8ff7018c64686bd1a92013c06d8cc5072a1d3c71d83bb1c5a0ea470d83bd1c6a0ed46ff8025180a30042f18743008e103420b8f7f08ae1244686817900ee3a8439e865108b11af63a78e3b00c632341dd8e2d0752386c1de87b71c69122e06d8cc500c63234012804f091612ee4a880768917018c646874f1c760ed46ff83bd1c6a0ea470d83bb1c5a0e5406d8cc5004a3014600873f0e7a3aac328821f08b212ec2458457081a3a742cf85a91e11122e20b848b06ee1ef42ef8d0d0522390a22cc74f1c763904037806908b112ee0318c8d0e9e38ec1d48e1b072a3a8222ccdbb0d7a337222bc4c1097614da06dc74f1c76018c64680db072a0eec1d483bd076a38b470d8e351bfe010420d84590e860de42de859f0bbe36cc237849104ae390c0148d0d1a920a440bc80e9020f041c10f40db80c6323406d804d1e59036e06d874f1c761fec6d985c508ae39042f38063191a125403e40db8e9e38ec3fd8db30b8a39042f380db106a125616a88370f9d036e06d8e1b00c6323402780511a9236ec6cc81951c6a131c24a483588ae20a6031807b19191fee22b8063191a036466e804d00f6036466e8063191a01343a78e3b1c821cf432882391b761af61348ed0892f066400044579c821d3c71d80db1c36018c646802b1bfe00a46d985e308b238b432c80271a1a008c2f384971c86170422b860b086620dc66e82d5012e01a40008d991d6a05f4781445987861af222bc74f1c76008c0318c8d005236cc0158dff004e343424b8e430b82036c70d8e410bce196430588350ff6115c22c83f70e860f144148e34892f178c151822481b739043a78e3b0bce018c646838100a6036c7858ef50fa6008c014802b004e1fec6d98dff1a1a125c2f18e2d0cb2051422b8e5f0b820fdc1f58e4309260dfa06dc437085e337406d8e2c9edb1b2c71a485f89221ef224bc74f1c76018c64680290056009c6d98dff1a1a178c20d86bd06fe0f5424b885e828b179c32c842f02893dae2ea83d70d793d7e0228da88d7b010435e48138fce204a7a9ceb11bfd3c960318c8d07720ebc7928e349e0703c46a4424b80c63234014824b1b6539fe0378eb08f0f0a347af474f9c82018c6468f410e9e3314012824f0482376c6dd85ef1cfe0e547818cdd012a09a411787870f161d2416a80cf00ee10dc0c08e1b1a923d160368ea29e070e540318c8d1e8a386c034881f0796129471683af077237fc71a85970d363c0c6864f4580c632341d18f529cff39041208dbb00c632343a78cc51e823d147168eff1cfd3d662e78ee6879717ec1e54eff8bde009477f4f459c8209046dd85ef049236cc0318c8d0e9e33140128f591e263bb47a24f5f8b9a087a7aec78900f93d661ca8063191a1d3c66280251e82390403d873f1d0e369c7ac8dfe9b4f173c6d34f59878e386c7aac5ed1dd93d4e06f8e2c9ddb00947764f5184ee0b427a4c7cd0e8a01ea7a3c02500ed3d1670d8cdd0bf62f927a0c063191a01443bec2411b75041e3be81068e9f038c3a74f3b8bde08ba797ce350f1306546cc40c780c63234063839d008237fa3a7ce4100c632347168249049e09046d98ddb1b7600a42f78f2f072a0ebc1d183b91bfe386c71a80410baa165c7bf869b1a1a11bc6a4818d01d20a2c49b81070e9e1e22797ce41048236ec0318c8d049236cc0148f2e9e6f018c6468f3183263662797cf131e5b036466e4f138bde014477fc26900f63bfc1174f0d8bda3bb62178ef49dc30ecc71a43cb87962f9276ec063191a0e8c1ce8e2d1db33c846ff4e7f81be3372063c063191a0e541d1839d018d25460be8d98828b051478549499dce39fc3054035806a0a2c10f493780b60ad43294929900220520a6c14d01f1217e76c8e34905315fc6cc47798a5a162a398c0370b9e11dc14587cd0e62087a23bc47706d5015602a8d988463106c71640c79c5a37fc2ea86bc80c73c4c0318edd1c69018e06380dd19ba018c1ee83d107c20f8c6ff8e1b1c5a38ec6a687d11d0e214c0708cc48347087c6d9406380c609346ed406380c634346cc80e1198a07040638189048e02346d98929051607441958948818f3c341ca81a31c6a0edc1cf8e3b018e386a0d1c251049a38ec6ed83ad1dc237fa031c0dd19ba00e476e8e3503461de470d835f00c60f4407280e104a208fc12682471c5a331471d8dbb1bb636cc02b85c5005e217c1d68dff1b5212447218eed06f20a342d38231043e20a46a4485f8ef2386c0318edd1c6a0f441268ddb047e36ec1288e3b1b32039471680dd19ba217c7208937098e35240bf89508ef31de47894f258b2e37fa3bcc5f501ba33740728e2d08620384662805904a209341238e3b1bb636cc1d085c5005e1de278dceab05be087a78cc2411c753c4e11f8dba9e1b03947164edd84a2093476e8e3a87a7018c1e94951826608fc126808d012236ec1698ddb056a2542781c38f1a9120a641484cc8efb1d3c3be4efd8d9e) (ReplayFast.packedGroup 6 0x376c0578063191a337402680031bfe00ac03d873d1eae19443038dbb1a92128c15a8f01099a386c2f28e3b028e376c3038dbb1a920ad40318c8d03020f3c66e8d9903d239821e7cddb00c6323466e86071b76012c1e78d99032610d422a8d49056a0774497834d0c9d11561e7843502d20d34327804a886b012c1a5864e879f376c0578063191a337402680031bfe00ac03d873d1eae19443038dbb086a352425182b51e02133470d85e51c76051e6cc817503ba06b40a383cf094a3cca21ac1751bb602bc0318c8d19ba01340018dff005601ec3a087750e7e3a1c02a80f1033e366471a84751c8609d40768ee10b020e141a8820c87bf16c4347438580aa06fc1c2812e82d3015407880af00c6323466e804d000637fc015807b0e7a3b943038dbb02d205b403684a51c3617d41c440ed84ea02bc0318c8d19ba01340018dff005601ec39f8eab00aa0a04076438580c632340018dff005602bc66e804d00f61cfc7438ee71d560154021803d1b663314056897885fb39f431d4275800637fc2e785c31b66092471d423185fa03bc39540ed843e0a8c6d940af8096018c64680031bfe0ed471d85f7073a386c1ca8f33094a0ecc71a869b1a92181c6dd8cdd009a02bc39e8f571b3205f40ee8147056a03261278dda815f000c6ff8063191a0e7470d83b31c6a0ed471d869b1a9200ac66e804d0975000e02a86071b76018c6468cdd009a2ffc60180af198a032471a8597092238ec0018db30052033403d8395077608c43de40cd8b8a00a42f5804d0e7e1cf475586511036087c768865304e60c7c132826704861e3c13140038c0e36ec02a8045019238d42cb8e3b0bd612440578cc500c6323466e804d0bc63ad47388f7f07ee106c70d83951c5a353421887d30fae3bd422a87490e8a000c066800103f63662064c0af198a01540768e3b1ed638b479280c881db018c64683bd019303240318c8d0f120002064c0c90e7a3b940578cc500aa01143038dbb19ba3dac7168f251a9a386c1e38da90d8e390a057c055008a02bc71d80ed1b52390c7b68055008a03b402584911efe05062cf8f5a81db181c6dd8063191a33741ca88350e7a3b940768e3507aa0f147168d4d1c3504262d58f8a81db02bc064c6cf1c7502be66e8063191a009402a86071b76165c71a80c91c3617d41d380af07ae38b4058c4311de902be02a85971c6a018c64680c91c360e9c3038dbb0bea0d5c2ea8cdd012a009402280fb042201345ff8c0306f60fdc41a873f0e7a1d1c39586511dca02c4057822f0c2618fc1c4832504ca099c13a84a701de0bf2064c5d500aa165c02585f7008a0f1c7bf8489019214bc7518f3300da1352064c0550baa01141e38f7f009617dc6028c01070a3ccc2bb864e80ab181c6dd8063191a33740268d0d004e01546ed818d00ee1cfc0628e871a9203242ca85f50bd6386c71d806d0d3638d47a98027076611da064ccdd00c6323402686071b76343401380551bb6063403b80c51a921cf4772873f1d5e03b471d80c91bfe042471683af1a9a386c34d8140851f09246d94109809617dc0318c8d031a009c0718d99198a07040848e430ba617f430883df0283092471a87311b65042623c828f021103266868063191a009c66e80551bb601340c6807701da38ec1248db30baa012c2fb873d1dca032468d40ed80aa3bc2062c73d1eae194439f8211126e0ad40748599045a03140a040c98e7e3aac0318c8d004e012c1458edf043e38ec2e785f71db10156686824f1c763bf426c824f1c76181c6dd85eb00c6323416c8027042233740268f0300f61cf416a86511eae20dc768865304ce032470d80551c5a03b42e28e5e81db197c30540eb8bc61162064c027009a01ec39e8ee50e7e0d5c77a8389086a032439580e901da03ac1608e81096901560258063191a18041e482571e66352425280e902f20152781c063191a009c026804b072a0eec1d48e2d1c36180412b8f331a921294074817900ee1cf47ab80549dff0b5403d4eed9df2087a2fec5d30bf93b860318c8d005611bc2498ee106d5346e716861100c632340268395078e346c70d41cf807a073a76ac04106f139c61e28e709d6b178c023837e9d33026c3ff4e418bd20ea401485c50d79254630f82168c0f181c78c47cf805201ea3a7c02b00f9181e11e8ef08917012c74a87530c9d050e02586d51c6a193424980db8b621684347404b8096050c6a4848b01b63314720874f1c76179c0318c8d106e0b5441a8cdd00ca181c0318c8d01b63314245883705aa1252025ce4109161d3c71d804b1b6617142f387ce906b00943fdc04d00f51966078829b0259012e720874f1c76195c4a88e3500960b5441b848b01b63314720874f1c76179c0318c8d1b42182c41a8dff0b7a170471680471c863bb42478e1b1daa3dfa025c1431a92122c06d8cc51c821d3c71d85e700c632343fd804b0c0f01440298dbb0002386c3038e2d0cb236946ff8f2f098e0f1441346078c0e018c64682571e5d1fee2458063191a036c6628495804a01ea0a1c48b00c6323406d8cc5004a013c3fd84951b66018c646804f0916036c6628e410e9e38ec2f3873f05aa3a1c41b81431c5a3bb43c188531c3616f42e08dff1c86011c74c8ddb0daa38d476a848f1efd3a6624a8e5f848a36ca0a1c4951b66050c71a89518e9e)) (q (ReplayFast.packedGroup 6 0x117c2c84e138e2a1c745b54207868619142b783ef0196081a6ffc0cb038709bc0e1843c90b70c94118867b0ece216c6a44ddb9d120f7e2ec83df0c6d19ae335846c8efb032c3be4dbb9b5a09ba6d9c1e71b5b1dc43cf4da99a9239d40e642098a9608223cac7950e6e073240bc81713f5366612a82629a9318a42a386ec9a3f0cbc7444d1b865e0752686c3ef0811337604682f5035d331623284dd096932362b8858e9893176403f4c258b1e16442b88c238926143a40bc71f14191cb63968816980b117c0644c0389ba11fc49b87fc9803181c5904bff8a0a2c6c27f8b1d08ca15ac0d989378f7624ce1f78b18925f117c2a6858a90cb10a421288638bb63dfa41ac7b910b120a634c87c88fef1ce440247d78a9e1bba3e9c3ef08091e862a5854f163619cc59147898d8e2c823bec33f0ad604fc34c81e705821dd63d8876c8e9321443f6843c8e8f15cc10947418e0a2c8a398cb210e531c5459146e58ae6162a07cc46901f11b1e2c685730c0f1c2c59245fd8ae616322f2c7671009166638f89bc8aff15bc06581e6899b119c26944bb8ae213fc2c644ad87de10f2253c11f0551125e729843c89171b9424581ff03ea24ca245c95703e627ea244c5751cb111de3028f3288eb1c3c3858b2088e3032c2b786db0c9610f43f787f70e6a1d2c3b9886303ce12b437c44598cd21a3a22ac56f027e0e0c74f81e6870b0e1421c4207840e10f221ac0ff039110b62d48610879f39ec14a43858fe61be2092c1251c890bf631489d2856b1ee4432428f900211ea13ac3831c39099e2728e1284b7121c29b424b870612e211bc13d058108262b8820884630c7c2a080ad020a0732116c5050427152c2c6420b819a0732104c4f70b19081e72981e683871e843fb4143881203363f3876281930fd429b40c790ae1f9c20440638aa2075a02ec06d1d41012e025806300be017461140638096312402d8c248097013c02880531a3d009602883a70bea01f4779838880033be400040038096000c0a180cd00aa386c01285f50ef9009603180c7004a012c00180cd00aa386c0e18143018618f45ff8c0301921cfc39e8eab0ca225e410f831f0482093c06c8dbb1bb63314309822f0506096415980ec80c7018c68680c7019a173c2e68dff1ebe390a064c207004a0822031c1430192081c0638025009603340e1814300c63234145818d00fa1cfc755821f0b7a17dc30842078096000c06680551c36050c2fb8edc818f0a3c0a140258096000c06680551c36050c0318c8d004600a40158027004a092c6d98dff1a1a33146ed821304760d742cb8097018e36ec71a82071a92073e0328e4e819b050c10583db1c6a0e540e180cd039e050c10583db1c6a0e540318c8d0496125c6ed420d8bea08ba066c7410eea1cf477286510286082c1eb8e2d07b638d41e38e1b072a070c00180c300c632345ff8c030482093c6dd8ddb0bea128c309882b07120acc2b3842d094e03646628d990afe0b8c066420b8286183c1ca804b0bee018c6468dff0056093c1248ddb1b66173c32685b104161cfc7438eab06d61e1c10f846f1e9e390a105c1c300c6323479b807c841320a40e1cf41028738ec77881431cbd068e4a8831282d31714014873f0e7a3aac328881b043e3b4418f825502d1050e0318c8d1c76070c70d83a900a600a41048cc5028636ec77d81a28287018c64683a90096180c11e8ddb02863cc4000414380c632342e280290e7e3aac10f87871dbe0a0472181431a19082606c80028387000c0e180d91989073e0318f5d1919070e0258601000601a43948063191a00a40e1877f05aa00040e78ddb047a36ec028807a839f000c034804b0c023a540318c8d0332060471a84c71a91070e02580030c0201a439481a31b76000c0258069046e180424541a39c76018c64680291036096412d85c5043e012c00180c30c7a2ffc601805102d23bfc3c541698bd60144768865304e60cf40764147869a15ec37f40ed8e4a1e6413740cd832a082c10681e7038636b2057c5730dfd0156034838a800703b472f8063191a000c6ff802b015e3374026807b0e7e3a1c076805502d2069471a82751dce0dac6cc819d1a9207740ba8eab0c0e36ec5ff8c0312f2051c3a08775019a13ac056820882d303b40578063191a337402680031bfe00ac03d873f1d0e01543038dbb17fe300c0b48e3b0b860dac23781a3025609146d986c5019a390c05282fc834703b40578063191a337402680031bfe00ac03d873f1d560154140829b034505a612780ec828f093c71d40ed815e018c6468cdd009a000c6ff802b00f61cf4328873f1d563a1c1aa805501f6181c6dd821117fe30146008c031bb60f3c07682b105a60b3c13e86530c2608b415a813304e209dc2ca85eb1c360994133836b1c760d7c036846f0d3604b471a81cf008611c46628db3012a087c144823081db0f3c0a380ed02d239340b4804b0af6193a076c055028e376c0ba819f1b3238d415a80af00c6323466e804d000637fc015807b0e821dd439f8e8708ea390c13a836b00aa03c477080ed070a13ac171820c856b01540578063191a337402680031bfe00ac03d873f1d0e067c71a84751c8609d477080ed01e20f3c6ed873d0ca2181c6dd8c051802184c36a8e1b1c760d7c03681cf1d4a039a0e7c03d039e04bc739884a828f) (ReplayFast.packedGroup 6 0x31222ac33f08a91b1e1cd8db08a2b14543634145874205126d2c3ad1b4902de00480b68e93177c3a44e2d8b9a3c926d3c0531dc12d8e1a58e2c886b08045b141b5864210d2017c02f1b4d03be0da80ee9d8b0c945b8420d806e3d6202fc05f041935261938d48824b155c092483d8a9e17f2360c35f0d8100fe2ee803e904f177c762406f80de209a023c04710792dc62a48b709e9f15243318b709e9315d4282858c9e8339140eb809702453cfe2b9834b0dfd1d261bb855b0e913cde05e82fa9d9b3b340f1449782860d3424b4f318ad604e40f1452187de150429044979c9a050a112c55b03ad07962b786ff0df60ccc31e849703c907c61a681f0807f00fc1124db18056170c2f48db100fa1cfc39e8e871dca0dac26e83889b6317a401585c309e213a46d8836a9e5f159c2328933926612ca762c0451d893cb601b85cf06d517c62ec85f09e4b0a4410f4ed98bb63b62790c24505513c6603280d4870f017c1c34f0b806e173c4bc4e4387ae390a01ac035031a3cfc3bf4925840607f44924f0983ee249a781c53306161bc201ac5cf00693c062e18ee69dff0f0c7214efd8c02193277dc0d501cd347e0228d1e9df300f40734ef38c063baa778c5d10c6d3b8e2ff864c820f173414881069d4b177c7524ee1873a3c2a4accefb12f124d649a89ff03e6256249ac1ff03ea24d276fc00701a91e0e1dd85c50f05347e0dd81b71ec52f3e1d18f54895718047754025830612ac01243d98bb600ec1ec8d1e97932f3c5e4478d8c2e1e32752c3d51d4910b62e8842d0c6d0a8e02182a29cbf176c72f4ed987aa1064752c48f06ed39060298e409cbf106403f438980a60e2210ac6170429390e2ed8d1f88320dea000c001043930961e4838a979f2f3c1cd8bd4980717dc7904c019e923b9a3a8c75100f52ffe029807a85731be415c826c90331554196881896e302b40e54b698bb6176424c46e78dce2d9e30e853696c714fc21a47899cfa00f4432416382ba058c01042a385461e225afc67f0d0616ea5adc3490af205940f649658b56167c34743ed87da0f9c2fd8e9482a30d240a881e8926f15e40a981ea926710ec42cc7351019205e2bc815303d91ee61a4816103d11d262ef8f5f1efe02fc0ec448b9bda31d41ce8e048287122c0a1871f1dc5122e40b8143126621643a4848b0aa23b8c3dc87288e93205c0a1848b126621642a881b70e920cac09280631c8a2c6c05280bd162e24dc59186e10d0611d459285730bfa143c74486370c2e186437d84bd0a6d24de4ab84f10a8203ec3378a3d064e35243148855100211fc28d80c70886309242bc46509be11fa063c547018e35223a4ca3d15660c7c33788170286122c49988591dc629fc42b8e7d10862c8c31d87490926164242bc66f0aa2029405e80e3162e189c6cc879310ae35245918c2510c91d26221845f162e2c646a4856f07de032c3228748926707ec0fe895690b32c7c0fc89648287205c0a1847303fa2162432c55d1d49216638f8b6890a30c646cc48358aba1ee619786ee8f43157468f47898bc2089208bc55d022d1b1e28d83f908f911ce58f871d16410bee08c8cf68287205c17d81f5147a0c940a185390a9a153c58b8b230db218a423987a10dda2ffc428447383ea28f40a185390a9a2c5c2a78b230a962c6c2c886290db202b419281b308862c642b783ef08121f843f587e70f761d9c42b81cd08e635220a1c1f50d8e1e240fa8a3d0a920c940d9850509fe2c6c58e84650ad6050c59186d90c5219cc376893710a1050e51e80ad0a920fdc59086270e162c942b98eaf1db2110c5598b1904620fbc0a146c783ea2c5c22f86c716463abc60046c783ea117c72142fb8d8e205c0d985990aa226ac17d8a3d15660c7c5ad8b2316be2d8c58d867b09762c742b58465106a1ee458b8f8110c91ee65918ab3163619ec18f8d490f72216241ac6d908be2c5c58c8d4907de20d23dccb2316361b640d9856b08ca24cc3dc4b638232141404681ae96bf150c2a38b1b1cbe2c5a5adc9ab156615440d9832f1cfa3a940ea80bd01f62c6c58b80e31c9e3abc58e8b250ad61b6c23285410cf2300a4dfc4650f751ce62a8858e85f7205c2cc85511dbe393c38789ab03660d447708a51158a2d9c18c856b16e20cbc75289bf03aa03ec5ad8b630a8219e423284dd08fe1ff44028739052a0bec3dd83ef16bd2dc63878ee10e322dc2770cedf0aa2166a716c6a71c593b7e38f871916da038c73e4edd8d261bfa432c551017a210c08a811910c93b661968e890dde176431b867f0b52185c37886fb06961aba738c695198926ae2a88e628d8f0bd436345998b3226aa08bc1171d491b1e40b86c71ce126fe4df8ed1817a39f2757c54f0b351b1e36381f50a9e3abc2fe8e7a9d5f153c0d285991d4b0cbc7224e7b8e1e1c7c5b746c78a9e1b1c1978e45034a39d62a787888d8f2acc51e854f13562c8473a844308be2c6458b86270a9202b41f784090fd61d9c1188b1b0a0a1b1a73acab3147a153c7278b1d1cea0c7c16c8545020a19e426e846508fe201439c829504e60bcc5714e438b36390a73ac5910a0a2c6a738c7310e3e1cc4730c71916d9397e08c8e51817a074a727c57109fe162a721c705164938ee3258e510df138d612a8627015a098a137c255019609ba716c15905a11d1e28287469c37)))) (q (q (ReplayFast.packedGroup 6 0x170c1da8f42812b014421b80949dcf03c40cf816e9177100c773474f876a1d3a45bc8bb0d2a22da417c925105e26064c081f903e626d24c0ca0503fe260280ec4c700b936be2cf86a8894336bc25041e186720c5c139835303c21f0a7e5c1010bc23efa783c0cb1f95033e09b8ed305ba3f4204ac09504d2033a393c5f51e0d17b62f68726a0370a4467c462d8c2a18b27f1c0131fc5392e2a584f71c953e0e0da8f831e61129e13b82f1094d40666c28d79202f17ec79950158c621a0437a50138d2a12e27e3c56b1f8d3d5e08f8f568d8f014c36340b7836e02da4c5c1f913153f6619f8fd89f1f043c7c74f498a963d22716c0331c5910d61908434a02300a40404471868e11c22e5c0650b95403e1a08a7684ff131c13f500d86760cdc19a8a7ca0170a9c7af82a483970c940e550098022001c060414d821a0532803c5df06fd262e19c8f3084ff01b413f44218842262a7c8cf6d18ba3e4463e5005864a0722801c32d0de940061848e4c9fff0c2417f82a69ffb100c6504ffb8aba1bd2792c1b91e493fe67be8e449fef0c6c0e54f6d9eda37d41ce8e0e9feb3db462e8f91873631aa7b6c3a9076a377a0a6c46b02993d3e3a183770f7a177c15545d78ba6175c153427984f20de24d2c10103350c4634b89a484f70c947a742798656048402081d0844309e4188827b1f51012611080488d0f02ec01042cd84ee0d2c166414d84f20532246c687054d096e246825a8be73d541a685f303d93c267c88dcc98e7380c70f83a918e524c66a5825d1ac524964928f09124a24c41008976924b08144924f0983f63c222edc5db06ed262e2ed8f6c863b0c6c18c831d131525a627989689fe71da40f1496989c213ac4b44eb98dc609dc75c4ff190ba3b4a7f7c5ab0b3e1a22112c0bd04493d8e27984eb12b50c9e0088f62818f18a419380c69fdb16dc2d686ae825f004c003812e83c30d0c0d981e09fb315ac09f81e69fab16dc2d2868e84330d3410c4285815a189c1424fbb906a31243d047ad8aaa3b3c37747a98cf21ea2132c4e902723f4479841e190ba1eb412181e104ca0afa7d0c1b70aba3e624e4c33f1f41233e38f88ce806b00ac01a40f581ea0c4a0d1c01904fa068a163c34d036e1b8c1978e731f7503d616380f48cdb196c63b421983721b8c7398fd481eb03d433682188eeb0cfc3ba40bf8ab6045405f46ed86823f620e9c0ff139102fe05f81d2879f0f3c3764feb88ca0d9c23d4fa18eda1ec47d044098a8210227f4c255063e1c927d0c27305ba3e82376c3230dd93f9628c8ed29eef1e9414a428790ca1e2409642618f221c9414382608f530c847f28fe685830b7416044138aa614dc20984a08f4713a47bb4737864206c43d187a904861cdc28b81b48f4f1e9c0da4f4b8d4e3d2a556cfe9155a2aea7f4c2e905be2bb27d9c6971f653f662b48fd89393040c4e44fe5820a3f927cec12b0202339a76bc95d0e3e25ba33bc6f71f7919c61a58f9c8b3b19c433b859c96e3041433c8294955b0b8c556479385d20d4a142cd990f262dc212fc28504bd17862f087608a6b1d340a38e471dc5126e24d85351dad3f9e1908545020a07226d8c33f1b611a2e2cf868a8eeb04fc2b582c10eea078a7f2c7a705292e7634b869917393c8618c8260855b3c84156416182c207c27f1c00702513e4e1108f929fc30cb434285550de93e8e3b3881092a73f844a98fa29fc3254c5764fdf866a0d4a7eec5d70ba60aaa7edc5b10b521aba24dc36d09353f6634e86f89faf119c27c855306da126231ac5a90c693d760b0815b00413ace7ca8f5c92a3154c759409d813a25427ddc55d036e1e847dd86170e993f562ac86f30c5e3eea11bc699046d3f4e235853684db089c1364fd18eda17863ac819a85530a942f082a89ebb3d745a84f2584ee3c927e5c2551f953ed607d88649c7715ac26f8fb48e5b1d4c5cc422b8ada38ea114c22b04521cb228dc43d0a3612d27decf971f793f362a28fcc9f9f0ff41064fcd820213c42414fcb8c8a36ea7e4c6210de53f1e34c846509ba04fc25a4fc58266066a7cbc70f1f2d3eae2fb8faa8813102428d847e9f871a64766c4650ad63b327dfc5451f7d3f062a2831b1f7f04040e44fbd969e1c2c5a94fbb8dc2051c3a6857b0bfe3e627dcc10110ad3ede007801f02513ed62328ecc9f671a545854fb1873631a27d7c27705993eb60f680651c993eae2fc87029f5311b429b4d8d9b1a363c32a8d8a9f4f1eb43ae4fa588da1b9a030c06102dd3e8e172895c9ccf137c7334fa1826e0b027cfc27901e20a927cec6a70e053e6e33181c49f2b1c647ca4f999cda04c27abc6851ead3e5e38f8ba49f2b1c7c5d14f9382360a927c8c4031b79199e0a786669f1f052407c4f8d8c8a2cd2428c8510f271e4c3b14f8b8af639627c4c7970eb93df608881210041254e17682e312a53dee3e18f7990ba1f2c5c44f77827a066a7bac1ed0b2605ba487c90f122616ea6ddc7cb068636ea7a9c6a51ea53dce1f883f3042d3dc62d1859f0d5d3dbe72483529edb01041bf4f63803205ba7aec715169d1d6e3ad88109eb7027410b4f59828e3b8c3a64f5786da141c24f4f558af60d343814f538d4216ea7a0c5571e813c961a483129dc31dcc2904125865604926d8c13f0ad6078a211c535084509b631e826c818b0cac722405b80b6) (q (ReplayFast.packedGroup 6 0x14c244ac0691d41223630b86010b7522260268f469107153422f858e90f715947f98584839f186404d83f4801f003c0e74879801e3fe23d6c00f0f5921ce0078f7c90d3003c7ae4667801e199a425c00f1ea51f3e0078f40842b003c10a4163801e058a3c5c00f1d2d1e060078b5e8247003c09145cb801e172a35cc00f1d9d04c600781308b77003c2dd4021801e0082354c3af1f9d1a1e027818100ed17b61ab85ec8ca717ac02880290d0e194c35482e500f91aa62e28f1b0e7d1a1e02885c500521e143c58eab05aa087c175807c8b6f01440b484988b6712440cf8ec88b5b124475d45a580760de2294c029009e01f225fc4bf0a5228ac3118a2c8a5318a43128aca897f2b34517862715b900be0178ef70929126602887ce87cb3fa43e243e38bd2368a1d5c0f30b260bfc72243638372154465584bf03d90d8623384f709310d7e08081c686bb0ca40568da8816b003c05a868682d7003c05c884a806b002c79c401f9b9a1ae4715400f97a2003c47b8035003e05ac38f891e82d71c3c01a40d785e23d42007c3e5001e13fc81b80d6806b003c81b816b117e0eac44688cf09fe035c01a88e0847720043f2416b801e2234467850907c9035e2b98cd2806b1c2c46a401fa06e3c0c6c340178ae61bea007c00f002e22fc38f88e4802f223446783e50b5a003c2d2861106be0d7400b8bcd20562f242c485871cd9005e44688cf07ca003c00f836310d2226c2c38016803f236c474401787ca153c1b1858f10d215c44328c231069003e0b58bd1206e0f9400788f711b6248c3a688831129003e0b5801717a20f941f18461206e13f428185ad06c216dc1ae83631d5e1aa447a823b0b66035c2948e91001e364c35d8d9a801f007c007812911ea0d7c1ae803510e621e421783ff1ad516ce6c286bb1b1114a681b835f11da329c2178c9e847716cc2d288891be905ae5e884610b6616942948bb1036e15444448e6d0c6e1e846524017802e2f4201ac8d511c21904462401788c2337c1af835d07d22ebc2d9801711123bc43d040178a9e16b42db83e509fa3abc354801f002e0d8c0b5835f06ba0fa42818395001e04a45d880350dde3f543c088b705a609dc11d82a48f0340dc1af8d831b36310c6c48d6919ea10bc0c6887a806b16b42db86a90b4a0d7c007835d06020bfc3c082d1116e360c6bb8c431aa235a467a80530069337e81b83e509fa329447b8cd38de21bec1a58fec97632ec44344ca58ae623da650c34b0de12ec681b874d06c623da5d7c35f06ba22344678461049e0fa2219cd571b3609a466a4431864a3efa06bc0d7206e10cc217843119a524161d083bb18b110ce81b835f1af2333c2198d8091fb038c2c748ef869207b228ac465020214543dd48ed87ca32842c48587175e2ec2451cf6f131522761ff83fd194922261b0835d1a1921e600f801702d62274476887919be23ba441c8a31246007c00b85090a0613f47db888311fa05ac482810119bd21ae41a849310c921a6434886b1111361e2a7902297a3223446748db8e2a1c7c46d490b9ada3ff46c348b7916e1a5c34c890a979b0d7c1ae8bd7179a0e6c5e84285864a0a12686c55b1a1940de2d985ad0c992236390888c886b14fc21a502ba0560d7c1ae8d6d1af20e6c6c250358752316a819c383087110d610084349d0b1da43e544358b0a3a1421a47698ed21612818c3431f0540be07f819a9cd3151433c8e689dc33f9c728c5e508fd33a61b38ce89b7709540658dba9a1b02f4212491388923432467c8cf1225387e2b781b308ca3b844c54df58c6e1e820ecc32f03b137ae1a688169233156c728477584e60b7c34c877491371b840db855d1cd921ae434889b03fe21aa476c8ed020221e244bc7ed0eb9223638e88d490e71c3c44b486990d221cc0f9888c90d307e40fa88688e3714cc2c643e587ca16b42d2835f06ba246430843638a9e1b841b083630e3537262e381428dcb153c3724923836e1544811491988c202441f348f7924623dc48c49238e1623dc49148e991aa1c6448c471b8372387a1f2c35f06ba1c6c23083e48e370eac47288bf0e3620f438888e891cf19343a6471b8756239445f871b11cd23de38a8705123d0eae6fa8dc906be23dc6f5839907620eac70248f784a223da814c5751feb15442c64deb86be0d746f58de1076e37726f5c3a5073e37b26e4c8f704a20d746e48deb11ed387e2ba85369beb039447b4dc986be23dc6fa824d1b9137d61af88f704a21b447074deb81ca37d46f5839b1c3d37d61d083971be923de1ae835f11ee3db41ca90289edb3db41d383bd0766378262ec399074a317a47bc35d06be0e542d685a511ee3fd43088c7c91ef16942d6839506be31741cc88f698bb16942d6839506ba31741af8c59074a184462f502d876231b247bc3b10c2231b247ac8f511ee1c444624cdf8272337a815c35f06ba40ac6b583a11ae140ae1cb83ad1af940a62d685a50c213ec61da8fb0a04f1d84400847ca04b10046b94bb1976239b2811c6e30ae639b2810c9c3142207d459645a98b3e16a431b4e938ca23b94749865292b3014c01489589b47171430545c78aea1632253c685094d00c62e380309177152c2c54531806e0daa294c5310a52163a02cc0590862368a018c0311175407e232892910ad18ae30a86550c55196602186589e87) (ReplayFast.packedGroup 6 0x354402d824d1886014424a80271b2a171439f82d51d5620dc260860b02d3197c6c44033848a35440138d9500b60934621805119ea00cc1458bdb17be18ac654869b1b3a177c2478f7f078a0f546c18d89179e02c40b484948c5709146a880271b2a0934621862b0d8a3672315c0271b2a33d4019828b0bbe123c1bf8f7f08360f146c48d830b6f16dc0588cd480b709146a8805b049a310a02dc395004e3654113828b00a20ea41dd8d831b12016c0038041184a32a426087770ca208bc06f843289830a2c67a8e2d043a367476c800280b73bfc001805b04ba115e0718ca880b73bfc00180271b2a33d4019822705162f745f0881b0eee1dec328883b045e115c6cd84330c56016c1fb859f06f5115e300864d1e66168426084568d37009c2cac6c51b290f8e2f5837d847a355a145cd91004e01e63678d9480cf3d346ab405b87862f92026c6d11ad100b61d483e2804f041c67a806700f200b46c48cd5004e01341278249048235a46a88d570f060a2c03b873f00b63aac68c821f0d3616546c180b1874602c2016cf6b049e32a46b4802d04a2310c3c1824904823544145838e80f301e4083c251188501e66c8806719aa33d4039804d004e063c1278249048235a46a8828b071e36241dc8079020e1cfc6c18eab078e087c2e4837d01cd0e3e6ab8cd5009a3dac65480770e7e1cf47558651043e08742ca8003045e397c2194107809a01e439e8ee51a9a0e3a033c10700ce355c01285ee820f041c2f7c2491aa1041e67a8107071f09046ab410781ba310c0838d83078e207c02a83cb094a366c6c485ef049e35a446e838f0772235c68c4107806603a406f8d8881d3037462183a301b212647868ca90e7e366c755878d043a000a012c0dd188600a42ea800700ca01a468c8d83004a36441ed85971eca3dfc67a8d9d08de05e4074810691bb0374621802900a21e0c03e873d1dca12943938eb11b051e0e0cc818d1b22165c67a45b78b6e036465445b781862f6c5ef80dd188601441dd87830b6d0df61be800291af131c6c847ff8d9e3642208c24d0daa35a204dc09b08221ffa468c865106a124c41e450b865e3fea242c5d30ba20e4222bc37b1efe105c20684850a6d09a629b84570b0e142a0b7c00b000e05ba04ac269012a3cf402f48798aee21e2465c5692025231619f8bae86bf15141af435d8a920d7244fc1051cd1226e1d38c5c8c5716fc3154891875a3ec243cc1591e95196660e889a894f07fc7e043618a960d8220ac32d094d06760ce865880b30e8402c43cd8ab240521c6c409134d073e20a81ce84c30f341c64229863e0982108c21104511e8e7d68f748be71b847cc416980a205a22dcc6e11f41068e0dd81a288e306cc238430f865621e2110c30f044108de17282368b6b0b943d1422b868a08aa2d7c57b0be509e609282788b4f0bd47c945338aee1a7c37f400f9ece003c75441978a66065c38a88d68a67065c468401d88c21424788401b8b9e231200ac4610a121642006c00d11a21c7400a800d11961b842da85a70036153c29985af0ae63abc41e888318b230141fa801c8a67153c2da85a70a660c1444186371d1116be00688dc802b2344006c6e10b6a16bc2d385b90e3e1c84487854f123615cc757883d11ce3164230889f11c60034185834b180a12f4357400d8b5e169c23086110a9e005474e800d11060dec00d85b507ea1b8460e889103ea2f24602801d897a18dc00e839091cf16d42d788e6976b2f0c5da826917b1327e14f82f6803b00742dc858d04b63ea246ec70b11b9246e387871f12351c6e18d8549039114ae295871a98a319140e14c1f8aea07b260dc4fd0b212ebe09f8bae922b13a448f41d989e23f2a0cbc719122906562ae81d883131184346417182e2062c0ca8197183505c60b88c510312307a0b8c171030e33ea62cc5b50b5e193437d4c238d3a0b02602c5b50036161c602491f8ad604e448f4c1d836e1b841978e72922b1c7c48a48918e3e2242160c273058130064258ec097a31a8c5174bcd889212b20bdc17b184e34940c68ce082f705ec60e818119f105ee0bd8179189d2ec662e8c58975f13747e14b5f8022001c5af42678706099a47bc6d90a861d2a384c575110510fe1c1843e88b30cdc53d440988122c3c20ec72115dd102622c89550aa210242c685fd0aea15c44fc816d161a04e447b440995de107457784090e1e2c52204c86b161211644aa8aef08120b1c4fc44598aa22bbc0db89ab0e121c3c38c8b15162615cc73e87a1106a220c0e785d908b11c2657781d50a0a0cbc2fe8b130e122c525afc5750cce034c0f547ab8ba61eaa007c0d1001d1a7e351869f0b7523a627882ed1f9510260fc84090ed623a453d440989b207e43af87e30d623f044d38409083b1c6458944099d5e39f443288350f42110c052841d01f619bc310840915fd2b361b38404945f15dc37d4a2b8aea212400781ec9247153c2c6491f83f20ce47e881e291ef2c5425286ad09d21a546a248f59ca20722476c32d0ddd23a63e58b0491cb15cc2a786ff02621bc22fec5510bf9236e2a288da91c311842c848db820a3b8246ac1391c75233e2b9864e918b00ac1d78051180122fe04b803d001d22de72682ff03ad226e2a78575065e39140318789109207b404b800e826317fc7448617026114c62e785291dee))) (q (q (ReplayFast.packedGroup 6 0x345154283801a23920b5c00d02d502d600680b484d300341874261801a1eb2113c00d10e5067600685b8832f00344344185801a199a0c1c00d109505a600685f282c700343e74145801a058a091c00d0f15041e006878081e70034091407d801a172a03cc00d0d71019e00685ba80430034010405b8aea1ce202cc5511c9d015e34c800080a30cb4347404f86560892026c1f91da500360068196808f227464e4041815a2144762403f921622748124033907214da018c185030230e2013c4fd1e55009616482c5062500060008d77004a365401383ad076a36240728c42804f00946ca804d0002009c6bb8c43005601443a88025000200c402b8d891aee3a9c6ca4031800235dc0138c43005600c46c1805300f600946ca80311b0617a400080271aee310c015873f05aa3a1c41b8f0100fa3682018c031079236440128078804f00046bb80251b2a009c001803f1b12197402080251b2a17ac0194027806200946ca8047048e35440278d9b047e355c07980251b2a17ac01880591b3a1b2c6c883d1004d016630b80011aee00dc0128d950bb2197c0008d77004a36542e1894907ee18da027c0011aee00946ca85e7009e00fc6c480419b4a010201fc031004a00fc6ca404f804a195c6ca40479b1200fe1f087fe8063013c0008d7700b23a1c018805b1b3a00fc6548107004a36540008d77008e310c01580591d0e3c041fb8f4308de17c473e89bd015a293a02dc0250b2900fe0128d9500b6354401f804c80b700046bb80251b2a170c083805b1b06019c305883705aa011c621802b00b23a1c7a1846f1d56087c140896517ca1fec66a4067804a019c6ca404f820e016c6c180251b2a00046bb8047188600ac02c8e871e023d0c2378eab0b8636241ff87f91952000c36786d10d8a36446b48d9d007e354410f828112ca09fc68c804f0d7a019e2f58066807f0a7401f4107808e310c02c80251b2a00046bb802b1d0e3c0403ec3f7004a01f46ca405b804a36540008d77008e310c01580591d0e3c041fb8f4308de17a43638d9100b6368403ec6c50cb6195c6ce80031892366a02dc5e900a620c441b8ee505aa0e243a784a502ea143a028c05106f90166419873f000235dc0238c43005600946ca86d11ad2015c6d0865b0cae000c6cd84ab17fe360a02bc02507c63652023c033008e091c6a84047804a36542f58047106600046bb8da101ca05a2023c0471b0600046bb8037004a36542e18e871d563c04796881b043e0fdc03e88310ca2016400185a900ae3624429804080af089c1308be519aa015c02d4059804a36540008d77006e3a1c3fc805880fb0a0423783f7004a36542f580011aee3684313807c81e700046bb8037004a36542f585c30fa21f547438eab106e3c04796881b043e36841fb846f0c4e0a0403ec67900060f7c6ce4047808e01660728d88808f00046bb80251b2a038406e8ca919aa214c7b08058808303846544025804a041a017c7cd0e8a1262012c0470bde09046ab8051000235dc0158bdb17be173c01280410e7e1cf47438eab0ca23b941068f2d1e16087c3c3854105060a240178d8900fa0f2c6c1805f0c261c9c4158255056603a6232856707de0af203ecd9d0ba600046bb820d07ee1944120805b00fe00c6001803108ad016e6ab8d9b08663cea017c0011aee08341fb82411aae0144015802f0d5232a400184a901b2366c7898cd4808309046ab8051000235dc43a8025800235dc1ca839d1b0617ec72b86c91b3900060008d95004a041a019c23f1aad009e6c1805901ba3352000c025188600041ee84111b2100960128d51006609246ca4025804e00cc6ca85971b2201046c183c71cfe355c7a28d190306016c0128ea280b7009c0198d950082360c73f83c71ebe3674014805b1b120e3c127828d1ad1016e01380331b2a01046c18e7f1aae01441e38f5f1b3a00a42cb8d91077201f439f8eab0f0e011e1278d68808301046ab803304823652020c027006636542cb8d91074e01140208d891ed6390c65480030b9209744ac4041805200cc6ca85f5016203a466a4033806601046ab403380020e5401385eb00b603cc39f873d1d563b94019836d008e0f541e1841b083236446c18ca9000618fc10e8d19033a3542023c05b004e05146a8829b008d05166c480f305aa20dc2f58001072a197c6d140338002009c4138d9d0d96364424883c507aa3ad46c18d8900663542079c001072a03cc24c8d5081e7091402dc001072a009c6b486531aa21b341518d9c808301046c1800100b6366c11e82391ad2354436a8d9107aa3624720865d1de6000a02dc0411b06016c6c886d5047a35a202dc0530002009c24883d51b1205145e785bf19521084001404180020f143ff4001804e3d7c6ce86cd004e3d7c6ce80011aa203ac248828a800335a41be8d69004e3d7c6ce828b049a310c02885eb0532009c0228bdd17c2069424887bd10c6000c02d80410836103420b80f301e232a41348d19043a00046c18e930eed0a660138bdd17c2093462183bd07520eec6c88d831b12069424880410f7a03cc206841704d10a2e3658d9080b7310c02885eb0052009c7af8d9d0b82362432e86bc8083011424885ad0f7a04a414c841b082e075a019c5eb005216da013c0331ad2009c3688d948067009c6ca83e306fa00cc0208ca9048a) (ReplayFast.packedGroup 6 0x77c464828f117a136c1aa835b06ae0f8444c834d1ed2196409988d90a8611f43fe8807096616de2b388c2881b154427381df01f6040c06288ac87c3139c1c281df11920a3c45e84db0ad610341e188d910121ac41f044e783be230c0ef85e711be0e14464828f117a0d6c1ab83590ace234c22685eb10e2139c2db88991ed23aa409980c3126517ae0ef85e711be1d1c46345b7870a077c464856b051e22f427383c3101a1f7c46985b7118517a647788b28bcf077c38588d28b970e140ef828f117a232427286db06b60d5c1ac85690d2a202a21cc5710e710e160ef85cb09ee231c21c88d90a8613641ad83550ce611ec4008855070a23046a488a6870b077c1c2843911b2110c2a687050b36237a21cc38508860f062b8841a870b077c1c288c2861f0c3c7528390870b172c0ef8571087222641e085e716b60f8c45988df070a1a5c0f684c90001179e0ef84391132179c2e543c183be10e444c85cb09fe21c427b88c709b22d6c45983c10bcf15b446f83e39ed213240a343c183be0d541ad835706b20e1442480c308761fbc3f883c10d620f8a1e0c1df051e154432c88d90a860f021c2c35706b20ccc1a688df11561a5c32583848873172c27f81df10e213dc46384d9051e0d541ac81b30ade0f2446c854f087207cc1ee888b0a8239f41e080a50fca101a21cc1df0b96136427f8871051e22f42b888d30ade0d5c1ac85b70fb221743f68ed3087222cc31e86410ce2237a2e9c65b1afd0fc61f880668b97077c2e585d311be20f438a88d88ba7077c46945cb8ae2077c491870511b10db61ad835706d914ce2a685c683bf1c7c0ef85328b8719e41c441df8b72077c38f88f08b833eac30845af9d5201542d745bf88be31122ddc0d101e624622dcc573110516de1aa83570c1211341df44b784b60e42254cf331d42167c003837a83bf1c7c25b81df107a12a22d8c37b06c114ce387891c89a7134c3028be4896f1c3c25b41df8e1e077c25bc71f123912ae3498f3e880b1a4c25841df880a3abc22181de880b1c7c25441df89561c7c4498549080a240c26c835506b60d5c1ac853311723cfc4548693015a101c3f087eb100e1d9c25b84b11fee04cc0ef8f69114114ce38f828f0956224c2a48405120614cc440850511f6121c45085ad83ea2312299c9030d320cd40ba81ff027a0b042878819116112ae2d68505080a136438f8881120614cc25588a08b5b1544202871f07ee0a3c28789ab09520cbc6ed88348b2f1ac43ed440589ee13fc38784d90e3e247425484050b2b153c19781d701c63aba202c40511250f061aa835b06ae1f74400847d01f6040c0c380c5078222ba240c6f7056212022c9c3770bb6177c1c84483925211f2202c881090623ea11dc405047611ea299c56b07863b2c4c545318c120efa243c74d028e17fc3268617090d14a63e08844890f1d3430e85b1069a3da437181470aea06e42a7883d0dce0e442c984c9090e11b224ac30b060a0a0a147c495051d0eae2308c1a851f118414783ab1d5e12a21d5c3ab051e1c3c38c892087570a3c1d584c10e1e2292260c54f08c23e12255c34d0cb212a638c8916892b1c7c14744918cf2236a241c35506b615140809027094d1206356869d0001116e13b82f116c50db61b688090965115e3f3840a851f0eac44c846108ae11841d588990aea0a3c20d88d8851f11841d588990aea1a3446385450362230c2c884d909fa0a3c2b388c888af016c44544338a861374147441b8a9e163a20bc32f050510464098406881b15ac0d9835b06b2137c47b880907850f462a8858a8797153474d43c5811e06aa06bc34b01ad0eae47084d909fa140c28483c507550f262a1828e878b13f426c835506b60f1435883c90ad60f0c408877313160f2c1e883e107c7222c2a2810108f90f862b583c310221dcc4c5835506b606fc41a866f08f615041eec8c11da2222a1e8c4fd0a060f2426c856b078620443b9898b118d0f2e27e8503078a0f2426c856b078620443b9898b079614e41e888ff0a8e23ac22d859b0e0a24021e8c1b306b60d6447b88d8879715ac1e188110ee6262c0d9836d0db223621e4c8c90e3e240a1e2c50309fa13643b58809078a14441e188f90a861514483888f065e232402688b5078e1c3c48443c58a0613f41e2856f0ad623ca1e2c8090ed613640d9835b06b20f0c47c828f120e0f143fe88050f761d9c36d89091192129c026888f116a0cbc1e3c34b05050f1626c835506b611f407d810110ca223a147c35506b60d6436c8673051e20521e1c35b06ae04e425943ab86b60d5c43f887d0ad60eac40484b11f8e1a4c34a886f1e7e221a1d5c1b306b60d6447b8885075615042a288771da2219a1d5c35906b623dc442854f0d620d5423d866f0cf223b4436438f888616421c4c4810a26120a1becba70e422e9c38b870d16b10b060da8fa705810db61ac835b0e950aee17182e505be251a074c54f0de9011e0b58eb7014500fe01f804680bf15d40cb81ec805717d42e7802b0a6214a439f873d1d0e3aac3288ee5041a3c2c10f861300be0e246d38541063e095413982bb01d10c3e20c85da859306dc1d58536858b3b442d487a0857b176430c8066801b0034299400f801a003a159c00d117d0a760068b5e853700346004299801a2232145c00d0d3d04c600681308513)) (q (ReplayFast.packedGroup 6 0x1156190845480bf0d2402f4481894a1202018c17f00610d061a085b68ce31d4475941e185b607821b1c57106c516de09e8c228af307cc818455783e63e0a0cec32f0339116619b833913c9114e19a845882431c84090444f865a041c3774121824207ae0f58b2d088e2cda0f5c44f08a62c9a090c7210af207ac0908a811276277c29e85570ea629dc19f85b68af31c8409086a30af21c34598853d0aca1d2433885848af31e1c351812103d615e420645b789e616da2bcc4f30a7a1d4c1a1856510f6161409b882110ba15e2351c1eb0f5519c6410885d0f962cea2bcc9f30f962b9a2b1c819157907ae39081eb0ea1100e65a84031b8907ae16481eb0f0d155e3868a8e895b1c7454541eb83d61d3a1bec101157107ae2068121028e1d343518eeb09ce07ac38e8b3683d73d8c3a6863d0ea614f42b18585104220943f68759095a030c0f881330e3a26dc5778b4105ca2692090c7210241068e2ab857903d602e445b41218afa068c1be87530241068e0908b5b124a1c5c0fd81a30e1a282a0d1ce7d065e157437081b7069615dc33881a31d323b0c29b8eb908ce0a1a38bc7530e1a258a090c40d0f5207ec10087630afa0df42bc81b90dc60d343a681471d523da47d6809f099203440ae84cb028a14dc38b816b0aae3d8c09086cf0c761caa090c32b0242074238bc71713711ea620681fb04021ea43d5c71d140d1ea6164878b8e3a26da206c71d12bd0b262bc86e10f42157473e8789039e0b2420647878e3a2cb23adc643166d0c7618e875b188101560b286a700a90dbe1b783e8895b158c2564783851a406a3c0c67914351d9e2bb86708d57168c3554191985e30646188191187118ce2cf86328ec71c5c504475b86460c844dc41e587de032c0f247518e421c7438b8b548e9f1c3438e8b568e9313cc4b1474595d22b941b38ae288471494211472f85c62c12269c1530af2134c79441bb83763f4a395c2bb05ee374237ac2f70576357a36acfc503e1027e30e809f07e90aee37a82bb0da91bd615d82ed05d2251236ac94f05d62aaa367cf1f157e19cc55c46cd8ce611fa245c48b112240d46ee433b86760d14807412d8026001c09646cb906a0f7c3d046c78e3e2872362c71f13991af617380ff1f351ae63878ba084bf1e4418b833704aa097c7f446a99e0e2cca34fc6451e391a3634d87230d191a6e38e8b488d1b1c845a446678c8a2f3232fcb4d0d2e2baa32ecba10d2e2c32329c27305be1ea22f9c5f314d118fe2d18d9e8c5714241e5460b8a0a22ea203c367080d18161b784268be71a5c51a43118622273a04bc097143d167638f8b9e83bf077c2ce421183be08422f8c1df0e5d00160ef80048bdf077c39545eb8d2e2c0a2f4c339066e278a2f3caa10f962e1a01fc03f1215172e76a87bd108516ee58586ad173a00022dbc13710f5025e34b89f6807b15440318e45007a0d2402f80971091156e2b7855a808318a4020455b8c8a032c3e58e531799142e4e48ed280d3181403444f9945e2f440b4429982620a64268400d8aee0bfc18286f10dce0032273c57708ce155437083911d121a0417f8305001a2d9c37840699d2a0e4c03481f088af115c3b144d78eb6066a26ac34b0d421c0a24dc1f50f9505a637186f11e060bfc0b485370c323a2202acf5508ce15ec0f8805509a909be322834304dd115607f82eb1cd510ce22e849a88430a2c77e8a2e87870cbc2108749078606521eec16b1cf9003e1a6800e83ab1eac6b8414f83aa0bec18082ff017202cc1ee40bf923202f42ad80bf0216053a0f5c57908ce155c0db81eb1c9a22dc0a2830d17c510362bc83c903d6103445b4421808a3d7c431850a8787108428541df8786077c466871f1221015626b84f900a91036059814487c3052c0aa816a87bb3e3c1e4818503d10d6623d8eef1a91053e0eb82ff079207a445b814f06b206121e4c0d301a200821e1c7210e3a234a1c2c1851ed1011e1b683490aae07a4726815b0a5e05ac023835a86db034c3dc435b81e633da1acc52f008d0d5e06985ba86ab04cc7b4428f8a1e16420efc1df1186077c1ac88df070a23241aa887106da226424488b309ce0a3c45e84db06b60d5c2b4869d09623a0c43086ed0c9622aa1b6c1df03660e14464835911be15a427385cb086615042a283dc86b3077c46181df078622641ac80cb11550d661c281df11920f0c44c856b06da2364757844309ce0a3c45e84db06b60d5c1ac843b08aa1fc44598e83080a3cfa1e1c1df06da2364757844309ce0e14464828f117a136c1ab83591ed23aa409980c31e5e230a1b6c1df06aa21c4273828f08de0d5c374836d036206cc4458899135616bc456867b0c762fca1b6c4e70a861b640ef838511920a3c45e84db078622647b481330b6e0db21e1c4e7070a077c464828f117a136c2b583c886ab077c1c288c90786222c0d884e70a8a04041aa828f117a136c1ad847d0ffa0d641f088d90db216dc3dd43e183be0e1446483c3111606c4273854502020d5414788bd09b60d6c23e87fd07c2237c0ba846f0a1e20f21f0c35b06b21b6c2b487ba8787139c1c281df11920a3c45e84db06aa0d6c0df840d07862024358847d0a82150c1eec3dd11b10f0e1c281df11920f8446f856909ce0a3c45e84db06b60d5c1e184b3113204cc09e85750bd10f8620684e7070a) (ReplayFast.packedGroup 6 0x20e2c54504ee3b1c15380fb0cde23d2067ced30a16033c3b586b70389077e09b82e503b104ee026813b148d07163d28454827701345028b351e0e2a2209ac33506320d4c25087c4809b01347cb40558ada192c36d87650f2e0ae4121404d8e3e01545878a6b154a0cdc18c804d16f20b8c76889d1026a25bc0ff85e10f8a1d7c250843110e504d638f804d16f229ac5528055161e21ec1718ed113a207d440985e080ab3e5c38f84d514422a94535804d16f20b1c40b8f8b12de27440ff82ed0bc21f143af8431172601545cc84e90f8e1ccc3ac87c30f2e06c42bd82b104aa0cdc18c890d15b603fc0e28483171208a405580a7026604ec09a827103e209b42f785f101861a4c3c28f1d04d63cd4323864903be1b5a26ac71f14d62a9426a896f03f20bb47bd85e089ab1c7c5358aa504aa0c640268b790ab23b444e881f50f260cb420a82f117261514445875d0f1e072407d8ec71d12086c26a488b8e3e01345bc8ed113a207d47bc8aa48f271c7c0268b79154a29ac76889d103ea0cdc18c8adb0f261c7c0268b79154a3b444e8881383ea3dea250c1b11025049e2ac8685024e0dd42504817865a0862409c0ff04e608a23fbc32d02623a2410a8ebc8b8b1714776443f889a10fa3f9c89f0fee0c82396c32d0e5913563108f2087e71bb40a3425f8212135212cc42708520dd41f98020838b1d7c0e581c50a2e097a114c7a50ebe07240e28293052a145c12e825904511fae06586451fb236b478e47638ad615bc5c2472d869615641788f511d121bb631786310305155e176891487cb114456641b583fe09ea026cf97009a0fdc33b871f14d6288417682c713a207fc762875f0f8a0f92026c3f70cee05d40da895303f21c7c5358b0f171215bc026885d0f860f962f08aa4836b3e5c0da833907ee19dc0fc81750ea61c7c5358b8915b62e6418c82ed065a206409c84e9172614347e588d51c3e2eac4e886931d721d8c30f8ec0836b0fdc33b855705ce0ce40fc83e50a9206d43ae885d04f61bb21f2c55707ee19dc17382810e3e07e45358aa50fd60f92376ca55009a28da1f2c1f903660e347f283e48aaf0ce41fb86770aae3e5c1fb867705ce1d4c38f89d1173213a440945578a92155c7cb871f0e59169e37687f310a5134e2698936829b053440b89370612169c1e4488787de219a43ac7eb0f9519de33b8b790e3e2caa411c3e1035119de33b8822856b1b6c23282b50dd90f965528a6b15b60f94587482384b621d4411432186422dc2411cb53148e2a2412a8b4f110e2bb419e888b140a37ac7548b470186208c59a488b948e2d3c442c8851511221e5238b4f15123e2c50288858e562cd2440ceeb0e05020e041802090ff11243e9487590ea3e5243ec0cb0ccd21d612d871f174a2e2453586cb13a221d443dca210a6b15ec1a6853490eb07d443a4877821a046c01046cb8aba398c68d86ca90eb3b143ae885d0f962a923e0c4fb08ce1f0235ac4fb0d6921ce5c9881915b5124623284dd092121be1f7864b10dd21c62b38bcd10b23312437c5410db61a5423282b50df11b3623286cc90db1c644b848678ace26fa412c71512c1208e2b383ef089231423dcc0c101cd096e12d87b90e2a096a3dcc71912bd101e2a083ef088a101a12dced704b61bdc412883684b721a443388230ae61b8c2a7883d092a1ee412d85ff8de21bfc08485ff1dc621b435747b98ae6153c41e8eaf065a206423086ef1d12143c34185a900fe005c340c4bd02d1096e17f86ef1d120f7c12d86810f7121b625e86e690d320944b9486790460d2c2b986e30a9e20f41418eaf092a0c1c2308f3f0ea617fc2878ee31dd6187425b4855865a0a0a429c56707de1114819440b814a102a395c4490ade1caa1b6c8f706d9044619580c5022205ac0eb43e5866e0b6c13983e50bc121462a48627015a3b1406689129097118475748458a923fda41cc70f12e520de387895e90633e447b68bb09057249c4ad8105128d209638f870b12c5208e4b8871f12c11f8622387868f4704e410b473b85ba085e10b81b48a27144c39d42d78f46027c3f083f484db0d2c381826d05ad206e40d89970206270240dc0ff02022b1a3d5c7ab0eb920561a48b14888f1c8422348139f6a247a405c7971e391fae72485e186320cdc1a9448385ce40ba223c5e1088e1d441638748888f1c7429e8121136e2d2452482010ac2138c22343fb87fe0fec24144479d8a1d7c41184468f57201c73345158eba14543b045e18bc207ec3d545e18f56048438e8b4903d604e4271853d10f60d0c545444783d616121b6c8090969085e07f85e082c70c4c10b8f5b0fd503ce2238e84817304f434e8e66808f0db402380d102c60d6c0798301017205ac0cb80f8900b3a047334515900206c428a43f987f2407a3ffc8011f991fee06c8e7c8ff30bbc7d747eb864e07c23f0cfdb1ea91f5609e869909691e263c48e6f10c91e1e39087868fa31c844db47cf8e422cda3e6c72114911f062aa8b6909cd1eee3138b548f73186431b47ad86ce37da143c71d0e42257a0ddc1bb050d1ea64ed862914451d8e2ae87a10b52113a3a7c721140d1d26390874e818f19d4063472b84aa0d0c1f786451bfd0bf631382fc8e2f03fc067470d8c46189c4ee46a38c46189c51c45b785d640ba0c8c9e10c82279a0b8c1710321))))) (q (q (q (ReplayFast.packedGroup 6 0xafc22389fc80fb1d443a4811301320cb408b84a505a206541a1829b04ee0d2c17782470aaa3f8434282af05720ab41538239059a0b3c03e81830262186c5da8eb8848f0bbc1a58277094a15f44b4850d17a63ae4123829f026600d476d82a91d8e092411c82cf0d26060c766861f0c3636344b6429f85de357c68887f9047208fc1208d4f1872362c01485c50d0d091e17784a50272344401a8edb02e2091c763429b903212940b6857d12d214346888139027e1c844a74195822607aa04cc32d022e044c0db855d03d620d43d086830cfe0cd41a58eb90132186c0ca829b053e1fda19ac4a50afa2064286896902da344409c813f08121c8c4a741eb8e3a1d3a044c5650f96112c3b440838112020a090c1210c9619145124121942e190c50a411785a2044c346871d0e9e1c842be867110322d0429d84eb022e26dc0fb81210aca1f3c0f58e84824315f43388749022e26dc0fb832d0ab21bcc31787cf0f9a113c5e8863d1b75045e08b804f02410b4639084ac857f013c41741e98b561a2a089c2bf0e420b42030c04706ae044c0f4806101cd0c867b88f5485a31c7455e42bf8e9214d415f42c380d23ab47aa42bf8e921c8420687e10afa205c33842b984461232158c64b0eb50a5634a865e85270d9c20381c108f90a163228b3a82c3034c0b0427d8212027c7d442718be61a6451d426d88ba034c1e480b50c0909ae5c78645175108ae19c822a813b06e4371834d0e9a051c754809d1ed10966139833d1fd210aa125c3430afd090e17d8119104508de0fc8352845707e445141a386ae068a114c4271d7e0dcc1f840f58016001c0b9409d813a03d210cc0dd1d51085663a8c73074a31a2108c04506f507c6026867083cf002476f40858116021401041c381e23c120cdc0d91d5105960a580ec817315a405c4163868e1a5446a415d85da09ea087c2550d2a08aa07cc27d021e03e20a8c1f5092105162b483410d3a04f4402413b816a0962077cec5112e214a02bc0ff033608a410b404d80ae01345a740a7814e064c0bf8c2a814f315c0be8d2a80af029c0268a4700ae05d433b8a8901de2bb409d8fbd067a37ac7548f69166a2d1c06181330d3e159c34c879b1d0602ac6628b1f1eae2cfa09dc04d15123e340268a0501de2bb45238a89014e015c0ba8677067a04ec5a3833d0fd62cd209dc2f5011a0cb459a856f01961a7c3cf87970ee220fc0f38133035a140458f8609089a3f2433040ef814e0cb402b81750cee156402686e101de28140a88f250c363a2a077c04d014e015c0ba86771f7a2a241a18a4708b61cb43b18b350266032c6d9869e81db023472e40bb87da01b41f340ab89ca092a053c04d148e015c54480a71f7a2aec6f58f8b1d523da459a8b4715da030c0998aad067a09cc34f86991cf21e6a053cfbd009a2a245028343148e095455d805702ea19dc76889b5064a06c40538aed04e62cd42b787eb0c8a032c5a38f1d01da15dc3cc879f0a3e1e943b887e9038611040f3844d070204cc58f808f0a0206b426682d906422cfa053c04d151228141a18a4700ae05d433b8ed1136a06c41a580a702b221e43538b3f020a151433c8b3501961a7c3cc86b1011a0bcc16881ad04e213647f4851d08fd029e0268a89140a0d0c523805702ea19dc76889b5168e15ac59a864501963c743cc879f0d621dc43f481e7026610fc58f808f014e227c59f40a78a0e397202bcfbd00ae013452382c71d5226d454480c3166a1914053832d01562bb419e8f1d0f321e4405d8219165502ee1928e348157013402b80a7166a3aa40618a89058e26d4523816516b62cac5a385670289029e5448b350c8a291c12a82c7136a0c940d88f6902663aa4061895d157603fc05d8aed067a0b741398f1d01da1e643cd85170a3a1b7436f875f0f4a1ec407781cd08aa0a4c15f80ab014e173410840bb95762a2459a8645148e3aa406880c3058e26d47b4895d16b6065c5a382eb0ace04ec59f8145165602ec1ba814d07e6109a0a6c0df1d5105161928627015a199c7478d988277227c3f987fd05f2202a093c67f0579015e026805712ba2604502832f044a2cac4428a4680af013452381450dc204ec0f8832d024e05d433b85591d1618bc0a8814d00ad05467928f5b02a105160f8813b024e05d440b8676824f3ef4026895d03e204ec0dc86e1058e15ec1a689b5064a3aa47b48fad151203440998255050a2cac0b2895302c607640ae8145167e02d47f08951081e049a0b1ca8915da0cf44a982c7136a06c41a6895d065a06e43708b47166a13a409e85671f962cfc7f0862f042a09c40b142158d3204f427482370f5e1ed4392880f0a3a12d20b2c559069a15ec19681b90dc23c947b98f6904be14dc0b2815b08da3f841e6862f0dda019c7aa860305de3af20f8c215027614d47de40578b7607c435680571621085610a8fbd02760bdc7b482c3028d08a62898754842b3ef4026895d157604ec54482431da226d407f81b104aa0bac18f821515da09cc19e86530e6e08a459f82950eae1e6433785b5168e3f5c59a8b1f0d3e13d406186d4842b04ec1a6857b009a257455d8ed1136a03fc2ac8a8905d63aa47b48ce71f5a2d6c0ad807d05662cd412f80df01ba04ac021864504b23594318878d042a094a121c13b009a2cac14289b5058e3ef20f8c6ad1f66) (q (ReplayFast.packedGroup 6 0x12620f8cd4b1ac617241078f6b193624c410e877703e2359c2ea8611180617e46b280010c2a19942f641f19ed6326c10e877b1076172461881f1074e357c7528e57091e0fdc2fb8fef1aca1ba431641f1986217244ac40c58aa203120b0c8670ff9054603c816102a2013438c8b9a82a305840a881f10a6a0814757883d08be118426c85050d8a09d438f8b7517222d9411885e5078909d64f68ad9159e2b240fa8850840b1c642ce41f182c21c3c1ac4161803a027603c81f0803b058400e809d090e0cc200ec161003a1c7c2448f490e1e0c4200ec16109121ab414e8407040a153c00e8ea10c9e1c3c558827514e9058638f80ef82a2103421081610e3203bc5118eaf107a117c23084d90a0a28445068a190a920fca077c57303ea12443ba8747172a2c24757834b08be11843788b8116e62d8431e80ee87e711941f94161881a1c644c189d3036615ac2a78eaf107a110c22f846109b2141416789c7138626f44e5838307de15041b382af08ca1ff43f6880702c210ec25981dd179510860a88225081a107417481f50e1e2e3443a8aa6883b1c3c4ea4411870615041b38445055e165c1df440d880e1c644cd81b115ba153c757883d0886117c2308505059e27bc5688acb15862b5c2b581f507de1524056836708ca2f2c20844078e1e2b7a0a8c71f02a10fb638c8b9e87cb15ac3e583ef070611140658e9e82a31c640a88a6c87ab203c1e6c0ab16d90f2638c8adc84eb2b1456986990c8a09d21acc71f17410c465d08b15172e0a7c4ea4271811a323a0a8c1510e3e28b20a8c079009a153c0a8829d0912007438782710a0a14d4534898d14760a7c531427180f2013441e8ea114b629a43568a5104e2099a0a8c70f02a21c7c4ed415180f201340a88505107a1c7c53741518e3e299452f815113110c3e18789eb0ce627c2187c6750f010b7e31389fc85a313fc158c5711fe9081638c82048247150c09142a1965e2d0c59c8b2305420e0c1b38dde85432c8c26d8b4285372d545258627165d07f638c81fc850f0a1c14cc70b0e1e2d52143cb590e3e2ea2112c70f144908163878ae084071c145a242018e2a281a0fec7150e0a2d5a0fbc6250c4628fa0f5c6430c962e2a0e5c70b140d067613982df0ef9026e73e8d1b106a1e842ec855d036e15cc757896501b61a3c0ce86690136005a0d1c2b1034506ee37081ba83472a2c3208a8280c3068c03041619396271c44389c2822f0b6c08b413b85420c42091c36706b1045e18b8fde8227027c29b40798afa0cd4390811300f21c7408b8122822701e434d87530276044c0b081f703d615940e582870e3a13cc3e887170839072e0b0813b022601e434d87530aee15f4338871d0fa21074329822508ce139c3e084fb0c5e072c21084d083ef05842be86710276156414080790d361d4c2bb81b9028e0d346f5828705ee0aec0e584e702563d8c1f885ff19f5072e318862f0515058609d857d1da219c2089c0790d3615f43388ed10e3a1f440898deb079104ee03c869b0ea615dc2be8671061e37ac09d86cb0e3a1f4420e8653044a155423387c109f60034377867d053213e209dc1eb061e15f433881f70d961e2a091c721157902260cf8fdc80fb12444b640798e3a1c84091808900fa1d441e685610afa257c55e89b71516138c168853f086a15e41f68443140e2bbc19a81b90ab20f344db857b028e1d340b086a50dda12441c8822500f204ec23486e6824702241e6871d022720b41008205136d0226390871d011103ce7838ae681131d243e7856102260f344db8a8b03fa2bbc7c58a0709c20d2c29f87cb011203cc3b5876d10ba2c843c3875f1d0620842c28a49200a072c07d80a502460f5411241fd82261d442068a071b621db4741813f0ac21a6466287750ac60892089c3cd0ac216042c184070e461c4c10181fd0536275408981470e9a3aa47b48f8b0d2618f40618133138e0e341f287c8880f1c741e6857d136e101c1e4440f90fa394c125440d8afa101e29a833480af0bac02b437d90560fc41be44058d2a1a6457943f3820a0d9c813823087e303fc08189b087db04f439d43e58f661ed439a880f0a3501a60348146819b033420343d588ca36ec31e842f080a1bf21e6c7511da20c3c0c8875086b319ec1ac40f38a7a03ca187c787061e0a1a112c71d1681064676886ca80c3089417f8919017a0182090c12103222792142c2b105090cee19d8a8f067a2bca0c2c1851e310f260df81f705350f1608283670b850e0627487d4852b1bdc14a413b8aa604ea1bac54107c902ae2b380aa86e7159c21f4237867208da1abc5430d990d0e2a28fb8868315a473843358e923ef203ec28100f9045e1408116861f0fdc22342d182ea1f8214cc2991d1100ae1ce802a859f0f54187416982d21bea161c3830a6106460908190857f03d40d442b981e205ca157c6791fd50ab61f78b38855318a43dd41598e562cca0a9c1591cb903e60a580f88247141c21940c787de031a069c93701a60344091815309f60f1423384d285431a5434c89a8853f09cc16f87f28537260c1018a06852f2d2c09f8af0848f231457742278ce626c20fdc2a1052d07467c888311eda226c81641958746383a0c1cb810202271a033c60d0c1e019a04cc06d058501f6089809900f904c611381d081330a1c10281fb0afa) (ReplayFast.packedGroup 6 0x2824384829a804f2ce403c876f16a201ec0138b4b09fe25840178a09049604dc3a98af0805f01ec01383e31695009e03c807b09b2002c5918b51004e28240dc8575151a00bc5978b5516720e0c2b3864510a61fc43ee8e83040a0d9c5a1854b050e1b8c7548f69026602ac01ac4b30d26118c0898f54805f01e45a880270e122822013cb5500f2002c591807b16a201fc304850516862ce41c1844d010a0244597845f006a26e40138abf0d9e18ec0828d091c52382c0978ea2804f01e40588b5100fe2ce40428091165e117c0058b23089a0e0c03d86090a0a2d0c2528027005e40740cf81a11c0a340c7ee84790c223fbc705402f9a6a405c69c402780fe2ce4013880d0e6a002c591808503ba022c1b9402780f2002c591838300f62d442828b4308ca15ac25284d9005e009c2588133052e2d6434980d6816301e403d8b5100fe14145a1800b16462ce40428091165e117c01a89b90a8a0e0c232856b094a136410287d90fb6201c358802f004e12c423d8133052e2d6434980d70d9d024603c807b16a214145a1846500162c8c30484d906ce15042088205157e1f6c4d587e30d620a4c4dc408580f2002c5918b39089a0e0c5a88609094a406422f8b2f07ca2a3203fc961027215ac03d800b16462ce41c1807f10221dcc1258a8c80ff01e426c8b5109721a4c34a869916b23cfc578407b80162c8c03d8b4b09ca01e459c800b16462d54226807f141201ec5a5838316a202144b081390122117c058863905363842058c05d1e6618cc30085fb1a82350c32a8d3e8123380c02e8d36810b01e403f8a0900f62d2c59c856700162c8c1c18b5105322d642b9892f165e021404888530fe23a0c25c813301da0a5a048cb5501162ce2042cb5516720214045c6451519021603c869316a20a645ac857300f62d2c0428465045a2d0a042c07900f62d2c59c8b5105322d642b9892f165e002c59188530fe23a0c03f8a090ace0e0c2598f3f052d01fe03c8b510aea24bc597807f168601ec5a5800b16720fbc5468b2316aa191442987ef0fc60a6c1ba407f80f22d442ba821280f701e45a8857100162c8c03d8b430b1a01fc27680b080ff002c591807b168613b403c8b51001615c42c6807f164501ee03c820916a1010e2b7840e803713f42b883ca801701e45a883ab00f201ec4b08b5108c22d2c0f8850316860214504813901162cbc005801b13723f8c0f98f15177a010c687401b80f2002c07d807b12c22d2c0f88b510a062d0c0428a0901162cbc2a0813908ca1364230855100360a6c31c8365104e11f440187e701220cac0eb82ad0815024636785b31a8d002e03c807b12c22d2c0f88b510a062d0c0428a0901162cbc23080911372002c00d80c5053618e48038abf0d9e040c685409183e604046758bb70085022e03c8b510b720a1a042c07916a211842ba808b0b1d019e06880990dc606e412f815b032e11b4042826d06de14dc30c8066811701e45a88461045e26e40d88a8d169607c42818b4316aa1534597808b16b215a41a2886f1671022e7548f69028e1d34061813316721a4c31e8870808704042a284df08ca15ac0d9851507f6083201acb431496002c1ca8043165e0de41b3803516a9010e03c8b51017a0e5400585510086218c7c3404380f22d442a880bd1f02109201ac4510c4e18e46f7402780f21a542b58b51119612c409c846512c214145a1401b80f22d442c8807916a215440138b4b0a12140c4b080350122006a01ac079168608bc504856b16a206cc0628919157e1b3c31d8b2f020634245dd80351a01006e03c8b510aa2009c5a58503168611941178a090a12258409c856b0366006c096804f165e150415680430e9608c4404857306822d62021cb2f16aa0a6c31c8bf508922ce200dc07901f608bc5048b4b12c204e45a1856b16a206cc2a881111e2a2afc367863b05d634f46998bc11a5a006c05e8b2f006b15041fc401b985a34f464c82450035002e03c822f14122d442a880090016001c13a8b4b05422c8c0b5808b04d2210c1ad8abf008a010c08a8961006a04e4367863b05d634f464c8d331a5a30b400dcd1d07fe006c11e8d20854301e4150839504ea001c005800916a205ac1ad8843022a143a150c079072a09d45a58007001600245a8855102d6162c750835b108614bc0228425054109d603c8b510ae208c603c873916a108be03c805b16a10876085829d02d508360f9835e840b113416141f180f223845a840b180f22d442a6854b072a3b542ed807916a215444dc854d165e292c14d80ad198501fe03c8b510a962d0c2a68b2f06ce0a6c31c8df680f701e400a8b5080770de476a803b1825014e18d8663094d00be2b3846509b60e0c25940299862352c0148d530bea00bc03d8ef4805f30c46a58d5304a600bc6ac805300f7094c6188d4b1aa600bc6ac85d5072a0e8c6ae8f6b01be07c464d8ccb0832025403f8d6480a717d461880531a9600a45e38bc500f61cfc39e8eab0ca208bc309833d0162332c06f8d5d085e35943c68d630b9225e410f8f1d04e63fa43cc40b18bea30c46a58029070e02c46b28d5d0f1a0f5c0f8402f873a0814017820c840b0e742e785f500a600a45e38bc5040a1944772822f0c26369c393833d0ace01ec4ac873f04aa3a1c755836b043e1194290831f04e61efa102c39d0e7a))) (q (q (ReplayFast.packedGroup 6 0xa14244829d1d420264356826716762ccc34a84e51c6d099e3568271080a099a138c6ad169a09c45754099828a026438f8b19064637ac58e8567006a1224571833d0c8a3aa40618a3d1e3a1e7c3f48bcd0e122c5a191c1450e3e026439483079ed220f40a384c905673aa41a686e30aea06e42a782831d5e20f4183845f1eb2143c04f8617096d09ce2a5858e828b013470940b18c12026638f860680f71a542f540358e3e09cc05881450aea3aa47b48099026601ec38f8a8515062a1c2a5831f14fe13a4304844d070600d41598532806b159c06186e303722a041f7843b0fe23a0c01a84b885670c7c2ba8f691d520d3437181b908be0aca03dc0b11ed20264754834d0dc6051403d85750372096c4a18941127e117c2998f23127a18242268383056738147d587f51cae18442e8842708460acc209431f8aea0622188c83d1d5e118428740b18e3e02c40a28a85029a3112058c07b028a0c7c5ad8311150a152c62284f708c229fc27a80b086230514188431f84b616fc4a043118e22082454f42fd83fe0c6c47441458e3e05142a781ed8e2a002a0a2c1450aea0d240f6815b16b611bc3858a8f04be11b4371884900f606e4164c53700ce027c3a64067869221242ba81ed16b6117c29980670a1d05160a28f6904e71c2c5474145828a09cc0058707151d09ce0a2800b0e122a04311807b127611bc3a681471eb2168430b82730b22118453f837709de1eb2139c4c91fb505160a2832d04e502c653b8a8f0d2e15d42c5864f0346118471b8a7f0162182471942738a9e01ec49d846f0aea1c2474486ef0b1a163c5408a830c4219bc23083ef14fe143c1b3837505921f943ff8990828b29dc2ba81b914e20514547834d04e6002c16ec54f0bfe20f2139c07b1276040c2a1832304e61c243118a80828b01ec0a28707001505162378789025624ec53b8a71028a2a1c08182dd05ee13c434b8cfb099233f203dc07b05cf13fc1d582b589a614942e3407b8a6a01ec17e829d056a0b9c00a8a9285cf2a6454a8aa308de12241ca836707063a841ca8aa314fa1ab430486991c2e1c046f442b58a6a01ec5518a99053a15d43158ea1152611341c182e680f71c2403d8711150101ee244807b0e2229da03dc5350c9e01ec3888a8280f71c44320844905fa15d415a8a8709fe1c1c2c6854f00f50ad61f7856d0a82169c15a8a7f08c22fda17ec5351e921c2c54f42718d2e190470e8e37074e09c2173caa3091229f422f86ad1dd10b0e26f82c283c3261438f8988822f04dc0fc811703c21f0c28c8ff085870b9c081891e84c70c943ca8262855b167c31a42a181fe2064066429b930e18944e242998e1a27643128a12852f1ea4508429393120bf44e1428b827204f44fc427385ba09cc33d83ce84eb029c6b2426d9b2e322c0c98dd883af1b848018fe101ed00f626c832d0dde19bc744862103ae2cdc5a08b2d169215041f784650ace0984590850904b606d4403838115de0f1c5ab86db0682219c09c81b1140e00f44db41b58a821ff442b8343036909a642e824b151508ee2a0823a84c30fbc2a08367088a08ea0ebc4d9065a1bbc3378e890c4215c427f84fd04b6163c0e9c443166e2d045968b210a820d9c3e987e510023f341c481b5936e03ec06240cd957a02ce0e98add019a25340598191133502ce0eb80b313de03344a681d315ba153c0da8ad909fe171a0dac1bf019a25342528150819b033456b80b313de13c417681b515b20984134899b06361c3c7e5835515bd09a60e98add016627bc0eb832f058e00f456f8481155d09860e98add016627bc0ff899b058e101a0dac2ed019a2b5c27881d315ba02cc4f781b503fe0b244cd41b582ea02cc4f78b5b05ee2b5c0e98add03ae1bd427e8ac3036a266c1e18d5906ce3b4456541b582ea06fc7ce40cd83ae02cc4f780cd0e122b2a066c0b313de075c5398337019a25342ba81d315ba0bb42a7858d10d6266c0da8a2c819b02cc4f78f4903ad02ce059899b019a07d455e400d88ce153c3708571092a139c3e085370c3200341458261002e180435a41d38e322af2066ca2d157a02cc4cd81d703a625340a88571041213fc4418ad70b222b2c5688461015a3b140668ac283a702cc4cd81d702ea074c56c85710412220c56b812b159604040568c9507562b2c56b8ac31daa33a20e9cabd067202cc4cd81d71e621dac3af8ec51596220c2b9840680f301e40e9404d80f2013212dc07904b5091603c8f94847b01e45d1423180f22be2117c07912d5084e03c8a20841b01e45a7420580f2252a0f8c07915a9075e03c8ada839f01e44b741bb80f224aa0cbc0791331046603c8b78822701e44e840f980f22daa06bc079174902ce55e840700f202cc56d85510ae603e43d080d715b239f446881cf0375035e03c8adb157a02cc4a680f9065e0f1c55782e114e60ce406b8f3110ba1f0c2f08a2c816701e456d80b315be026c07cc3c91579035e03c80d7129a2b6c55e80f915be026c1e440f981ae2534059c1910225020e17d811901f2141405983e1010606aa089c70515b9035e0fc8abc81631aac73b40ab9fde395a048c11f0d0a1272045c753004d02164db81f9130501fe2818eb4805f1c6438f89d2804f07f4143400b850e2a3403c800b16462d445aa8609004e1e744208b39089a1914525826f0cc2) (ReplayFast.packedGroup 6 0x74508809b123d007600680910232020c5b985030e1e2df4183801c810711bc04180c7001a096c18d81ff0e1e2df4048811909fa1c645bd83070ea628440ef8afe818f1c3c5be8091001a096c4e1815b16ea1c6408c85510ae62dec7dd82c50d021bea048c091023220f400e409b8e320a845bd408380fa2dd2006c09b001a031c5bd400d82322cb404180cd1356003403e8b7509fe20f4048409b965a026c04840c78e322cb204dcb2d0232020c066834b10aa0072048c70f16f9020e1408b2d0232020c4e18551002a12ec5ba4083837e054408c84ff0ae21c644918b7a80c30c6c35e400d965a2bfc03080cd001a40840698150801b1c645bd81191e922844387877516fa00345ba4061965a206400ec71916f5005603e815b002a073c09f825b08be3b4403080831271005603e8015003a044c0a78212803b005403e8505003a053c68d8f37024a0bec50a8a230b2228444ed80cd014a110c063401d80fa00547a48982802b056c03e84a503b6020c122854f1a36141400e8415023e02447f086850a5a127c3058015125e0f6442780f5035501f604d80d700fa056c0b0407d848a01f413880d7048a01f407788390202155a077c0d703ea124406684dd08ca16b4122807d01de04f4196854f063607d43878e89162a2e3431082f1038a126c10d876b0f2229bc12a8f20827b091403e870f154d03be122802700fb035c04d84a50ae603bc03e8175003a05840fa813d0b5a075442a888306962bfc58283e514f5075609e80d700fa05d404d81610b5a07d4252801d01de0e542dc871916262dec1788f3f06ce3d3c6ac86c90da207546ba413d80fa05d406b809b02c207d407785731106087203ec0ef072a035c04d84a50a1e04fc0fa807d027a040438c8b950dca117c10eca9d16e60f945c0413d81de0e54252850f0ae624bc12d40ef813603bc09e813f82b624b209ec0d701de0c6c03e813d12da0bb4115413d83ea16b4248810112aa03341a5885510d901f618d81f50aae25b403e85ad09ba1514066895503920d2c3b0885510020d5c4b840ef81ae026c2528175003a058400a8b610b5a2bec1a588551cc1035e02380ef0a6a09c40778245008e035c29a801502471c3c5b740d781de011c29a84dd08ca03bc12280470136129400e87190e1e0a1c384807b0a9e0cb45be8b8d0cde035c74440ef813609140238a19044a137423284a5003a15cc38c8a230a9e20f403d832d0a12220c3378e89141a285450880d78c420982023c2450136011c49c8a19130613a417e870f03fe129c080828b144a12443b0834b019a200442a83571445011e25280470e1e2e5c1888266808f035c02382fd0e1e04cc09e8f69102a307a06bc83904b6117c757886c813706fc0ad80ef01ae03bc09f84d9037e056c11d8509013628643878535172d026e0df815b04fa048c73e886501360874112412388ca06fc0ad827d019a08f409187190e1e14d45d4412393b628345118123142108f605f82828477096c384893881df04fc0df815b01dd04fe0df815b027e06fc0ad823b01af073c0268213047a14d438280d6847717f4814822482c3091404180ef107a1072077c2450106153c0ed84a509b20584221846108be143c0c889cb01de26f44e189c708ca0cb403d836707de3a2433786210475058604182451d5e0584066827d083905862528281027e0544496413f81063b440c8825a810709140d9871912e2274c4d58551019a020c31d870f175215cc2fe85090b1e2db45ca867909ba117c5bd85cb171615041b383ef055e2fb40b0408393a626ac06680830a0a0e342c8813f0d3220a45c5846107aa1ed213ec9ab009e096a0adc245008e05d4252815b071a05b414582e10d3209f44c18289024a033417b8d2f1ee21ab44688a231e2e19d4696428982ea129438c8a230622089213ec1f90aae1dd446280fb019a031401788191395056e023815b04fa009c43280fb0aae089213ec5510696105c13e8e4501f6155c141427d8696105c2b9832b019a09f4144813913161db438c8e830dfe06245c5869307990a261a58417050509f613e82838e32288a13ec2c304cf1c645ca415b93060bb438789d502b600ba081c0cd0206272a0adc34b05060c54115404782ea1294122804704fa056c1a486590839056e2528175048a011c13e815b071a107417084a502ea09f4274826704e31c3c5cb42678d32129413e86ad024a0bdc4358dd2808f09140ad8175094a1c645ca89d3008e099c3878ba884cf3da40b7800f1d5203441a686e30aea154448c82d6848b0134122415b82b6013438c823c82b71c3c0ba84a504ce09c413e815b005d09f642582b282b70d2460f815b08de12942ba825f08da1b8c42481b902ea154416442718692275432c802684cf15d438784a50e32099c4ea8ba90aa223f473e42678aea06e40ba834d1d523da416e80d102de274c144819b10850526026823c816315c427f892280f7153c47640358a6a0cd438f853504e201ec14e8489006a0264142864f01623a8413385050d5a0a5471f8e1d0e020234700839d191d01ee14e8489006a02642a6845f1c9e0a143278ea10d5a023415a86ad089a2cec03d8e1d0746323a064cf6902923aa41a686e30372032413e8f54819306e4723866b01910ad67178295852a10145a6427189fe0ad2133c64f006a)) (q (ReplayFast.packedGroup 6 0x33e067826e814f029c13a8c3f0302345a0f5c9d303d62e5405683251e3a0404195401d83e6007219ed00901cd0cee3878a6e866b31d42008c148663286438f8a00865f0eac04e42638202098a195cf8903990ca618c822a844f37b42168dee813326c407c89b9044e150c26c846508f61ff440187df100e119407c84d9135e0b5c2b3814f01321aec258432389fe0542190c4851ced0c1e1838d7d1b1608bc6b84307860e0a241708d6a860f35ec1188d6e85fb3344667822f19990bee2c8809c820b149c0824099877e0262178c3b301310b8e1da809885c30ec404c42dd889a026216bc44501310b261d78098858f0eb404c407580ea0262160c3b901310a661d48098852f0e9c04c4289874a0262135c3a30131092e1d08098847b0e7404c423187360262117c399013108961cb8098842f0ef404c421387760262029c1ff00a501860ff806083bf07cc0ef41eb83d609aa09ac1ff026907c61ed81f082630cac0984211a01a0cea03dc28b089d013603d804c840b215402641e78516400a02ac33d00a904d6170813483ab1c3c38c8aa8807315444218039103904de2ea8210825307540da40cf9b5a092a009c1e7002604a205dc1f301fe0cfc09b80bb0a22033a05dc2eb047a085c35b82c0811f3e7c1528ec7200205ca028ce8900a20e4202cc461044a023c02c8f27022a0dfc05d41f184b6141438041e58ca21b4a0ecc299052d06be750805d035a3f8a0b8c1af02e2096a0e8c09909a239dc0e841c78132184479981d081ab193c06b82951c6d006630480988027006400980d48377114404c419588023c220b4c54908ae071a0b0c84f02c20dea0a7c3830131051e27485b6828b05d414441438652031a09ec3eb032a0262091c1c5195a0ff4657411f87d204f404c411783a2026207cc3670131032627a8098818f076435f809f8f563efa04cc099013e1cc2059c46507de159c1b6409f813211cc23a8b250ae61b8c2a7849501922c5c05981431b92125c2c78f690e9a051c26c80c3013e110c099863d0d26132458c8537163a0fbc2b38463087a216425a40b38166166404c80c9162e152423980c710322acc08b84d90a0a13dc4ab8b1d05d61e8c0dd89fa818f026458d80c701f22aca063c117013203242398475164a21541a5834d046227ec4628b1d09fe255c09b80c6822f026473a847281f3026423a8b2501661664329849104621d4c58e40c9813211cc23a80f8803b03fc00e40b3813202cc23980c901f316e459240c9813202cc76887408167026459081450132181c04c85fd0e621e8441a85d9082e0d2c2a785730c6e16a47dd81690df612f47ed40998e3e1c3c5b780f91cc202cc2a7811f013212ec4b3409981f23984059811f0ea608c41718b5d152202640ba8307141a21d452740b39cc2026407c81230ae608b440c8e65029e110c22f8a9112ce0c1c0598a0d001a2d7418b822b022e07940648b64829f03e47308eaf0245014e176805281931a9c118409983e2050c73d8099019207fc2cc82c71cc103261098142817f3aa406885751bd615440a780bf019107c60a185351cf503e6026871901f106ee04c8b20832f3254604817d19250416297858c80f301e40dd8205020a08ba03cc07903e2065a162ca0303e626ca161c0eb201508c6118814301322bea118cafb013227d41188af7058615cc4418af50ab629e2161cae315fa1c4457d42b5972e1c3c5a042a185420332122cf6900ca3aa211ec7a708a9085617580cc832b085411e8195048a31aa159c17d18410abe2d18dae854319d433c8b948517153c026423b8dc208ea143c2870b610a261be83f113290a1e1b080451c95040e06680ff02050a1632d8657191100a60148d5a85071624261427183fe014a0f8c10103e109a66ea8dcb080232c2133c71f104909960e789c684c33bcc301864d0c3a10a2122c23d074231f211ec215032a0edc1cf8c6c832b0eec1dc819484771b8c0134215842a31cc1de83a71c09073e22c831b06a61f0c3e2885d0ebe129c50c8a9d0f962e02042c1cf010a068c322897503f226420e7c1cf03e607fc49a864513bd081e7f181da836b06d411d897a83ab07e40f981d5136626444d78139040d08ee0ff89fc834725f40fc89ae81af035c0d18b568333363c6b28199187d08962928778843b3e142a780268437050419042138132259a09ec13d09162244482420d9a2a30f40bc8cf083b7344c0bc8cee83ab073c4db41d3810a073e0ff81f3140d07166e08dcd07fe32ca03fc07f0e8506d60fc81f3135905862ef80e882b71c2c50541498e3e1c6403e8b9e827f1c54006413d891604f41d7839718d904f662f83a31bc1046608c802e823f01f45b2411983ea044e38f828281df1b0466b801681af068c1428a8e81a7281c59b800d07de26dc2a48b4915162d5c1c78470818f2c8458b8a7f1632010c4fd409b82a21b3a048c9b7002a2732041c1f9041a024404181f903e6003423089b716922c8409285510ae22d042c68a49007a13bc154800b0ce6074a048c08303f207cc4db820d08722d22041c13903f207cc00680911682020c0a48b55136e20d43378b3704d206d2048c125136d020e00685470db215ac0fc81f3036626dc10680c501f62cdc1f78673203d00761758264801b2cb4006825b0232024426c80c701062dcc27b8b7505da) (ReplayFast.packedGroup 6 0x8242c88461017e0e4c1c58017004d05360a68c7f18c20b84641414d829a37dc10b8dfa829b0b8c1788e30817f1ef405f40d9813a0b4406c41318c4a188c529411b8a321c6454b8b0714b20ba412c40d9813a13fc0b880fb035a04cc00780d90a72153c0c581d903ee01e401a833903921d7442e81e30ade1c7c087c00d171618a452b40d989760272068c0d1150228fc0678b2681a3189c51380431481030e4eb82df140d03064c7838d1346010c4d040bf817e31bc63f822f18c102fe05c8df7052e378a05cc2f1047a3842059c1510c72026c31d808f831638e203bc5ab0b3e16a402840699bfa322c1648e2a80bf0de43de82be80b717242e78dee806f0204808803718b5012e025821f0eee1dfc32882d500ee309c6258c690946313a02acbfb1a7a31e47058bf91b7200ac6f84045808a379c1358c64808b0b241a24041831600d60ec81f503ed003e04e804104120114034825b00b600d4006854900822d6c00782110362017c5ab8a4915162d045778325015a095408081cd0eba015459b406980820b9c04e405f83fe0574034400f813a01045ad804500b600d40a6821903363abc6f58c4504b6003431c805f08a607fc01f800f00d202b413d8c0d031a3252034c05314bd017e022809d008237ac12d814d188a3abc01a80b88083011402d81bf006a02742ba806908c20c7c04783490912212412d80d901a2017c0208eaf0c72097c05981ff0173060452440b3801a00fc75a800f06e21a240598103054233ca059c2ef055501060228035001a016c022809d011e122412d80b303fe01a418f80bf01720cdc020870f00a6298a05cc0b903aa02ca05fc0b90166075405c80b3008a0274047848904b601a418f805b066e058405983370172016c2a48045013a023c244825b069221240618069063e06fc01a81ea8173027426080688167027404783491092030c022848904b601a418f846100b615d408780b30836002a059c20302021c14339835d1499023e04e806908c2011402d8035011e02cc2c880c10d5a142413a80008167023c01a8045001a0274034831f08c2016c0df8575069a3da40cd8eaf023602fc12d816f03fe00fc10d837e811f00d4022800d013a01a418f846100b606c45248aef16922d0419280ad0d3213740478f691d5e2cdc09980b316a9023e00685490b222d5c28480b904b501a601a809d0aea01a406f814d1b56393402e834901821ab404781311691023e034814d006a02742ba80df1c9a0d2406086ad000236ac02e8045001a193c071805b037e07fc1b3815105ea0cec0568c91198e32fc65b84370e5d01a604e857504e601a4147809c80d301a4022805b006a02742ba8e59011a0a7430580e7032a034417a88771e9e01240c281a880d3011402d81bf006a02742ba80d901c240246d581ef1c9a16441a48ee700d2182c0d08ed5032a023c124805d023d06560df8151019a2bbc5a4829f1681043e51f8b3115022c9c0878b288173040405c8fa30399060602d8035008a0034056854915162d040c5825504c504c632780d7166e053c70e40c18682197205fc63f055a1abc440405b80b600d40c0841d136d01a6193816f0181019e470809c80b702740a6805b063e02fc60d803506ce027475480d1029a3abc0cd8f690432091403480910aa232ac09888430b660854773811f00ce093c31c81230019016e02d80bf813a02fc6f580350121016e0cd8f690432053404e8195013a0534757803500b626da0cac5af1d5203441a682450dc615d4655813106b6210c2d9850f023e13241b18fab0e061874326405b80b600ba08dcea901a237ac1c2850902a2046c66e416180a62982091c1c5032a048a01ac71f013a15d4106846108be039406f814d006a193c06b8dab03de39341a481b900ba05bc04e82950d5a009c6478e1d02c208f470041b9813a15d410680df1c9a0c3422f81ef1b5605340dc8127804e153c74486ef041216342d483df024e0a0a106c20d043a0272106c09d1d5e07b2022c7090139003e022800e832f0b740dd8b26830302740c0805a82ef065c0c38177181507de14981e10c4e0a6a0c5c00b03ee062c524418f841a063c0c381771851063e1598ce483171894154800c80f30c6c18c81e080130d5461b400782ea04ac40d85db0b4a0ddc2cf80070012040c0dd866d058205e414c865b00673884703827f1a75002600385a51daa176c380881b066a061c08181bb1b09001e1bb85df0b4a3b542ed85e30e02001c0048c83182a311c64282910dd630ec0ba80790316070463e899d0b120b3a004c0070b4a176c1bb810302820a12003c3770b42167c2d18379000e00242ed870102ea01e40958187031e040c74e83f500660a641b040339b16161c2c481db17ae2f540194335866a320a160c18f05e2085c1608cff0e02341a1b9c0f91ae50a2e3a9828b004d0dbe07c836d866207cc0fc89b0834724d40d14367906e02741b3886886d715c444143678b72096a1b2c66b0dcd0d862e98d7c86bf26c407c89ac86b3321c1708c6686af37cc706823d18f50d566c282e31ad908c61958230868b31c41128c7886873dc473b4247940e091c5a04231986630ec1188c3486831a6434a8b14867f053c6be432b865635c411e8d7c86570a641718d6a84eb07fc12d426f8e3e00320c0c09d0aa215d407180df116d)))) (q (q (ReplayFast.packedGroup 6 0x441e81488003188411d87bd037a02742c8802701c6037c327854f065a075c0f381af05fa02841518117004a395401480010d86363c61c8d551af6025465140418c4202747468040808b1ef404e85230ae606bc08b8035004d00ae04e8cdd010e02341798e5b01da059402a8133013a2384046809d0f7a06bc08b805b107a011200fc09d04b6000c046805505e6007c2b9822d194200ac0438171107a17f42c88ead0c72054423080588057000c04e801f0ae6328479f825b045a023402a82f300a205440db8551005606a4771810b06c9014604e825b0a12007c0018f3f0d4215cc650822d06960bcc03185891dc63c3c0a080db00a217040c586cf1c721b446ec4063813a096c2848003003e3cfc2b9822d05e60234757804b00c607c403f81a90596094a031c08d013a182c3de804a80ab13fc0a9402b833e0f84421401f813a096c001802b003e0c8c0c880268057007c179808d013a021c0b2815302e205440b5811500c60084181859101be0414051401f813a007c470808d05e6007c0b8815301da015401587bd00ba045a015c09d01da04cc04682f302e2054c0078243023a034c02e8117109e00ac02fc0d10185015604e801f01da04cc04682f302e2054c0b28087001e04dc40f805f0486034c32780d700aa005c21680d10172322202fc08d008a05c202dc63900b3062c05f40559bf2379414b8c62808b207c046809d001e005c21680bf03160f7406880d2803f0bcc04e85090a0a13fc00f8241085a009c02a85f912ca011202ac6111cae0abc022c0e90602213201ac0770069007e04e85090a0a023400f809d09fe1414013854f0c9e035c03b86bf0d921b4471f82b71c79007e013809d0a9e164c32780d71b86315c1718dd6802f072c5054003813a096c00180450a12141427f81a700aa016402d824f013a153c2c9809d0a9e003c02f801f002d017e04e854f003e047a02dc09d09fe0bd40a8405984b601140018055013a13fc282850900b2016c02f89b3013226b202fc24f05ea02cc00c819480b70b6403c8339005e07d41a987c310ba1c640fa833900b636c45bb827b14cd016e51c827b1601016617a800f013a14141988323001625dc4fe89d710b627a202ac04504b6027428484ff0006069443281a71086038c28285cb049e047c01bc0370139011604e804505f6038c0c24045813a01141d5809d008a096c058809d0b220274022857100060b6412d800f01ca18e412782f5063a01540c581d903ee12fc02081b306720d4c3e187c510ba1d7c7f3805b01f606ac099805903c615bc087813102362e0c34986b480b71c6c13740598266055c0f18e9d0ade167c0f4810f02620a1c5c14055829a00ac02a81571d3a167c0f4828706ed01560d582090f7900ae015805505120a6463f405598de085c7084041801e0102022c00304b6019c04e82fb01ca003c12782f502a206040228cd71e6611dc25485a9029a062c41e829501aa035c1ac82f11c01011604e80e500aa20f402240558c9e0572022c63903160064015cc831c620a5c70a40119d42225419e4003813a096c007808d01b2000c2308509012606b402280f101ea0f9c09e81730baa209c008806500b21ee2001c0d904b60234001802b0089012e31d863903161b3c0344045801e06b40b8806d057100ae04e802b006f03bc013402b813a14142a7801f80ee3cca001c0d904b6023404e800f00d6141402f801f0006153c03b802b002e047c01ac4850c21005e2a7823b0b0e005c17f83050bfe1ab4327829501ae3874700823d191d005e2a780771d121f5c77583df0cfe041c35782bd0c36005c110834f052a035c6038312805702742a7823b0a0a003c0a8832d009a3a3403d867f1cae3bac15e861b1fb6047c118801701c6161c1a78221062600d409d802b03ea067c0908bb903822eca01ac35117d100ae09d81f5012e04845df84af17e1000e00f800f04b6027406c808d00d6141402f8003023e09241a1811f0c72027428280270ae602bc37d830905fe17dc72b82a70646026c0c580451c55000e31c801f001e096c04e80d9011a01ac282805f01c6037c2c38027005600d408c800b027e012c0018cbd006e378a025cc61182e00de1af80f9015a290a001c23d0532336c65c8dc11bf6222412083430e7a36dc0f28002806b30f46b9823d1afd00ae007809d011a017c0c58151006a0424118401f813a01ac0db8551003e038c2c38e7d00c60bfc2ff8026803f027413e800f04b60364046806b0a0a017c08f824904820d0c21680711d5e02ac00f819f025e020401b805500b60c3c02581b3051a34945f38c4f1b8e36f40158db4803f027408f8eaf015610b4097808106ae007c0b7818b097e1e0c16d8dce825f011415086cf037609ba038c07110ca009a038c25b013a01ac046800f01b2141402f811f0482067c085802707ba1fec038406b813a164404e825b011a06b406c800f02e203c40b9806b031a04bc72d8f4f02c202fc746818b006a009c1838573021309241a180af0df63ffc08481410d1104be04e812f02a208b42b988cf02b90636071809d030b39f42fe802683032d245038b3715de2a2c0ce80cc82df10243518b010c4a28ca0b0c5a9085a071c2ee825282bb1ab406b829501aa323c14b8e1c81b3096c04e80b104b6023406c809d09fe06b40ab81710c72) (q (ReplayFast.packedGroup 6 0x9e19281de804335741278d848037027422f854d06961a9c3b38f511d7a059c0af80b504c1005e000800f05da0bac00b89e9019a28a45388ab71e0e05fc067401780020bb4001800f002e280c5228b49150e006c02789b303e61aa200dc00316922a1c522800f0036280a00fc003148a003c501809d08be006e0ac8b28802f000417282ed001e027400b89f315de28c453b80210036117c572872b15cd006e00082e505da29dc577800f13e602742b8802709fa006c00f803107a20302013caef003228c404e8c45003e267c027827915ca1d140dd8627044d007e518800f13e6007c000402194ee28c400789f3000202740708847133e007e0f980f2802f027400b80e50516323200bc01f06960c3418582ff013a15c400082ed05b2008400b845f0c9e035c09380a6802f007c1a5864f013a13f400f82ff04ee0b6427b82c3069600041768175001e035c0538167203a005c08f8249054a3b6c0098ef88043007c1a5809d0b22000417682d9013a1184064864f01ae32040c98198803f09dc16c809d0ea6007c3fc8ebd02ce005c01384c9013a15c42a7802101ca162a010c32d099e1324265800102ea027401082490bae0a9c1528e770d0a070c23083e6804315c4129813d0446118422f874303a1007e3a9827700020bb416c809d046a08fc11c824103fa002c19682a7054a041c37086bf0da23a34317861b104e07ec2958beb17fa2eb427e823d098a2fba00ecd7105920d5200bc55102210056176800080070004007809d0006005c00e8977140e275c1008021064a002c2b98015103227a407f888313fe030c4fe80ad0a92082c489401d802e000c0008175001e0274176871f02261c3c02389db03a628944c18819019a04d44fc8f3f08b21a943508001013a09ec030800d014a117c3768228802f000c000801f000204e42b58003005600dc38a800b002e29344dd832503e600745608819018e2d1200ec1f3027215ac274801d01fe0bac0a3805705f21d5c3598f76802f00dc38a800b00061294000800f013a15cc00b8eaf1106110c0944017806e1c540058003002e01044cf8775118a265440c89b0808302742b98001027215ac2748041003a015c1998edc80831294007800102ea005c0b680370e2a002c09c84e9013a010440c8aab05760bdc34c8d271a5e140c1a180191a51010601b8715002a002a00bc0370e2a002c00081390ad6000c274809d06960f1c79f8205062a1a4c0208017028a04e42b584e9132a26c417584d71989010604e8f3f006e1c5400585730a9e000c2528041031226bc23b801906420cfa020c09d1e7e1a4c01b871500160d2c1028573000204e42b584e900ae28a404e8883156e214455a40378056000409c856b00061294007809d03a602445ab8573006e0334020800b02862d040218aef1e7e220c0c48b3708ee18e40c5814f1afd010e000800f0006074c25280910ad602740158b57006e0334020800b0ae62924769876b0ebe3b14441813e80830cb440c83c7048d00de09c856b09d202ec02b84ab15dd00ae00184a50002003c37b870b068e009c0e98091003a058c06688191681007e17680790455005e02b809f157100562528011800205d4188809c800700ac00f80010022005400b8003013a15442528175166e009400580270cea15cc2fe858f1106118407186390316143c0a780371086124c70c4025804a0272015c0010022005400b8003013a1c5400580259da239f43d0883501c60f7c4358590803f00040088015002e000c066809d0e161c545608595157d005e1768328802b000c00a80cd0e3e28a200ac01100020bac00a8a49000200441758015013a1c5452585950e16293200ac317045500460df80110e3e0052008c00f140e00840078a07013a16540f64003813a003c00180110b2a005c007809d002216540018125004201f2008c00f0006044c00781ed140d000e04e884701c61544001859b004d000e000809d024a013c2ca80030d2a0d1c385808311aa0ad2001c001013a031407d855702720274027859516622d5c54780431675000604e80010a9a117c2cd8011004a007c04e80030a0a01f4012801f013a0044000854d08be393c35c4025813a00042a6845f0022163c2af801f000614142848e4f09b2003c5ab8b371692281c5a08347029e1a5423284b11d06218406b86f880431c7c0ad401f8e3e0274000854d08be00442c785730006142472788cf003e035c16e80190e16389c5a69017029e382200fc70b1675004604e800108be0d9c38582671d5e21a2001c09d1c360006001809d04b60234179801f04fa000428485051e9e0044010811f048210b4012809d1d1a009a012c5090ae60b341a580890b810086179809d0a0a142407180df0b0e16240108025048200d41668026804302742c4858701c60bcc28285091e9e023402a8155033e052c0158049037a0082015c23b013a00ac0138e8d009a01dc03d861901ed0096179809d011a01540d4810d004a08d41198877037a00ac0138e8d00f6186430d80a28057328412f8f3f1f4a3b8a012c253059a0a8c026802680230274284808d00aa0bcc03780110f6e1b0416940018006007c04e827d04b6019c04e808d00aa03b466e805d05e6396c00087bd022e10b405f4001813a0234179805519ba396c043887701da00ac022809d0082) (ReplayFast.packedGroup 5 0x27427b84fd001e00fc052802d1682062c1b9402d80f211641a987c50ebe2114017402b802600aa011c24d0041001e009800c800b004c006809d09fa13dc1bb85db000e03ac42f82810b96167c2de837900463b542d28701002600040188035010200dc03a8179043e1ddc7558833006600b466080051c4900ce26c8033000a325c2638cba800b083c12e81e1015203f4002403781d602042ed85a5007631dc12e81e1038230da01ac09d09fa000401a8213049600dc26380390802063a01cc4c702ee303201bcc11080231ba01ac09d09fa000401c83348063004c04e84fd005200ae000800f03a500a66758cef04263062003c09d09fa13dc2e583770bbe217c07585a50e02004c000800f019a074c003802919de084c3484029800e217c67540218026027427b84fd0002008438085a510be176c76a800d04d200ac627817b053200a2015c213181e100462a4021813a13f4010802b1aba356416382251ac20f4c6ad402b8042027427e8c3100623572010c013013a13dc27e85710002003c010803701c200ac0064021804200340708001001e00ae09181d31cfa18e2010c00102ea003c01081d30056281c5a0808301f2012c3c48c4d02fa348a015c00f00020b5c0fc8a1480430004007809d0e7206d2009c09d09ee13f4000800f002e004c128824f0056008401a8701006e0b740dd819703f2283a01bcc4f1b7a05f411e8d250053131c6e34021813a13f427b80170026093c01582490482094400c802906d2008201ac36b013900860108c3100630b246ac402b813a117c2c48035003b1c7c0f640138e3e00dc04e84fd09ee00ac0188073003208ec2b8800102ea007401c8f051a3e004c235841f0f79004e0008175001e004c0734039807236140ed826b098e35f201cc18702fa341c671826b098e341201bc09d09fa13dc015803100e600640008175001e00742e5804f017a246405b812d1df50076039811f098e00dc0be801c806f34e41648d308063006404e845f01c600c44238e7d0d9e18ec31c808e8063027422f80190002003c01b8031036900de04e858908be006400081750e2a002c16780770656095c1038e9c8063027422f8443000205d4007817d06da068c042805f01f21504330852910fd00ae04e84fd003213dc000800f0056117c07280e30b1230ec38a800b059e39f462f836f036900ae04e84fd0032005c27b800102ea003c0158dcb1ac2314c16e81a301ba33640708d61000205d404e80310072210c0ee80f11a5100ae04e84fd003213dc1268c750056065c0278ed10d9e18ec6424031801e27fa015c09d09fa006463a82dd187600040ba800f0345))) (q (q (ReplayFast.packedGroup 4 0x2cf4007833103f2297400b8b7f10ea2a6a006c5e900a50026002800300022e441388090800f280c5228b4916663c1c5434005813a15c400280070b1a153c00e4007800e001417d40078002003c00681d3000e00140ba809d08c200240958103019233b2006c00505620272003c005013a15c400383d101c6211a003c0070013082404e4007865e005c000800f001a008400380090046035c177801a801b000400280c9002e003c00680131682008c07c82ef1e9e36fa009c001001e005c0034005813a13f427b8013000a117c0718589004e211c000800f03a6005c006809d0042001c1f7803d0059009e04e84f70026001400b80df000205d4007802703a604ac0818021000e332450380cb1515009e04e8013000a005c22f800d01c6039427b84fd000205d42e58e7d0c7218ec150802701160bda013c40304d9001e0e980070041008e5038a49168226dc0138aee8043074c1328b368013074c0038a07149236ec5454007839e07844c188751325001604e80050a9a3232002c017013a00141e08638800b02742b887390046001c002802100260004007802b03a60274009824f09ee13f40008175005e0bdc0f38c9f001200a416b8182805f05d4177812b020600a2016c00114922d044db818b01f202b4080816880570014003802b0026) (ReplayFast.packedGroup 3 0x1c142c785731699004e0028003001e004c04e80070aa2003400081750a1e1184387858f0ae6287a00bc71f14c9004e00380050006027400a87190026299453387110b2a29a2009c00103f200140018319046e1f0c42e871f0bcd003600b800700ce00040648013001a357c00080c9000a000c127824d1b1630e438c801905c62e7c1e18d6e80270274003806700020324002800316662d2416e8a87003e19141e888cf1c45003600081f9000a000c00786c6800f00140018001001e001c004c2c503f207fc4bf4007800a000c0078007002600140018001001e0024006897e8013005c19c871f0011004e0008003000a)) (q (ReplayFast.packedGroup 2 0xc00b4007800e002c38f800b000a000c1f64007800e0494012400b800e003440c802500150036001800503da2d22005c003000a26cc007800100122d24522809d0e162d342b98b33110621445944007802600140018007001600445a6870b1691001e009809d000e15440068005000600040ba850f08c2) (ReplayFast.packedGroup 1 0xb0e3e002c00a800d001e00040018005000e002450e8b8710ea2a82006c00b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25108 : (runProg 6 (evenMask 217) (s25108,get4 s25108 0) p25108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h60 h64 h72 h80 h84 h88 h103 h120 h124
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z790,(R Z5261 u96 96),Z790,Z790⟩,⟨Z1940,Z6682,Z1940,Z1940⟩,⟨(R u113 Z2613 113),Z7764,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4107 u120 120),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1307,(R (R Z5533 u87 87) u96 96),Z1307,Z1307⟩,⟨Z2160,Z6865,Z2160,Z2160⟩,Z2989⟩,⟨⟨Z472,Z4671,Z472,Z472⟩,⟨(R u93 Z1485 93),Z5678,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2277,Z7254,Z2277,Z2277⟩,(R Z3261 u128 128)⟩,⟨⟨Z573,Z5068,Z573,Z573⟩,⟨Z1765,(R (R Z5819 u103 103) u120 120),Z1765,Z1765⟩,⟨(R u64 Z2454 64),(R Z7457 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z923 84),(R Z5303 u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1969,Z6759,Z1969,Z1969⟩,⟨Z2734,Z7798,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),(R Z4239 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1352,(R (R Z5573 u87 87) u120 120),Z1352,Z1352⟩,⟨Z2187,(R Z6938 u80 80),Z2187,Z2187⟩,Z3038⟩,⟨⟨Z502,Z4731,Z502,Z502⟩,⟨(R u29 Z1506 29),(R (R Z5713 u96 96) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2312 45),Z7329,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z601,Z5129,Z601,Z601⟩,⟨Z1824,(R Z5859 u120 120),Z1824,Z1824⟩,⟨(R u113 Z2507 113),Z7514,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R (R Z5456 u86 86) u96 96) u103 103),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2003,(R Z6790 u80 80),Z2003,Z2003⟩,⟨Z2795,Z7844,Z2795,Z2795⟩⟩,⟨⟨(R Z298 u86 86),(R Z4519 u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1383,(R Z5607 u96 96),Z1383,Z1383⟩,⟨Z2220,Z7010,Z2220,Z2220⟩,(R u60 Z3061 60)⟩,⟨⟨Z533,(R Z4972 u87 87),Z533,Z533⟩,⟨(R u29 Z1566 29),(R (R Z5734 u96 96) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z7378,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩,⟨⟨Z682,Z5158,Z682,Z682⟩,⟨Z1840,Z6283,Z1840,Z1840⟩,⟨(R u49 Z2524 49),Z7692,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),(R Z5492 u86 86),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u72 Z2074 72),Z6843,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R Z2863 u24 24)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4552 u96 96),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1419,Z5652,Z1419,Z1419⟩,⟨(R u60 Z2248 60),Z7180,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z555,(R Z5010 u96 96),Z555,Z555⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5770 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2383 45),(R Z7438 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3454⟩,⟨⟨Z745,(R (R Z5227 u87 87) u103 103),Z745,Z745⟩,⟨Z1862,(R Z6344 u80 80),Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z7735,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z799 u8 8),(R Z5266 u96 96),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1948,Z6714,Z1948,Z1948⟩,⟨(R u60 Z2645 60),Z7772,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u72 Z178 72),Z4124,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1318,(R (R Z5537 u87 87) u96 96),Z1318,Z1318⟩,⟨Z2171,Z6874,Z2171,Z2171⟩,(R Z2993 u124 124)⟩,⟨⟨Z485,Z4691,Z485,Z485⟩,⟨(R u93 Z1489 93),(R Z5689 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2286,Z7269,Z2286,Z2286⟩,(R u64 Z3268 64)⟩,⟨⟨Z577,(R (R Z5098 u86 86) u120 120),Z577,Z577⟩,⟨Z1789,(R (R Z5828 u103 103) u120 120),Z1789,Z1789⟩,⟨Z2472,(R Z7466 u80 80),Z2472,Z2472⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z953,(R (R Z5432 u86 86) u96 96),Z953,Z953⟩,⟨Z1974,Z6774,Z1974,Z1974⟩,⟨Z2754,Z7805,Z2754,Z2754⟩⟩,⟨⟨Z256,(R (R Z4355 u86 86) u120 120),Z256,Z256⟩,⟨Z1356,(R Z5586 u87 87),Z1356,Z1356⟩,⟨Z2197,(R Z6944 u80 80),Z2197,Z2197⟩,(R Z3046 u124 124)⟩,⟨⟨Z507,Z4911,Z507,Z507⟩,⟨(R u29 Z1510 29),(R Z5719 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2316 109),Z7347,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3319⟩,⟨⟨(R Z612 u80 80),Z5137,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1828,(R Z5871 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2511 113),Z7540,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3569⟩⟩,⟨⟨⟨Z87,Z3860,Z87,Z87⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z5460 u86 86) u96 96) u120 120),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2033,Z6809,Z2033,Z2033⟩,Z2806⟩,⟨⟨Z316,(R Z4531 u96 96),Z316,Z316⟩,⟨Z1403,Z5619,Z1403,Z1403⟩,⟨Z2225,(R Z7038 u80 80),Z2225,Z2225⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨Z539,Z4981,Z539,Z539⟩,⟨(R u93 Z1591 93),(R (R Z5739 u96 96) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),Z7390,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3385⟩,⟨⟨Z694,Z5173,Z694,Z694⟩,⟨Z1849,(R Z6310 u80 80),Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z7698,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R Z5498 u86 86),Z1167,Z1167⟩,⟨(R u109 Z2116 109),Z6848,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u1 Z408 1),Z4588,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1426 60),(R Z5656 u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2252 60),(R Z7192 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3158⟩,⟨⟨Z559,Z5036,Z559,Z559⟩,⟨Z1735,(R Z5779 u120 120),Z1735,Z1735⟩,⟨(R u45 Z2394 45),(R Z7442 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3460⟩,⟨⟨(R Z771 u80 80),(R Z5236 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1867,Z6526,Z1867,Z1867⟩,⟨(R u49 Z2578 49),Z7739,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5281 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1954,Z6722,Z1954,Z1954⟩,⟨(R (R Z2675 u120 120) u124 124),Z7777,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R Z4174 u120 120),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1327,(R (R Z5547 u87 87) u120 120),Z1327,Z1327⟩,⟨Z2177,Z6899,Z2177,Z2177⟩,(R Z2998 u124 124)⟩,⟨⟨Z491,(R Z4695 u120 120),Z491,Z491⟩,⟨(R u93 Z1495 93),Z5701,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),(R Z7300 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u64 Z3273 64)⟩,⟨⟨Z581,(R (R Z5104 u87 87) u96 96),Z581,Z581⟩,⟨Z1815,(R Z5839 u120 120),Z1815,Z1815⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7472 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),(R (R Z5443 u86 86) u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1984,(R Z6782 u80 80),Z1984,Z1984⟩,⟨Z2777,Z7818,Z2777,Z2777⟩⟩,⟨⟨(R Z270 u8 8),(R Z4455 u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1360,Z5597,Z1360,Z1360⟩,⟨Z2210,Z6986,Z2210,Z2210⟩,(R Z3050 u124 124)⟩,⟨⟨Z511,(R Z4926 u96 96),Z511,Z511⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5724 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u109 Z2320 109),Z7356,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3328⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5141 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1832,(R Z6044 u80 80),Z1832,Z1832⟩,⟨(R u113 Z2515 113),Z7544,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z5472 u86 86),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2042,Z6832,Z2042,Z2042⟩,(R (R (R Z2838 u87 87) u103 103) u120 120)⟩,⟨⟨(R u72 Z328 72),(R (R Z4538 u96 96) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1409,(R (R Z5628 u103 103) u120 120),Z1409,Z1409⟩,⟨Z2236,(R Z7075 u80 80),Z2236,Z2236⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z544,Z4992,Z544,Z544⟩,⟨(R u64 Z1625 64),(R Z5745 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2359 109),(R Z7409 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3422⟩,⟨⟨(R Z718 u80 80),(R Z5183 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1853,(R Z6316 u80 80),Z1853,Z1853⟩,⟨(R u113 Z2549 113),Z7715,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3644⟩⟩,⟨⟨⟨Z139,(R Z4079 u96 96),Z139,Z139⟩,⟨Z1254,(R (R Z5510 u87 87) u96 96),Z1254,Z1254⟩,⟨Z2138,Z6853,Z2138,Z2138⟩,(R u60 Z2950 60)⟩,⟨⟨(R u65 Z434 65),(R Z4607 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1442,(R Z5661 u96 96),Z1442,Z1442⟩,⟨(R u60 Z2258 60),(R Z7197 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R Z3207 u128 128)⟩,⟨⟨Z563,(R Z5052 u120 120),Z563,Z563⟩,⟨Z1754,Z5788,Z1754,Z1754⟩,⟨(R u109 Z2409 109),(R Z7447 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3465⟩,⟨⟨Z776,Z5245,Z776,Z776⟩,⟨(R u109 Z1905 109),Z6586,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),Z7745,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5294 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,(R Z6749 u80 80),Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z7788,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4211 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1345,(R (R Z5565 u87 87) u103 103),Z1345,Z1345⟩,⟨Z2183,Z6929,Z2183,Z2183⟩,(R u60 Z3009 60)⟩,⟨⟨Z498,(R Z4716 u120 120),Z498,Z498⟩,⟨(R u29 Z1502 29),(R (R Z5709 u96 96) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2304 45),(R Z7305 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z585,Z5122,Z585,Z585⟩,⟨Z1820,(R Z5853 u120 120),Z1820,Z1820⟩,⟨(R u49 Z2497 49),(R Z7481 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z5452 u86 86),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1998,(R Z6786 u80 80),Z1998,Z1998⟩,⟨(R (R Z2784 u86 86) u120 120),Z7834,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4499 u120 120),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1375,(R Z5601 u96 96),Z1375,Z1375⟩,⟨Z2214,Z6996,Z2214,Z2214⟩,(R u60 Z3056 60)⟩,⟨⟨Z519,(R Z4933 u120 120),Z519,Z519⟩,⟨(R u29 Z1556 29),(R (R Z5730 u96 96) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,Z7371,Z2329,Z2329⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5146 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1836,Z6218,Z1836,Z1836⟩,⟨(R u113 Z2519 113),Z7609,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1101,(R (R Z5486 u86 86) u103 103),Z1101,Z1101⟩,⟨(R Z2055 u8 8),Z6839,(R Z2055 u8 8),(R Z2055 u8 8)⟩,Z2846⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4547 u96 96),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1413,(R Z5639 u120 120),Z1413,Z1413⟩,⟨Z2242,Z7122,Z2242,Z2242⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z548,(R (R Z5004 u96 96) u103 103),Z548,Z548⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5752 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),(R Z7434 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3434⟩,⟨⟨Z722,(R Z5213 u86 86),Z722,Z722⟩,⟨Z1857,(R Z6334 u80 80),Z1857,Z1857⟩,⟨(R u113 Z2553 113),Z7724,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3652⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4088,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1286 93),(R Z5522 u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z6860,Z2156,Z2156⟩,(R u60 Z2962 60)⟩,⟨⟨Z455,Z4651,Z455,Z455⟩,⟨(R u29 Z1473 29),Z5667,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2270,Z7240,Z2270,Z2270⟩,Z3237⟩,⟨⟨Z567,Z5063,Z567,Z567⟩,⟨Z1760,(R Z5807 u120 120),Z1760,Z1760⟩,⟨(R u109 Z2421 109),(R Z7453 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3489⟩,⟨⟨Z783,(R Z5254 u120 120),Z783,Z783⟩,⟨Z1925,Z6617,Z1925,Z1925⟩,⟨(R u113 Z2603 113),Z7750,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z793,(R Z5262 u96 96),Z793,Z793⟩,⟨Z1943,Z6683,Z1943,Z1943⟩,⟨(R u113 Z2614 113),Z7769,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4108 u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1309,(R (R (R Z5534 u87 87) u96 96) u103 103),Z1309,Z1309⟩,⟨Z2162,Z6869,Z2162,Z2162⟩,Z2990⟩,⟨⟨Z475,(R Z4679 u120 120),Z475,Z475⟩,⟨(R u93 Z1486 93),(R Z5681 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2279,Z7257,Z2279,Z2279⟩,Z3263⟩,⟨⟨Z574,(R Z5069 u120 120),Z574,Z574⟩,⟨Z1770,(R Z5821 u103 103),Z1770,Z1770⟩,⟨(R u64 Z2455 64),(R Z7459 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R u84 Z924 84),(R Z5308 u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1971,Z6766,Z1971,Z1971⟩,⟨Z2748,Z7799,Z2748,Z2748⟩⟩,⟨⟨Z244,(R Z4240 u120 120),Z244,Z244⟩,⟨Z1353,(R Z5576 u87 87),Z1353,Z1353⟩,⟨Z2188,(R Z6939 u80 80),Z2188,Z2188⟩,Z3042⟩,⟨⟨Z503,Z4732,Z503,Z503⟩,⟨(R u29 Z1507 29),(R Z5715 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),Z7343,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3284 64)⟩,⟨⟨Z606,(R Z5130 u103 103),Z606,Z606⟩,⟨Z1825,(R Z5864 u120 120),Z1825,Z1825⟩,⟨(R u113 Z2508 113),Z7523,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1024 84),(R (R Z5457 u86 86) u96 96),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2030,(R Z6791 u80 80),Z2030,Z2030⟩,⟨Z2796,Z7846,Z2796,Z2796⟩⟩,⟨⟨Z300,(R (R Z4523 u96 96) u103 103),Z300,Z300⟩,⟨Z1396,(R Z5613 u120 120),Z1396,Z1396⟩,⟨Z2222,Z7017,Z2222,Z2222⟩,(R u60 Z3062 60)⟩,⟨⟨Z534,(R Z4973 u87 87),Z534,Z534⟩,⟨(R u29 Z1567 29),(R Z5736 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2335 45),Z7379,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3357⟩,⟨⟨Z686,(R Z5161 u120 120),Z686,Z686⟩,⟨Z1845,(R Z6298 u80 80),Z1845,Z1845⟩,⟨(R u49 Z2525 49),Z7693,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1119 u24 24),(R Z5493 u86 86),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2083,Z6844,Z2083,Z2083⟩,Z2893⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4574 u120 120),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u60 Z1420 60),(R Z5653 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2249,Z7182,Z2249,Z2249⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z556,(R Z5011 u96 96),Z556,Z556⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5773,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2384 45),(R Z7439 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3455⟩,⟨⟨Z747,(R Z5229 u87 87),Z747,Z747⟩,⟨Z1864,Z6370,Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z7736,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z802 u8 8),(R Z5267 u96 96),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1949,Z6715,Z1949,Z1949⟩,⟨(R Z2651 u20 20),Z7773,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4147 u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1321,(R (R (R Z5538 u87 87) u96 96) u120 120),Z1321,Z1321⟩,⟨Z2173,Z6875,Z2173,Z2173⟩,(R Z2994 u124 124)⟩,⟨⟨Z486,Z4692,Z486,Z486⟩,⟨(R u93 Z1491 93),Z5693,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2290,Z7284,Z2290,Z2290⟩,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z578,(R Z5100 u86 86),Z578,Z578⟩,⟨(R Z1812 u103 103),(R (R Z5833 u103 103) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2483 u80 80),(R Z7468 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,(R Z5434 u86 86),Z954,Z954⟩,⟨Z1976,Z6775,Z1976,Z1976⟩,⟨Z2757,Z7809,Z2757,Z2757⟩⟩,⟨⟨Z264,(R (R Z4379 u87 87) u96 96),Z264,Z264⟩,⟨Z1357,(R Z5587 u96 96),Z1357,Z1357⟩,⟨Z2198,Z6951,Z2198,Z2198⟩,(R Z3047 u124 124)⟩,⟨⟨Z508,Z4916,Z508,Z508⟩,⟨(R u93 Z1532 93),(R Z5720 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2317 109),Z7349,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩,⟨⟨(R Z613 u80 80),(R Z5138 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1829,Z5927,Z1829,Z1829⟩,⟨(R u113 Z2512 113),Z7541,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u84 Z1030 84),(R (R Z5462 u86 86) u96 96),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2035,Z6810,Z2035,Z2035⟩,Z2807⟩,⟨⟨Z320,(R Z4534 u96 96),Z320,Z320⟩,⟨Z1406,(R Z5621 u120 120),Z1406,Z1406⟩,⟨Z2231,(R Z7071 u80 80),Z2231,Z2231⟩,(R u60 Z3066 60)⟩,⟨⟨Z541,Z4986,Z541,Z541⟩,⟨(R u93 Z1592 93),(R Z5741 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),(R Z7400 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3405⟩,⟨⟨Z695,(R Z5174 u120 120),Z695,Z695⟩,⟨Z1850,(R Z6311 u80 80),Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z7706,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1169 u24 24),(R (R Z5499 u86 86) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2122 109),Z6849,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u1 Z414 1),Z4595,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1429 60),(R Z5657 u96 96),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2254 60),(R Z7194 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u64 Z3169 64)⟩,⟨⟨Z560,Z5037,Z560,Z560⟩,⟨Z1736,Z5781,Z1736,Z1736⟩,⟨(R u45 Z2395 45),(R Z7444 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3462⟩,⟨⟨(R Z772 u80 80),Z5240,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1869,Z6546,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z7741,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5283,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1957,Z6723,Z1957,Z1957⟩,⟨Z2681,Z7780,Z2681,Z2681⟩⟩,⟨⟨(R u84 Z187 84),(R Z4175 u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1328,(R Z5550 u87 87),Z1328,Z1328⟩,⟨Z2178,Z6901,Z2178,Z2178⟩,Z2999⟩,⟨⟨Z492,(R Z4696 u120 120),Z492,Z492⟩,⟨(R u93 Z1499 93),(R Z5703 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2298 45),(R Z7301 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 Z3274 64)⟩,⟨⟨Z582,(R (R Z5111 u87 87) u120 120),Z582,Z582⟩,⟨(R Z1817 u103 103),(R Z5843 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z7475 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z970 84),(R Z5445 u86 86),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1987,(R Z6783 u80 80),Z1987,Z1987⟩,⟨(R Z2781 u120 120),Z7819,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4471 u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1365,(R Z5598 u96 96),Z1365,Z1365⟩,⟨Z2211,Z6987,Z2211,Z2211⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨Z512,Z4927,Z512,Z512⟩,⟨Z1553,(R (R Z5726 u96 96) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2321 109),Z7359,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3333⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5142 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1833,Z6086,Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z7559,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1039 84),(R (R Z5473 u86 86) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2044,Z6833,Z2044,Z2044⟩,(R (R Z2839 u87 87) u103 103)⟩,⟨⟨(R u72 Z331 72),(R (R Z4539 u96 96) u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1410,(R Z5631 u103 103),Z1410,Z1410⟩,⟨Z2237,(R Z7078 u80 80),Z2237,Z2237⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z545,Z4997,Z545,Z545⟩,⟨(R Z1627 u24 24),(R Z5746 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2360 109),(R Z7412 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3427⟩,⟨⟨(R Z719 u80 80),(R Z5188 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1854,(R Z6322 u80 80),Z1854,Z1854⟩,⟨(R u113 Z2550 113),Z7716,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3645⟩⟩,⟨⟨⟨Z141,(R Z4080 u96 96),Z141,Z141⟩,⟨(R u29 Z1255 29),(R (R Z5517 u87 87) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2146,Z6856,Z2146,Z2146⟩,(R u60 Z2958 60)⟩,⟨⟨(R u65 Z441 65),(R Z4627 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1447 84),(R Z5662 u96 96),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u60 Z2261 60),(R Z7199 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R Z3208 u128 128)⟩,⟨⟨Z564,(R Z5053 u120 120),Z564,Z564⟩,⟨Z1755,(R Z5798 u120 120),Z1755,Z1755⟩,⟨(R u109 Z2411 109),(R Z7448 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3467⟩,⟨⟨Z778,(R Z5247 u96 96),Z778,Z778⟩,⟨(R u109 Z1906 109),Z6589,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),Z7746,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,Z5296,Z883,Z883⟩,⟨Z1963,Z6753,Z1963,Z1963⟩,⟨(R u113 Z2714 113),Z7789,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4212 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,(R Z5566 u87 87),Z1347,Z1347⟩,⟨Z2184,(R Z6935 u80 80),Z2184,Z2184⟩,Z3015⟩,⟨⟨Z499,(R Z4718 u120 120),Z499,Z499⟩,⟨(R u29 Z1503 29),(R Z5710 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),Z7312,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3279 64)⟩,⟨⟨Z588,(R Z5123 u120 120),Z588,Z588⟩,⟨Z1821,Z5855,Z1821,Z1821⟩,⟨(R u49 Z2498 49),(R Z7484 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1019 84),(R Z5453 u86 86),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1999,(R Z6787 u80 80),Z1999,Z1999⟩,⟨(R (R Z2786 u86 86) u120 120),Z7835,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4512,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1377,(R Z5603 u96 96),Z1377,Z1377⟩,⟨Z2217,Z7001,Z2217,Z2217⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z521,(R (R Z4968 u87 87) u96 96),Z521,Z521⟩,⟨(R u29 Z1557 29),(R (R Z5731 u96 96) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),Z7372,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3341⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5147 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1837,Z6223,Z1837,Z1837⟩,⟨(R u113 Z2521 113),Z7625,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1112,(R (R Z5487 u86 86) u103 103),Z1112,Z1112⟩,⟨Z2067,Z6840,Z2067,Z2067⟩,(R u64 Z2851 64)⟩,⟨⟨(R u72 Z383 72),(R Z4548 u96 96),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1414,(R Z5643 u120 120),Z1414,Z1414⟩,⟨Z2244,Z7132,Z2244,Z2244⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z550,(R Z5005 u96 96),Z550,Z550⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5760,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2364 109),(R Z7435 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3439⟩,⟨⟨Z724,(R (R Z5218 u86 86) u120 120),Z724,Z724⟩,⟨Z1858,(R Z6341 u80 80),Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z7725,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3653⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4092 u103 103),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1287 93),(R (R Z5528 u87 87) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,Z6861,Z2157,Z2157⟩,Z2965⟩,⟨⟨Z459,(R Z4659 u120 120),Z459,Z459⟩,⟨(R u29 Z1479 29),(R Z5668 u120 120),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2272,Z7241,Z2272,Z2272⟩,(R Z3258 u128 128)⟩,⟨⟨Z568,Z5064,Z568,Z568⟩,⟨Z1761,(R Z5812 u120 120),Z1761,Z1761⟩,⟨(R u109 Z2424 109),(R Z7454 u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3491⟩,⟨⟨Z784,(R Z5258 u96 96),Z784,Z784⟩,⟨Z1928,Z6619,Z1928,Z1928⟩,⟨(R u113 Z2604 113),Z7754,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z796,(R Z5263 u96 96),Z796,Z796⟩,⟨Z1945,Z6684,Z1945,Z1945⟩,⟨(R u113 Z2615 113),Z7770,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4115,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1315,(R (R Z5535 u87 87) u96 96),Z1315,Z1315⟩,⟨Z2164,Z6871,Z2164,Z2164⟩,Z2991⟩,⟨⟨Z478,(R Z4680 u120 120),Z478,Z478⟩,⟨(R u93 Z1487 93),(R (R Z5683 u103 103) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2281,Z7259,Z2281,Z2281⟩,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z575,(R (R Z5091 u86 86) u96 96),Z575,Z575⟩,⟨Z1787,(R Z5823 u103 103),Z1787,Z1787⟩,⟨Z2457,(R Z7462 u80 80),Z2457,Z2457⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z934 u86 86),(R Z5309 u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1972,Z6770,Z1972,Z1972⟩,⟨Z2749,Z7803,Z2749,Z2749⟩⟩,⟨⟨Z247,Z4251,Z247,Z247⟩,⟨Z1354,(R (R Z5577 u87 87) u120 120),Z1354,Z1354⟩,⟨Z2189,(R Z6941 u80 80),Z2189,Z2189⟩,Z3043⟩,⟨⟨Z504,Z4904,Z504,Z504⟩,⟨(R u29 Z1508 29),(R Z5716 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),Z7345,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩,⟨⟨Z607,Z5132,Z607,Z607⟩,⟨Z1826,(R Z5865 u120 120),Z1826,Z1826⟩,⟨(R u113 Z2509 113),Z7531,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z5458 u86 86) u96 96),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z2031,Z6798,Z2031,Z2031⟩,Z2797⟩,⟨⟨Z314,(R (R Z4524 u96 96) u103 103),Z314,Z314⟩,⟨Z1400,Z5616,Z1400,Z1400⟩,⟨Z2223,Z7029,Z2223,Z2223⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨Z536,Z4979,Z536,Z536⟩,⟨(R u29 Z1568 29),(R Z5737 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2336 45),Z7381,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3359⟩,⟨⟨Z692,Z5163,Z692,Z692⟩,⟨Z1846,(R Z6305 u80 80),Z1846,Z1846⟩,⟨(R u49 Z2526 49),Z7694,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1160,(R (R Z5495 u86 86) u120 120),Z1160,Z1160⟩,⟨(R u45 Z2084 45),Z6845,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4576 u120 120),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u60 Z1423 60),(R Z5654 u96 96),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2250 60),Z7183,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z557,Z5016,Z557,Z557⟩,⟨Z1712,(R Z5775 u120 120),Z1712,Z1712⟩,⟨(R u45 Z2386 45),(R Z7440 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3456⟩,⟨⟨Z748,(R (R Z5231 u87 87) u120 120),Z748,Z748⟩,⟨Z1865,Z6372,Z1865,Z1865⟩,⟨Z2575,Z7737,Z2575,Z2575⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z803 u8 8),(R Z5273 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1951,(R Z6716 u80 80),Z1951,Z1951⟩,⟨(R u84 Z2664 84),Z7774,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R Z4148 u96 96),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1322,(R (R Z5540 u87 87) u96 96),Z1322,Z1322⟩,⟨Z2174,Z6876,Z2174,Z2174⟩,(R Z2995 u124 124)⟩,⟨⟨Z488,(R Z4693 u120 120),Z488,Z488⟩,⟨(R u93 Z1492 93),(R Z5694 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2291 u124 124),Z7285,(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z579,(R Z5101 u86 86),Z579,Z579⟩,⟨(R Z1813 u103 103),(R (R Z5834 u103 103) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7469 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z957 u20 20),(R (R Z5439 u86 86) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1978,Z6776,Z1978,Z1978⟩,⟨Z2759,Z7810,Z2759,Z2759⟩⟩,⟨⟨Z267,(R Z4427 u96 96),Z267,Z267⟩,⟨Z1358,Z5593,Z1358,Z1358⟩,⟨Z2205,Z6982,Z2205,Z2205⟩,(R Z3048 u124 124)⟩,⟨⟨Z509,(R Z4917 u120 120),Z509,Z509⟩,⟨(R u93 Z1533 93),(R (R Z5721 u96 96) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2318 109),Z7350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3325⟩,⟨⟨(R Z616 u80 80),(R Z5139 u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1830,Z6006,Z1830,Z1830⟩,⟨(R u113 Z2513 113),Z7542,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5463 u86 86) u96 96),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z2036,Z6829,Z2036,Z2036⟩,(R (R (R Z2836 u87 87) u103 103) u120 120)⟩,⟨⟨(R Z322 u8 8),(R Z4535 u96 96),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1407,Z5623,Z1407,Z1407⟩,⟨Z2233,(R Z7072 u80 80),Z2233,Z2233⟩,(R u60 Z3067 60)⟩,⟨⟨Z542,(R Z4987 u120 120),Z542,Z542⟩,⟨(R u93 Z1595 93),(R Z5742 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2357 109),(R Z7403 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3413⟩,⟨⟨Z696,(R Z5179 u120 120),Z696,Z696⟩,⟨Z1851,(R Z6312 u80 80),Z1851,Z1851⟩,⟨(R u49 Z2531 49),Z7707,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1170 u24 24),(R (R Z5504 u86 86) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2133,Z6850,Z2133,Z2133⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z415 1),Z4596,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u60 Z1432 60),(R Z5658 u96 96),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2256 60),(R Z7195 u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3183⟩,⟨⟨Z561,(R Z5038 u120 120),Z561,Z561⟩,⟨Z1749,(R Z5784 u120 120),Z1749,Z1749⟩,⟨(R u45 Z2396 45),(R Z7445 u80 80),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3463⟩,⟨⟨(R Z773 u80 80),Z5241,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1870,Z6559,Z1870,Z1870⟩,⟨(R u49 Z2587 49),Z7742,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5288 u103 103) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1960,Z6725,Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z7782,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4176 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,(R Z5558 u87 87),Z1330,Z1330⟩,⟨Z2180,(R Z6902 u80 80),Z2180,Z2180⟩,(R u60 Z3005 60)⟩,⟨⟨Z496,(R Z4714 u120 120),Z496,Z496⟩,⟨Z1500,(R Z5704 u120 120),Z1500,Z1500⟩,⟨(R u45 Z2299 45),(R Z7302 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z583,(R Z5116 u96 96),Z583,Z583⟩,⟨Z1818,(R Z5848 u120 120),Z1818,Z1818⟩,⟨(R u49 Z2490 49),(R Z7477 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z971 84),(R Z5448 u86 86),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1995,(R Z6784 u80 80),Z1995,Z1995⟩,⟨(R (R Z2782 u86 86) u120 120),Z7825,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4491,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1368,(R Z5599 u96 96),Z1368,Z1368⟩,⟨Z2212,Z6989,Z2212,Z2212⟩,(R u60 Z3054 60)⟩,⟨⟨Z516,(R Z4929 u103 103),Z516,Z516⟩,⟨(R u29 Z1554 29),(R (R Z5727 u96 96) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),Z7362,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3335⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5143 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1834,(R Z6110 u80 80),Z1834,Z1834⟩,⟨(R u113 Z2517 113),Z7580,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),(R (R Z5483 u86 86) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2052 u8 8),Z6834,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z2841⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z4540 u96 96) u120 120),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1411,Z5633,Z1411,Z1411⟩,⟨Z2238,(R Z7080 u80 80),Z2238,Z2238⟩,(R u60 Z3072 60)⟩,⟨⟨Z546,(R Z4998 u120 120),Z546,Z546⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5748 u96 96) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2361 109),(R Z7416 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3432⟩,⟨⟨(R Z720 u80 80),(R Z5189 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1855,(R Z6326 u80 80),Z1855,Z1855⟩,⟨(R u113 Z2551 113),Z7718,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩⟩,⟨⟨⟨Z150,Z4081,Z150,Z150⟩,⟨(R u29 Z1266 29),(R Z5520 u87 87),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2150,Z6857,Z2150,Z2150⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z4636 u103 103) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1453 84),Z5663,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 Z2262 60),(R Z7200 u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3209⟩,⟨⟨Z565,(R Z5059 u87 87),Z565,Z565⟩,⟨Z1756,(R Z5803 u120 120),Z1756,Z1756⟩,⟨(R u109 Z2412 109),(R Z7450 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3471⟩,⟨⟨Z780,Z5248,Z780,Z780⟩,⟨(R Z1920 u103 103),Z6611,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),Z7748,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z906 u20 20),(R Z5299 u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1966,Z6756,Z1966,Z1966⟩,⟨(R u113 Z2719 113),Z7792,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4220,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1348,(R (R Z5568 u87 87) u120 120),Z1348,Z1348⟩,⟨Z2185,(R Z6936 u80 80),Z2185,Z2185⟩,Z3018⟩,⟨⟨Z500,(R Z4719 u120 120),Z500,Z500⟩,⟨(R u29 Z1504 29),(R Z5711 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2307 45),Z7317,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z594,Z5125,Z594,Z594⟩,⟨Z1822,Z5856,Z1822,Z1822⟩,⟨(R u49 Z2505 49),(R Z7486 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5454 u86 86) u96 96),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z2001,(R Z6788 u80 80),Z2001,Z2001⟩,⟨Z2787,Z7837,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z288 72),(R Z4515 u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1380,(R (R Z5604 u96 96) u120 120),Z1380,Z1380⟩,⟨Z2218,Z7004,Z2218,Z2218⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z522,(R Z4969 u87 87),Z522,Z522⟩,⟨(R u29 Z1564 29),(R Z5732 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z7374,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5153 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1838,(R Z6235 u80 80),Z1838,Z1838⟩,⟨Z2522,Z7689,Z2522,Z2522⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,(R Z5488 u86 86),Z1114,Z1114⟩,⟨(R u72 Z2069 72),Z6841,(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z2852⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4550 u96 96),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1416,(R Z5648 u120 120),Z1416,Z1416⟩,⟨(R u60 Z2245 60),Z7165,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z551,(R Z5007 u96 96),Z551,Z551⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5764 u103 103) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2365 109),(R Z7436 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3451⟩,⟨⟨Z729,(R Z5220 u86 86),Z729,Z729⟩,⟨Z1859,(R Z6342 u80 80),Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z7733,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3654⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4095,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1292 93),(R Z5531 u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,Z6863,Z2158,Z2158⟩,Z2978⟩,⟨⟨Z460,(R Z4660 u120 120),Z460,Z460⟩,⟨(R u29 Z1483 29),Z5671,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2273,Z7246,Z2273,Z2273⟩,(R Z3259 u128 128)⟩,⟨⟨Z570,(R Z5065 u103 103),Z570,Z570⟩,⟨Z1762,(R Z5813 u120 120),Z1762,Z1762⟩,⟨Z2435,(R Z7455 u80 80),Z2435,Z2435⟩,Z3493⟩,⟨⟨Z787,(R Z5259 u96 96),Z787,Z787⟩,⟨Z1936,Z6666,Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z7760,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z798 u8 8),(R (R Z5264 u96 96) u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1946,Z6694,Z1946,Z1946⟩,⟨(R u113 Z2617 113),Z7771,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4119,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1316,(R (R Z5536 u87 87) u96 96),Z1316,Z1316⟩,⟨Z2165,Z6872,Z2165,Z2165⟩,Z2992⟩,⟨⟨Z483,Z4687,Z483,Z483⟩,⟨(R u93 Z1488 93),(R Z5685 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2283,Z7266,Z2283,Z2283⟩,(R u64 Z3266 64)⟩,⟨⟨Z576,(R Z5093 u86 86),Z576,Z576⟩,⟨Z1788,(R (R Z5824 u103 103) u120 120),Z1788,Z1788⟩,⟨Z2466,(R Z7463 u80 80),Z2466,Z2466⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R (R (R Z5420 u86 86) u87 87) u96 96),Z936,Z936⟩,⟨Z1973,Z6771,Z1973,Z1973⟩,⟨Z2750,Z7804,Z2750,Z2750⟩⟩,⟨⟨Z255,(R (R Z4327 u86 86) u96 96),Z255,Z255⟩,⟨Z1355,(R (R Z5583 u87 87) u120 120),Z1355,Z1355⟩,⟨Z2191,(R Z6942 u80 80),Z2191,Z2191⟩,Z3044⟩,⟨⟨Z505,(R Z4910 u96 96),Z505,Z505⟩,⟨(R u29 Z1509 29),(R (R Z5717 u96 96) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),Z7346,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3318⟩,⟨⟨Z611,(R Z5134 u120 120),Z611,Z611⟩,⟨Z1827,Z5868,Z1827,Z1827⟩,⟨(R u113 Z2510 113),Z7539,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5459 u86 86) u96 96),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2032,Z6800,Z2032,Z2032⟩,Z2803⟩,⟨⟨Z315,(R Z4527 u96 96),Z315,Z315⟩,⟨Z1402,Z5618,Z1402,Z1402⟩,⟨Z2224,Z7032,Z2224,Z2224⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨Z537,(R Z4980 u96 96),Z537,Z537⟩,⟨(R u29 Z1569 29),(R Z5738 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2337 45),Z7389,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3373⟩,⟨⟨Z693,(R (R Z5168 u103 103) u120 120),Z693,Z693⟩,⟨Z1847,(R Z6307 u80 80),Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z7697,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4051,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1165,(R Z5497 u86 86),Z1165,Z1165⟩,⟨(R u109 Z2110 109),Z6846,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4584,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1425,(R (R Z5655 u96 96) u103 103),Z1425,Z1425⟩,⟨Z2251,(R Z7191 u80 80),Z2251,Z2251⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z558,(R Z5017 u120 120),Z558,Z558⟩,⟨Z1723,Z5778,Z1723,Z1723⟩,⟨(R u45 Z2393 45),(R Z7441 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3458⟩,⟨⟨Z750,(R Z5234 u87 87),Z750,Z750⟩,⟨Z1866,Z6503,Z1866,Z1866⟩,⟨(R u49 Z2576 49),Z7738,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5277 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1953,Z6720,Z1953,Z1953⟩,⟨(R u84 Z2670 84),Z7776,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u72 Z185 72),Z4167,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1323,(R (R Z5541 u87 87) u96 96),Z1323,Z1323⟩,⟨Z2176,Z6879,Z2176,Z2176⟩,(R Z2996 u124 124)⟩,⟨⟨Z489,(R Z4694 u120 120),Z489,Z489⟩,⟨(R u93 Z1494 93),(R Z5698 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2292 u124 124),(R Z7299 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z580,(R Z5103 u87 87),Z580,Z580⟩,⟨(R Z1814 u103 103),(R Z5837 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7470 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z959 u20 20),(R Z5441 u86 86),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1983,(R Z6779 u80 80),Z1983,Z1983⟩,⟨Z2768,Z7813,Z2768,Z2768⟩⟩,⟨⟨(R Z269 u8 8),Z4431,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1359,(R Z5594 u120 120),Z1359,Z1359⟩,⟨Z2209,Z6984,Z2209,Z2209⟩,(R Z3049 u124 124)⟩,⟨⟨Z510,Z4925,Z510,Z510⟩,⟨(R u93 Z1536 93),(R Z5723 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2319 109),Z7351,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3327⟩,⟨⟨(R Z617 u80 80),(R (R Z5140 u96 96) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1831,(R Z6042 u80 80),Z1831,Z1831⟩,⟨(R u113 Z2514 113),Z7543,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5469 u86 86) u120 120),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z2038,Z6831,Z2038,Z2038⟩,(R (R (R Z2837 u87 87) u103 103) u120 120)⟩,⟨⟨(R Z323 u8 8),(R Z4536 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1408,(R Z5626 u103 103),Z1408,Z1408⟩,⟨Z2235,(R Z7073 u80 80),Z2235,Z2235⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z543,(R Z4991 u96 96),Z543,Z543⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5743 u96 96) u120 120),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u109 Z2358 109),(R Z7404 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3417⟩,⟨⟨Z714,Z5182,Z714,Z714⟩,⟨Z1852,(R Z6314 u80 80),Z1852,Z1852⟩,⟨(R u49 Z2532 49),Z7709,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1172 u24 24),(R (R Z5505 u86 86) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2136,Z6851,Z2136,Z2136⟩,Z2946⟩,⟨⟨Z429,Z4600,Z429,Z429⟩,⟨(R u84 Z1441 84),(R (R Z5659 u96 96) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2257,(R Z7196 u80 80),Z2257,Z2257⟩,(R Z3205 u128 128)⟩,⟨⟨Z562,(R Z5047 u120 120),Z562,Z562⟩,⟨Z1751,(R Z5785 u120 120),Z1751,Z1751⟩,⟨(R u45 Z2397 45),(R Z7446 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3464⟩,⟨⟨(R Z774 u80 80),(R Z5243 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u45 Z1873 45),Z6578,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2588 49),Z7743,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5291 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1961,Z6726,Z1961,Z1961⟩,⟨(R u113 Z2708 113),Z7785,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4188,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R (R Z5564 u87 87) u103 103),Z1343,Z1343⟩,⟨Z2182,Z6924,Z2182,Z2182⟩,(R u60 Z3006 60)⟩,⟨⟨Z497,(R Z4715 u120 120),Z497,Z497⟩,⟨(R u29 Z1501 29),(R Z5708 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2300 45),(R Z7303 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z584,Z5118,Z584,Z584⟩,⟨Z1819,(R Z5849 u120 120),Z1819,Z1819⟩,⟨(R u49 Z2494 49),(R Z7480 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u87 87),(R Z5449 u86 86),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1996,(R Z6785 u80 80),Z1996,Z1996⟩,⟨(R (R Z2783 u86 86) u120 120),Z7828,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z282,Z4492,Z282,Z282⟩,⟨Z1369,(R (R Z5600 u96 96) u103 103),Z1369,Z1369⟩,⟨Z2213,Z6990,Z2213,Z2213⟩,(R u60 Z3055 60)⟩,⟨⟨Z518,Z4932,Z518,Z518⟩,⟨(R u29 Z1555 29),(R (R (R Z5728 u96 96) u103 103) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),Z7370,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3337⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5144 u96 96) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1835,(R Z6175 u80 80),Z1835,Z1835⟩,⟨(R u113 Z2518 113),Z7592,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5484 u86 86) u103 103) u120 120),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R Z2053 u8 8),Z6835,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u64 Z2845 64)⟩,⟨⟨(R u72 Z380 72),(R Z4546 u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1412,(R Z5634 u120 120),Z1412,Z1412⟩,⟨Z2241,Z7087,Z2241,Z2241⟩,(R u60 Z3076 60)⟩,⟨⟨Z547,(R Z5002 u96 96),Z547,Z547⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5749 u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2362 109),(R Z7421 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3433⟩,⟨⟨(R Z721 u80 80),(R (R Z5211 u86 86) u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1856,(R Z6328 u80 80),Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z7719,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4087,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1281 93),(R (R Z5521 u87 87) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,Z6858,Z2151,Z2151⟩,(R u60 Z2961 60)⟩,⟨⟨(R u65 Z447 65),(R Z4648 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5664 u103 103),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2269,Z7207,Z2269,Z2269⟩,Z3211⟩,⟨⟨Z566,(R Z5062 u96 96),Z566,Z566⟩,⟨Z1759,Z5805,Z1759,Z1759⟩,⟨(R u109 Z2420 109),(R Z7451 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3488⟩,⟨⟨Z781,Z5252,Z781,Z781⟩,⟨Z1924,Z6613,Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z7749,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z907 u20 20),Z5302,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1968,Z6757,Z1968,Z1968⟩,⟨(R u113 Z2720 113),Z7797,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4238 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,(R Z5571 u87 87),Z1349,Z1349⟩,⟨Z2186,(R Z6937 u80 80),Z2186,Z2186⟩,Z3037⟩,⟨⟨Z501,(R Z4720 u120 120),Z501,Z501⟩,⟨(R u29 Z1505 29),(R Z5712 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2309 45),Z7323,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z595,(R Z5127 u96 96),Z595,Z595⟩,⟨Z1823,(R Z5858 u120 120),Z1823,Z1823⟩,⟨(R u113 Z2506 113),Z7493,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5455 u86 86) u96 96),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2002,(R Z6789 u80 80),Z2002,Z2002⟩,⟨Z2791,Z7838,Z2791,Z2791⟩⟩,⟨⟨Z291,(R Z4516 u96 96),Z291,Z291⟩,⟨Z1381,(R Z5606 u96 96),Z1381,Z1381⟩,⟨Z2219,Z7007,Z2219,Z2219⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z531,(R (R Z4971 u87 87) u103 103),Z531,Z531⟩,⟨(R u29 Z1565 29),(R Z5733 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),Z7377,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3352⟩,⟨⟨Z671,Z5156,Z671,Z671⟩,⟨Z1839,Z6278,Z1839,Z1839⟩,⟨(R u49 Z2523 49),Z7690,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1116 u24 24),(R (R Z5490 u86 86) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u72 Z2071 72),Z6842,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u64 Z2857 64)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4551 u96 96),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u60 Z1417 60),(R Z5649 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2246,(R Z7173 u80 80),Z2246,Z2246⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z554,(R (R Z5008 u96 96) u120 120),Z554,Z554⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5767 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,(R Z7437 u80 80),Z2382,Z2382⟩,Z3452⟩,⟨⟨Z731,(R (R Z5224 u87 87) u96 96),Z731,Z731⟩,⟨Z1861,(R Z6343 u80 80),Z1861,Z1861⟩,⟨(R u113 Z2556 113),Z7734,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4099,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1304,(R (R Z5532 u87 87) u96 96),Z1304,Z1304⟩,⟨Z2159,Z6864,Z2159,Z2159⟩,Z2979⟩,⟨⟨Z471,Z4667,Z471,Z471⟩,⟨(R u93 Z1484 93),(R Z5676 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2275,Z7249,Z2275,Z2275⟩,(R Z3260 u128 128)⟩,⟨⟨Z571,Z5067,Z571,Z571⟩,⟨Z1763,(R Z5817 u103 103),Z1763,Z1763⟩,⟨Z2453,(R Z7456 u80 80),Z2453,Z2453⟩,Z3495⟩,⟨⟨Z789,(R (R Z5260 u96 96) u103 103),Z789,Z789⟩,⟨Z1937,Z6681,Z1937,Z1937⟩,⟨(R u113 Z2612 113),Z7761,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25108 ok25108)
