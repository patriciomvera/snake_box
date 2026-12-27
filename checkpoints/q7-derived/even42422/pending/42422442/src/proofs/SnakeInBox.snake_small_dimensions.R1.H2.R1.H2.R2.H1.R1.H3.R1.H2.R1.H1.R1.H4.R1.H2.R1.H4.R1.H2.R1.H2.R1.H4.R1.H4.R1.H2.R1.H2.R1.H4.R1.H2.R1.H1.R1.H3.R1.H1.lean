import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s26613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298113855443775946768) (lf 57349) (lf 57349)) (node (lf 132503030849681) (lf 936833944040112140) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416773) (lf 1071934784021905422) (lf 16443416773) (lf 16443416773)) (lf 16443662547)) (node (node (lf 95117487743109) (lf 1638472) (lf 95117487743109) (lf 95117487743109)) (node (lf 1564861) (lf 96768164585510) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 7674728330355460833316) (lf 16980353229) (lf 16980353229)) (lf 16712114409)) (node (node (lf 1269907) (lf 7896071247040891846696) (lf 1269907) (lf 1269907)) (node (lf 125907840311429) (lf 1130537660177088582) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798631) (lf 1153051260133146692) (lf 7986798631) (lf 7986798631)) (lf 3178789)) (node (node (lf 128104447402149) (lf 136351656640566) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960629957) (lf 114361021104136) (lf 130306960629957) (lf 130306960629957)) (lf 139104127639757) (lf 3342691))) (node (node (node (lf 4630585349) (lf 95668786282536) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 138000521609230) (lf 12282388627) (lf 12282388627)) (node (lf 16711868629) (lf 140748628738068) (lf 16711868629) (lf 16711868629)) (lf 139104664576181)) (node (node (lf 9961448974183116652550) (lf 136355548954736) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1548349) (lf 11812167736) (lf 1548349) (lf 1548349)) (node (lf 193520556802128) (lf 1044926379994841126) (lf 193520556802128) (lf 193520556802128)) (lf 9445872513900345000124)) (node (node (lf 10773132750418941878276) (lf 9298113868637915480104) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1035945575462789254) (lf 1108013062084804712) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500738633) (lf 9076861048134287851600) (lf 66527500738633) (lf 66527500738633)) (lf 3457327)) (node (node (lf 1053937981860438154) (lf 9298113888429124780108) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040681671) (lf 1044943972181000200) (lf 16040681671) (lf 16040681671)) (lf 9298240007368015970476) (lf 3211639))) (node (node (node (lf 2617368583) (lf 136350985551916) (lf 2617368583) (lf 2617368583)) (node (lf 134153036538020) (lf 138002668584980) (lf 134153036538020) (lf 134153036538020)) (node (lf 761939) (lf 108863462883350) (lf 761939) (lf 761939)) (lf 2023543)) (node (node (lf 44531361898509) (lf 9297969747952281223198) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362592287) (lf 135251742646390) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1044943977013116998) (lf 1990887) (lf 1990887)) (lf 3219847)) (node (node (lf 1368103) (lf 7084369475098456277038) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 140754334679156) (lf 14027399367) (lf 14027399367)) (lf 136904835915945) (lf 3522881)) (node (node (lf 8707709976289488486564) (lf 137999715434504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 792711609138135052) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489) (lf 92368640737296))) (node (node (node (lf 9740205152083120300038) (lf 116560447045686) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 66524279136309) (lf 138004547862550) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728715) (lf 1044949469739221014) (lf 1728715) (lf 1728715)) (lf 66528440393833)) (node (node (lf 1543675923) (lf 7379481348182792060968) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028280) (lf 1130512371275055172) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 140753461166136) (lf 15638241445) (lf 15638241445)) (lf 3162383)) (node (node (lf 1035923583082487942) (lf 9150503893848021368884) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 59928820162629) (lf 127550328324104) (lf 59928820162629) (lf 59928820162629)) (lf 15906726091) (lf 3178833)) (node (node (lf 105015105872015) (lf 138005084798984) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579089) (lf 140746884055052) (lf 132505178579089) (lf 132505178579089)) (lf 141303419347153) (lf 6346436645261274316816)))) (node (node (node (node (lf 155655) (lf 92369580261406) (lf 155655) (lf 155655)) (node (lf 132504104607913) (lf 1062934733606715404) (lf 132504104607913) (lf 132504104607913)) (node (lf 65426781003799) (lf 7674584203072756809742) (lf 65426781003799) (lf 65426781003799)) (lf 16309182643)) (node (node (lf 774698310208405636) (lf 136353133035596) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2056381) (lf 1130511269750145062) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 8707800041680603316260) (lf 6510338079) (lf 6510338079)) (lf 2072827)) (node (node (lf 10551960982613777399822) (lf 8265042157312772997160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026937276696404100) (lf 1062963871671484496) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257863) (lf 9002947965552190685254) (lf 15638257863) (lf 15638257863)) (lf 3309861)) (node (node (lf 1044931881915957412) (lf 7896125303430559924288) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707800064226900869260) (lf 17181310984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057823949) (lf 3309929))) (node (node (node (lf 4630683653) (lf 112161460944936) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 1130531059349127182) (lf 1482805) (lf 1482805)) (node (lf 1761481) (lf 1062963868517138452) (lf 1761481) (lf 1761481)) (lf 139104933028021)) (node (node (lf 10671497359) (lf 2031736) (lf 10671497359) (lf 10671497359)) (node (lf 4094074925) (lf 108863463579718) (lf 4094074925) (lf 4094074925)) (node (lf 17248821457) (lf 9076861025044543668262) (lf 17248821457) (lf 17248821457)) (lf 141304224751809)) (node (node (lf 95119098552453) (lf 136350717116456) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 1071986464089030764) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 1153056758496673872) (lf 62129453998121) (lf 62129453998121)) (lf 3211577)) (node (node (lf 11068316684945203691532) (lf 136353669906516) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040648847) (lf 1044949469739221000) (lf 16040648847) (lf 16040648847)) (lf 13503521126143666995246) (lf 3424633))) (node (node (node (lf 4765048839) (lf 112161863598126) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508503) (lf 138004682096660) (lf 65424767508503) (lf 65424767508503)) (node (lf 778267) (lf 108856349229078) (lf 778267) (lf 778267)) (lf 136905775538359)) (node (node (lf 1225023080250851340) (lf 105563719991326) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12953575607) (lf 138001863180344) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 1107999869354557520) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 10847144912193109417990) (lf 136351119769646) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107132035269) (lf 76969572139016) (lf 128107132035269) (lf 128107132035269)) (lf 128108474212521) (lf 3227973)) (node (node (lf 8707709976289488437388) (lf 16845766664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843385361) (lf 140746883760140) (lf 62127843385361) (lf 62127843385361)) (lf 132507192107241) (lf 100065222246416))) (node (node (node (lf 11476770955) (lf 1490998) (lf 11476770955) (lf 11476770955)) (node (lf 35737953542185) (lf 17181925398) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 140753863868438) (lf 1663131) (lf 1663131)) (lf 1693419988264583272)) (node (node (lf 1243039678052057092) (lf 7822230227550390878248) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1153027620231151792) (lf 1130533261996294212) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 8560181070686570725444) (lf 16443547845) (lf 16443547845)) (lf 3178773)) (node (node (lf 31338833174565) (lf 7379562420672666271798) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344237589254090412032012) (lf 90163711868936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613) (lf 3424599)) (node (node (lf 8781442908838841073806) (lf 17181925384) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916691) (lf 1153035863212032012) (lf 14295916691) (lf 14295916691)) (lf 141303419314353) (lf 7527028265980833103888)))) (node (node (node (node (lf 1204357) (lf 112160789856286) (lf 1204357) (lf 1204357)) (node (lf 8855301943827497320592) (lf 140747891376140) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134471) (lf 140747018272782) (lf 14430134471) (lf 14430134471)) (lf 68727597867093)) (node (node (lf 918828891447050372) (lf 136353669906516) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056383) (lf 1130531060959739942) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 1153035864822644772) (lf 14967038111) (lf 14967038111)) (lf 14020088513050675347548)) (node (node (lf 1581215) (lf 109962437656616) (lf 1581215) (lf 1581215)) (node (lf 1468229558448218118) (lf 1107999867945271376) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040911015) (lf 9076843028238220197958) (lf 16040911015) (lf 16040911015)) (lf 3227943)) (node (node (lf 127555161366692) (lf 8855401031261475225664) (lf 127555161366692) (lf 127555161366692)) (node (lf 14027415751) (lf 17180327944) (lf 14027415751) (lf 14027415751)) (lf 132507057627309) (lf 3285391))) (node (node (node (lf 13221798021) (lf 95669054717996) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 140754333843470) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711852233) (lf 140753998102548) (lf 16711852233) (lf 16711852233)) (lf 139104664461493)) (node (node (lf 11745222795) (lf 7084306415907579953182) (lf 11745222795) (lf 11745222795)) (node (lf 12953559213) (lf 127555161251944) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 129754184122424) (lf 843877) (lf 843877)) (lf 1157563659344281824)) (node (node (lf 99517413499013) (lf 7527082324569524437036) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 1130538762238869612) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 9076870070726705397868) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391803)) (node (node (lf 95119232770189) (lf 129752774959212) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074081079438) (lf 140751447654408) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 132507192058031) (lf 3219847))) (node (node (node (lf 108862792384647) (lf 112162266251316) (lf 108862792384647) (lf 108862792384647)) (node (lf 135802505322663) (lf 137999849668630) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 936856480001851414) (lf 1810643) (lf 1810643)) (lf 135805189939383)) (node (node (lf 97316511015053) (lf 116558836432926) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819292319) (lf 138004279394360) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 936856480001851448) (lf 7315693637) (lf 7315693637)) (lf 3383707)) (node (node (lf 100616656707719) (lf 9150404814656219037748) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 96766552817672) (lf 1663051) (lf 1663051)) (lf 9150666052579048063176) (lf 3162439)) (node (node (lf 11142328850567594852366) (lf 138001997414408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101206733) (lf 792724803277864972) (lf 15101206733) (lf 15101206733)) (lf 132507192074449) (lf 116557896908816))) (node (node (node (lf 7453250302387237781643) (lf 131954281152576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11511056563710617616424) (lf 138000521789476) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510321741) (lf 8560036937906308562980) (lf 6510321741) (lf 6510321741)) (lf 141303956300021)) (node (node (lf 10256632915856606773254) (lf 7084369471799921393704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11953940561512800755716) (lf 140750642962500) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449944167) (lf 8560226106682844512324) (lf 7449944167) (lf 7449944167)) (lf 3326229)) (node (node (lf 57728185999399) (lf 8855337975369133785142) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724082885) (lf 96768163627016) (lf 114912724082885) (lf 114912724082885)) (lf 68727060930637) (lf 3408225)) (node (node (lf 97318524526761) (lf 738675560435449868) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 747675606019391502) (lf 1744981) (lf 1744981)) (lf 9445818464107210014896) (lf 7822230214356251344912)))) (node (node (node (node (lf 1089541) (lf 136350046027806) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 137998238924814) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 9076861011850404134926) (lf 135804116164807) (lf 135804116164807)) (lf 112434528969722038816768052)) (node (node (lf 17043571204103) (lf 138552827412566) (lf 17043571204103) (lf 17043571204103)) (node (lf 1400987) (lf 1130537658029604902) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 1153056755543883812) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304224719069)) (node (node (lf 1843393) (lf 9298077839840896450600) (lf 1843393) (lf 1843393)) (node (lf 15503794375) (lf 1130533264412213352) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 1153056757825585222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457321)) (node (node (lf 11611234443) (lf 138551351017536) (lf 11611234443) (lf 11611234443)) (node (lf 16040730823) (lf 1098986069003108360) (lf 16040730823) (lf 16040730823)) (lf 139104127393965) (lf 3482023))) (node (node (node (lf 1543577607) (lf 109962706092076) (lf 1543577607) (lf 1543577607)) (node (lf 1098981675319574692) (lf 11812429844) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2040033) (lf 936839987327189014) (lf 2040033) (lf 2040033)) (lf 9298276040563618513076)) (node (node (lf 11745353871) (lf 92369580261406) (lf 11745353871) (lf 11745353871)) (node (lf 16980091053) (lf 130853696135278) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 891820490170613828) (lf 1892581) (lf 1892581)) (lf 1157561459784024256)) (node (node (lf 1026919682631073957) (lf 7896071249239915102252) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12101532530700077023300) (lf 1130538762373087342) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 136905372803303) (lf 3375425)) (node (node (lf 103915728511117) (lf 137998238859272) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 1108015258624950280) (lf 1712209) (lf 1712209)) (lf 1080995317913796782) (lf 3506557))) (node (node (node (lf 9740061023700435124228) (lf 138550545711156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135252212596902) (lf 138001863180310) (lf 135252212596902) (lf 135252212596902)) (node (lf 1827027) (lf 1062958370958917654) (lf 1827027) (lf 1827027)) (lf 9150697582724241866934)) (node (node (lf 11879456909) (lf 6641602578033813061672) (lf 11879456909) (lf 11879456909)) (node (lf 1441187619047702584) (lf 138005084799032) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 1098992666072973368) (lf 6778560549) (lf 6778560549)) (lf 3293449)) (node (node (lf 127005875364007) (lf 9298023803242437673012) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980235) (lf 11811340296) (lf 13758980235) (lf 13758980235)) (lf 9150666052579047833768) (lf 3293511)) (node (node (lf 131403519221927) (lf 138004279394312) (lf 131403519221927) (lf 131403519221927)) (node (lf 16175079633) (lf 1098975075497836556) (lf 16175079633) (lf 16175079633)) (lf 132507191877809) (lf 138548129792016))) (node (node (node (lf 81000834017446539126980612) (lf 112163608428616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11511308769138242388008) (lf 1130531060825522212) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101305037) (lf 1044931881579905060) (lf 15101305037) (lf 15101305037)) (lf 17249018103)) (node (node (lf 10256777044239291965446) (lf 8264961092519480180776) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 112713432342661) (lf 1130531063107223622) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 1153035866970128452) (lf 7986864231) (lf 7986864231)) (lf 3293463)) (node (node (lf 57727112224777) (lf 112162400469046) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 140748628738056) (lf 114912724033677) (lf 114912724033677)) (lf 110016824881924623630630988) (lf 3514795)) (node (node (lf 106114751783081) (lf 85221546852364) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443416787) (lf 891790796242731022) (lf 16443416787) (lf 16443416787)) (lf 9445818463007429755056) (lf 7527172381168909221904))))) (node (node (node (node (node (lf 90117) (lf 117657408552976) (lf 90117) (lf 90117)) (node (lf 132503030833321) (lf 1130517865075179532) (lf 132503030833321) (lf 132503030833321)) (node (lf 134705007206597) (lf 1098956382188781582) (lf 134705007206597) (lf 134705007206597)) (lf 16443662515)) (node (node (lf 112709673787525) (lf 116561923440716) (lf 112709673787525) (lf 112709673787525)) (node (lf 1548467) (lf 138000521805862) (lf 1548467) (lf 1548467)) (node (lf 1135030266232471756) (lf 8781532974780047196196) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17249018089)) (node (node (lf 1269899) (lf 105564391079976) (lf 1269899) (lf 1269899)) (node (lf 1026937276964864197) (lf 1130538759688732742) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6912794663) (lf 1153055658179723332) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 128104984289447) (lf 138550679928886) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886822541) (lf 127555160834056) (lf 130305886822541) (lf 130305886822541)) (lf 139104127639725) (lf 3178857))) (node (node (node (lf 2483134469) (lf 98967321215016) (lf 2483134469) (lf 2483134469)) (node (lf 16308953267) (lf 1130511268139532302) (lf 16308953267) (lf 16308953267)) (node (lf 1761493) (lf 17181310996) (lf 1761493) (lf 1761493)) (lf 134706483601589)) (node (node (lf 96216999387275) (lf 138554572243056) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362575925) (lf 16845766712) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 140748628885542) (lf 1843423) (lf 1843423)) (lf 9445872513899808129212)) (node (node (lf 10773348923201055662084) (lf 117659019165736) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1646665) (lf 1130538761970434152) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 1153051260938453072) (lf 57731139051561) (lf 57731139051561)) (lf 3391797)) (node (node (lf 1417261) (lf 117661435084876) (lf 1417261) (lf 1417261)) (node (lf 13624729743) (lf 1098987168514752520) (lf 13624729743) (lf 13624729743)) (lf 9298226494919463764140) (lf 3252619))) (node (node (node (lf 4764852231) (lf 138550008840236) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 138004279394324) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 114361021104150) (lf 761931) (lf 761931)) (lf 66528440148023)) (node (node (lf 44531361898505) (lf 7084369466302363254814) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228309039) (lf 138005219508342) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1044949474571255888) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 10846928735012546469894) (lf 7527091332868290822190) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 128107132035271) (lf 140753998405750) (lf 128107132035271) (lf 128107132035271)) (lf 132506789388489) (lf 3547567)) (node (node (lf 8707655931444491223180) (lf 91269867290632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395921) (lf 639588116658765836) (lf 53331750395921) (lf 53331750395921)) (lf 62129722695761) (lf 94567664025616))) (node (node (node (lf 9740205152083120300036) (lf 131953610063926) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 35737953558569) (lf 138004682096662) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056403) (lf 140751447654422) (lf 2056403) (lf 2056403)) (lf 66528440393785)) (node (node (lf 115460667555987) (lf 95668786282536) (lf 115460667555987) (lf 115460667555987)) (node (lf 175926223011896) (lf 1130517868833275972) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443613413) (lf 140753863868472) (lf 16443613413) (lf 16443613413)) (lf 3244303)) (node (node (lf 1035927981128999046) (lf 112162266251316) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535388872717) (lf 17180049416) (lf 44535388872717) (lf 44535388872717)) (lf 15906726059) (lf 3211601)) (node (node (lf 131403384938639) (lf 135250333057032) (lf 131403384938639) (lf 131403384938639)) (node (lf 8855446076609772716176) (lf 1153029266142167052) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419347121) (lf 6420223621556246741008)))) (node (node (node (node (lf 1161938600137375748) (lf 98966650126366) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 132503030800529) (lf 1130533258238197772) (lf 132503030800529) (lf 132503030800529)) (node (lf 65427317907479) (lf 936845489046421518) (lf 65427317907479) (lf 65427317907479)) (lf 9224480056519836713138)) (node (node (lf 918813498284261508) (lf 138552156323916) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564851) (lf 1130512369261789222) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 8781587017975575740452) (lf 6376054815) (lf 6376054815)) (lf 2056435)) (node (node (lf 12819095695) (lf 8855337967672552390696) (lf 12819095695) (lf 12819095695)) (node (lf 1026937276964839556) (lf 1130533262801600592) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257831) (lf 9076734941847163109446) (lf 15638257831) (lf 15638257831)) (lf 3326245)) (node (node (lf 1044931881915957412) (lf 9150503900445091135552) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898132620) (lf 107756703383560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057823917) (lf 3342697))) (node (node (node (lf 4630814725) (lf 136350717116456) (lf 4630814725) (lf 4630814725)) (node (lf 31339638464533) (lf 1062934733740933134) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040023) (lf 1098992666072973332) (lf 2040023) (lf 2040023)) (lf 136905641205941)) (node (node (lf 11745239183) (lf 2064508) (lf 11745239183) (lf 11745239183)) (node (lf 8389107765) (lf 138001998282822) (lf 8389107765) (lf 8389107765)) (node (lf 1843409) (lf 108863462883384) (lf 1843409) (lf 1843409)) (lf 141304224686305)) (node (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 1130534364192292972) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 9076861061328427384936) (lf 66527500509225) (lf 66527500509225)) (lf 3277113)) (node (node (lf 11068532865973856059428) (lf 131955757547606) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040845455) (lf 1062963868517138440) (lf 16040845455) (lf 16040845455)) (lf 16175194347) (lf 3449251))) (node (node (node (lf 11208351879) (lf 1425454) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 138005084798996) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 114354578456598) (lf 680011) (lf 680011)) (lf 136905775440087)) (node (node (lf 1225023080250851336) (lf 109961766567966) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953575599) (lf 138001997414456) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 140751448440912) (lf 7852597349) (lf 7852597349)) (lf 3449251)) (node (node (lf 100617059377319) (lf 7379517383576880857140) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012101) (lf 936825693675814920) (lf 15638012101) (lf 15638012101)) (lf 136905372803273) (lf 3260741)) (node (node (lf 1433647) (lf 10402332680) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 140746883776524) (lf 62128917192721) (lf 62128917192721)) (lf 141303419363565) (lf 105562780467216))) (node (node (node (lf 11476787339) (lf 109964048269376) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023605) (lf 747687708499165220) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956932425629850) (lf 747687701855387684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1693419988264583224)) (node (node (lf 10182981059645083369476) (lf 9150395800859894513704) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1613893) (lf 1130534361507938372) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 9002902928456405270596) (lf 16443547813) (lf 16443547813)) (lf 3195157)) (node (node (lf 22542605918217) (lf 8855301946572114755638) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827885064449117683724) (lf 936838887815544840) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 68726792478797) (lf 3391835)) (node (node (lf 8781505959783715651726) (lf 698136016963354636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309215443) (lf 9076861010750892507148) (lf 16309215443) (lf 16309215443)) (lf 132506789224625) (lf 92368640737296)))) (node (node (node (node (lf 1138823) (lf 116558836432926) (lf 1138823) (lf 1138823)) (node (lf 8855301943827497287824) (lf 140746884603916) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16577650899) (lf 9002947934765865107470) (lf 16577650899) (lf 16577650899)) (lf 68727597867061)) (node (node (lf 918828891648401540) (lf 138552693194836) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466539) (lf 1062940781927301158) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 1153049058962374692) (lf 1826975) (lf 1826975)) (lf 14020088513050675216444)) (node (node (lf 1843359) (lf 7822338313941447966760) (lf 1843359) (lf 1843359)) (node (lf 12027736550504451858438) (lf 1130538760359821392) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577781959) (lf 1153049061244076102) (lf 16577781959) (lf 16577781959)) (lf 3260711)) (node (node (lf 1400875) (lf 9298122889031309770816) (lf 1400875) (lf 1400875)) (node (lf 16040730827) (lf 891820483057057800) (lf 16040730827) (lf 16040730827)) (lf 139104127590605) (lf 3309935))) (node (node (node (lf 107763146522757) (lf 98967589650476) (lf 107763146522757) (lf 107763146522757)) (node (lf 93091568025198314593337380) (lf 16844505108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1745097) (lf 891802890870751254) (lf 1745097) (lf 1745097)) (lf 139104664330421)) (node (node (lf 96217938911367) (lf 7379454321087469649950) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980123837) (lf 138004279984232) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 134152230699064) (lf 942181) (lf 942181)) (lf 1157563659344281792)) (node (node (lf 125906229502117) (lf 9297969755648862617644) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 140753327317100) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 9076897092324469669996) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473723)) (node (node (lf 130303739125925) (lf 85221546491912) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065159822) (lf 1099005860212703240) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16175194287) (lf 3391869))) (node (node (node (lf 22541129293831) (lf 116560312827956) (lf 22541129293831) (lf 22541129293831)) (node (lf 104465887019174) (lf 11812429846) (lf 104465887019174) (lf 104465887019174)) (node (lf 1810635) (lf 1044942872669356054) (lf 1810635) (lf 1810635)) (lf 1117028513516142806)) (node (node (lf 11879456911) (lf 117658348077086) (lf 11879456911) (lf 11879456911)) (node (lf 12819226783) (lf 129752774836280) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1044942872669356088) (lf 7315693605) (lf 7315693605)) (lf 3178761)) (node (node (lf 127005875314855) (lf 7379562419573154644020) (lf 127005875314855) (lf 127005875314855)) (node (lf 5167996939) (lf 78069083783176) (lf 5167996939) (lf 5167996939)) (lf 9150666052579048063144) (lf 3211591)) (node (node (lf 97318524510375) (lf 114359611817992) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948557) (lf 7674593209172499939340) (lf 16174948557) (lf 16174948557)) (lf 132507192074417) (lf 117657408552976))) (node (node (node (lf 1155085) (lf 136352327729216) (lf 1155085) (lf 1155085)) (node (lf 94300641436780481776877608) (lf 90170355810340) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 8389402717) (lf 1153012775078117412) (lf 8389402717) (lf 8389402717)) (lf 136905775554793)) (node (node (lf 10256777031044682629126) (lf 7379517376979811090472) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11953940565910847266820) (lf 140754334285892) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7986815079) (lf 8707800059272789360708) (lf 7986815079) (lf 7986815079)) (lf 3162391)) (node (node (lf 57727112241161) (lf 9150485880549023481910) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 91263223513096) (lf 130305886871749) (lf 130305886871749)) (lf 68727060930605) (lf 3440993)) (node (node (lf 106114751783085) (lf 1130494775330652172) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135043605) (lf 96766552883214) (lf 64327135043605) (lf 64327135043605)) (lf 8892402629997261095088) (lf 9297969740255699828752)))) (node (node (node (node (lf 872488965) (lf 138549069316126) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 747682759824424974) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 1153055654555844622) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104933028083)) (node (node (lf 25840603766799) (lf 1753174) (lf 25840603766799) (lf 25840603766799)) (node (lf 2056363) (lf 1130538757541249062) (lf 2056363) (lf 2056363)) (node (lf 193520556818524) (lf 96768163774502) (lf 193520556818524) (lf 193520556818524)) (lf 141304224653533)) (node (node (lf 123158188507280) (lf 112161460944936) (lf 123158188507280) (lf 123158188507280)) (node (lf 15503909063) (lf 1071984265065775208) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 9003056057440805912656) (lf 1908841) (lf 1908841)) (lf 3391789)) (node (node (lf 15772000427) (lf 8855355999663247949896) (lf 15772000427) (lf 15772000427)) (node (lf 14027382927) (lf 1107993268392067080) (lf 14027382927) (lf 14027382927)) (lf 9298240007368016167116) (lf 3178869))) (node (node (node (lf 2617319431) (lf 112161729380396) (lf 2617319431) (lf 2617319431)) (node (lf 134153036538034) (lf 16844783636) (lf 134153036538034) (lf 134153036538034)) (node (lf 2040009) (lf 140748628738070) (lf 2040009) (lf 2040009)) (lf 9298276040563618382004)) (node (node (lf 6420178585566483398790) (lf 6715398556030482104350) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564735) (lf 138004682637422) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 936856486444400708) (lf 1925349) (lf 1925349)) (lf 9482761497348356702400)) (node (node (lf 1026915284316102788) (lf 9150449846254446313516) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912455614661) (lf 140754334629998) (lf 114912455614661) (lf 114912455614661)) (lf 132506789404873) (lf 3408193)) (node (node (lf 130304007577741) (lf 16844488712) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 140753326931976) (lf 53331750395977) (lf 53331750395977)) (lf 1974385) (lf 3539325))) (node (node (node (lf 9740205138888510980100) (lf 1474612) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135252682399910) (lf 138001997414422) (lf 135252682399910) (lf 135252682399910)) (node (lf 1827019) (lf 1071965570347876374) (lf 1827019) (lf 1827019)) (lf 1117028512710705334)) (node (node (lf 114910844559501) (lf 7379472340983537303592) (lf 114910844559501) (lf 114910844559501)) (node (lf 1441187619047702584) (lf 138005219033144) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 140751447654456) (lf 15906709733) (lf 15906709733)) (lf 3326217)) (node (node (lf 127005875298439) (lf 7896107282434980642868) (lf 127005875298439) (lf 127005875298439)) (node (lf 1925323) (lf 107756703105032) (lf 1925323) (lf 1925323)) (lf 9150666052578913616040) (lf 3342663)) (node (node (lf 131403519221903) (lf 129752774836232) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948497) (lf 1107982274752593932) (lf 16174948497) (lf 16174948497)) (lf 141303419347177) (lf 1179664))) (node (node (node (lf 95117487743115) (lf 131954818023496) (lf 95117487743115) (lf 95117487743115)) (node (lf 516157) (lf 1062939682415673380) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 936838887815708708) (lf 16980386013) (lf 16980386013)) (lf 16712130793)) (node (node (lf 1269787) (lf 9150404808059149271080) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 1062958374113345606) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927751) (lf 9076843027138708570180) (lf 7449927751) (lf 7449927751)) (lf 3326231)) (node (node (lf 57728185999369) (lf 9298122883533751631926) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960662733) (lf 11811618824) (lf 130306960662733) (lf 130306960662733)) (lf 139104396091627) (lf 3539297)) (node (node (lf 97318524493969) (lf 137998104985612) (lf 97318524493969) (lf 97318524493969)) (node (lf 134704470319301) (lf 936826793187524622) (lf 134704470319301) (lf 134704470319301)) (lf 1990771) (lf 8855337954478412857360))))) (node (node (node (node (node (lf 155653) (lf 9150666003643397701648) (lf 155653) (lf 155653)) (node (lf 132504104607917) (lf 1044920335097200652) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364932) (lf 1107963581577740302) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577880275)) (node (node (lf 112711552868493) (lf 117661435084876) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548459) (lf 91269867438118) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 7674737337554715590692) (lf 1826911) (lf 1826911)) (lf 1153058410315284712)) (node (node (lf 1302559) (lf 7527172394363048755240) (lf 1302559) (lf 1302559)) (node (lf 954875284611965060) (lf 140754334302278) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040927463) (lf 1153056757691367492) (lf 16040927463) (lf 16040927463)) (lf 3227941)) (node (node (lf 128104984289445) (lf 8855337980866691924032) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898132676) (lf 134152230699016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307900154029) (lf 3211625))) (node (node (node (lf 4630618117) (lf 100066832859176) (lf 4630618117) (lf 4630618117)) (node (lf 16308920467) (lf 936833944174329870) (lf 16308920467) (lf 16308920467)) (node (lf 1843415) (lf 114354578456596) (lf 1843415) (lf 1843415)) (lf 139104933028069)) (node (node (lf 9731956875) (lf 1966192) (lf 9731956875) (lf 9731956875)) (node (lf 4362575917) (lf 107763951951940) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 1153035864956862502) (lf 1843421) (lf 1843421)) (lf 9335178535360133824700)) (node (node (lf 10773348927599102173188) (lf 9150666016837537234984) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 44535120453701) (lf 140753058881640) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 9076897076931306881104) (lf 66528037642313) (lf 66528037642313)) (lf 3424567)) (node (node (lf 59926403964965) (lf 9150666036628746534988) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040681615) (lf 1107994367903711240) (lf 16040681615) (lf 16040681615)) (lf 9298240007367613317292) (lf 3277175))) (node (node (node (lf 2617434119) (lf 1409068) (lf 2617434119) (lf 2617434119)) (node (lf 31339772698647) (lf 129752774836244) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007709) (lf 127555160834070) (lf 1007709) (lf 1007709)) (lf 65428660084791)) (node (node (lf 44531361882121) (lf 9150404802561591132190) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228309023) (lf 17181311131) (lf 4228309023) (lf 4228309023)) (node (lf 133056612319460) (lf 1062963873080770640) (lf 133056612319460) (lf 133056612319460)) (lf 3293443)) (node (node (lf 10847144907794660253702) (lf 7896026214343152943150) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012103) (lf 140754334695542) (lf 15638012103) (lf 15638012103)) (lf 132506789388457) (lf 3178821)) (node (node (lf 8707709976289488486540) (lf 137999849668616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 9002650696090946486284) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792662138960) (lf 95667175669776))) (node (node (node (lf 1006739467) (lf 136351656640566) (lf 1006739467) (lf 1006739467)) (node (lf 66524816023607) (lf 138005084798998) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728667) (lf 140753058463766) (lf 1728667) (lf 1728667)) (lf 66528440295481)) (node (node (lf 46732801122323) (lf 6715425583125804515368) (lf 46732801122323) (lf 46732801122323)) (node (lf 17248559295) (lf 1130531062973005892) (lf 17248559295) (lf 17248559295)) (node (lf 15906676933) (lf 140753998102584) (lf 15906676933) (lf 15906676933)) (lf 3457297)) (node (node (lf 1035927981531652230) (lf 116560312827956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162573) (lf 747687700647411720) (lf 59928820162573) (lf 59928820162573)) (lf 16040943787) (lf 3244369)) (node (node (lf 7010555477762724118670) (lf 138005219033096) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 9002947933666353479692) (lf 5839167571) (lf 5839167571)) (lf 132507057660081) (lf 7084306408210998558736)))) (node (node (node (node (lf 1106053) (lf 105563719991326) (lf 1106053) (lf 1106053)) (node (lf 7084346957107568115856) (lf 1130537656284774412) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 65426780905495) (lf 140749300678670) (lf 65426780905495) (lf 65426780905495)) (lf 2007157)) (node (node (lf 7527046280383705464964) (lf 1671244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564843) (lf 1130517866820010022) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 9002947946860493013028) (lf 1843423) (lf 1843423)) (lf 2056427)) (node (node (lf 999903581552459918) (lf 9150485872852442087464) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 1130534362313244752) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1153035867104346182) (lf 16577847527) (lf 16577847527)) (lf 3162407)) (node (node (lf 127554691580068) (lf 9150539929242110165056) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854107422429315212) (lf 114354578456584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091597) (lf 3244397))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 1130533258372415502) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711950549) (lf 140751447654420) (lf 16711950549) (lf 16711950549)) (lf 136905641074869)) (node (node (lf 96217938911371) (lf 6346436652957855711262) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107757) (lf 114361021718608) (lf 8389107757) (lf 8389107757)) (node (lf 2105569) (lf 114361021104184) (lf 2105569) (lf 2105569)) (lf 141304224686273)) (node (node (lf 99517145063557) (lf 95669054717996) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453641) (lf 1130537662727225452) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487820872) (lf 1153055660595642472) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309881)) (node (node (lf 97318390292645) (lf 136353804124246) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978771065159878) (lf 1098992666072973320) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 132507192090799) (lf 3539321))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 138005219033108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 17180327958) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775440055)) (node (node (lf 1225023080250834952) (lf 7896125284738862252062) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12953575583) (lf 138002668585016) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 1108013063494090856) (lf 7047258181) (lf 7047258181)) (lf 3482023)) (node (node (lf 96218610196615) (lf 7527091336166825705524) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638077641) (lf 140746883694600) (lf 15638077641) (lf 15638077641)) (lf 136905372803241) (lf 3293509)) (node (node (lf 61026049777679) (lf 16844783624) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716465226405969936) (lf 9002749775282748817420) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 132507192107185) (lf 109960827043856))) (node (node (node (lf 13624270987) (lf 112163071557696) (lf 13624270987) (lf 13624270987)) (node (lf 66524279119913) (lf 1130494776941264932) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 7231871364596804927524) (lf 1810525) (lf 1810525)) (lf 1693419988264484920)) (node (node (lf 47830836371475) (lf 9297969753449839362088) (lf 47830836371475) (lf 47830836371475)) (node (lf 46734412161093) (lf 1130537660042870852) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 9076689904751377694788) (lf 15369543845) (lf 15369543845)) (lf 3277077)) (node (node (lf 57727112241189) (lf 9298023804341949300790) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 1044925280483049480) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68726792478765) (lf 3318163)) (node (node (lf 8781505959783715618958) (lf 1130481581190922252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1153055654421626892) (lf 14430134419) (lf 14430134419)) (lf 141303419117745) (lf 95667175669776)))) (node (node (node (node (lf 1204359) (lf 117658348077086) (lf 1204359) (lf 1204359)) (node (lf 8855301943827363070096) (lf 140754333827084) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967038151) (lf 9076734911060837531662) (lf 14967038151) (lf 14967038151)) (lf 66528305913909)) (node (node (lf 1171471) (lf 1736788) (lf 1171471) (lf 1171471)) (node (lf 1466523) (lf 1130533259983028262) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 9076861023945032040484) (lf 1843297) (lf 1843297)) (lf 14020088513050138345532)) (node (node (lf 1581201) (lf 8855355982071061905448) (lf 1581201) (lf 1581201)) (node (lf 1468229559387742214) (lf 140754334384208) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781927) (lf 9076861042636729712710) (lf 16577781927) (lf 16577781927)) (lf 3309863)) (node (node (lf 3154485291) (lf 131954281152576) (lf 3154485291) (lf 3154485291)) (node (lf 14027415695) (lf 936856480001851400) (lf 14027415695) (lf 14027415695)) (lf 139104127590573) (lf 3342703))) (node (node (node (lf 1105927) (lf 100067101294636) (lf 1105927) (lf 1105927)) (node (lf 134702322573477) (lf 137999715434516) (lf 134702322573477) (lf 134702322573477)) (node (lf 2040021) (lf 936838887815544854) (lf 2040021) (lf 2040021)) (lf 134705544077493)) (node (node (lf 10671480967) (lf 8855193846986918133790) (lf 10671480967) (lf 10671480967)) (node (lf 12685058221) (lf 129754184507500) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 135251742343224) (lf 876647) (lf 876647)) (lf 1157563659344150720)) (node (node (lf 125906229436549) (lf 7084369473998944649260) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 140754334613612) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 1153056760375722092) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3506491)) (node (node (lf 97318390243469) (lf 137998104625160) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065127054) (lf 1108013059601661960) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16040943791) (lf 3416479))) (node (node (node (lf 40133315338247) (lf 131953475846196) (lf 40133315338247) (lf 40133315338247)) (node (lf 1107989974220161190) (lf 16845766678) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 936857579513495574) (lf 2056413) (lf 2056413)) (lf 1117028513516142774)) (node (node (lf 14026940559) (lf 136350046027806) (lf 14026940559) (lf 14026940559)) (node (lf 864796144030826654) (lf 138004547862584) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852564549) (lf 140750776483896) (lf 7852564549) (lf 7852564549)) (lf 3211529)) (node (node (lf 127004935774343) (lf 7822284277342989189172) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679563) (lf 1098956382188716040) (lf 1679563) (lf 1679563)) (lf 8855486620552901755048) (lf 3227975)) (node (node (lf 105015240155303) (lf 138002668584968) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 96766418944012) (lf 14027432081) (lf 14027432081)) (lf 141303419363537) (lf 131951059927056))) (node (node (node (lf 42334217707533) (lf 138551351017536) (lf 42334217707533) (lf 42334217707533)) (node (lf 11511308765289750364200) (lf 137999715598372) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389369941) (lf 96768029556772) (lf 8389369941) (lf 8389369941)) (lf 16712130805)) (node (node (lf 10256777044239291965458) (lf 7822239234749645635624) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 117111747322053) (lf 1130517868967493702) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 9002947964452679057476) (lf 7047274567) (lf 7047274567)) (lf 3211543)) (node (node (lf 31338833158153) (lf 109963377180726) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510062301381) (lf 891803990382395400) (lf 121510062301381) (lf 121510062301381)) (lf 62129722466349) (lf 3473761)) (node (node (lf 97318524526737) (lf 96767426265100) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308438262509879364) (lf 78069083848718) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9445818464107209818288) (lf 9150404794865009737744)))) (node (node (node (node (lf 1409359877) (lf 1294366) (lf 1409359877) (lf 1409359877)) (node (lf 12148170899) (lf 1130494775464869902) (lf 12148170899) (lf 12148170899)) (node (lf 15101255893) (lf 114354578178068) (lf 15101255893) (lf 15101255893)) (lf 136905641320629)) (node (node (lf 25840603750411) (lf 131956428636256) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056347) (lf 140754334040102) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 936845490657034278) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445872513900345131228)) (node (node (lf 1351717) (lf 8855392010868080934952) (lf 1351717) (lf 1351717)) (node (lf 14430036103) (lf 1130534363923857512) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642341) (lf 9076843033735778336848) (lf 66528037642341) (lf 66528037642341)) (lf 3457325)) (node (node (lf 11745452171) (lf 9150666034429723279432) (lf 11745452171) (lf 11745452171)) (node (lf 14966988943) (lf 140750642249736) (lf 14966988943) (lf 14966988943)) (lf 9298240007368016167084) (lf 3309941))) (node (node (node (lf 4764803079) (lf 117659287601196) (lf 4764803079) (lf 4764803079)) (node (lf 134152566751396) (lf 138001863180308) (lf 134152566751396) (lf 134152566751396)) (node (lf 1117015867253227720) (lf 11811618838) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 9150688575524852891828)) (node (node (lf 1187857) (lf 7527082316872943042590) (lf 1187857) (lf 1187857)) (node (lf 4362592311) (lf 134152231018612) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1044942877501489220) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 1026919682362613892) (lf 136350985551916) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13490512069) (lf 1130538762775740532) (lf 13490512069) (lf 13490512069)) (lf 132506789404841) (lf 3473729)) (node (node (lf 130303739076749) (lf 16844505096) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 140753863868424) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946281) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 105565330604086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1107989974220161190) (lf 138004279394326) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056415) (lf 1107994367903711254) (lf 2056415) (lf 2056415)) (lf 1112522164304265398)) (node (node (lf 14027202705) (lf 7527046293573482151976) (lf 14027202705) (lf 14027202705)) (node (lf 1441187619047702584) (lf 17181139000) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 140753058463800) (lf 16443580645) (lf 16443580645)) (lf 3195149)) (node (node (lf 819750800968704134) (lf 8855337974269622157364) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1663115) (lf 108856348950536) (lf 1663115) (lf 1663115)) (lf 7449976939) (lf 3457353)) (node (node (lf 96218744414351) (lf 138004547862536) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579145) (lf 140749300662284) (lf 132505178579145) (lf 132505178579145)) (lf 132507057856721) (lf 6641539514444890226704))) (node (node (node (lf 112709673787531) (lf 136352864600136) (lf 112709673787531) (lf 112709673787531)) (node (lf 516139) (lf 1130537657895387172) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 1044925280483213348) (lf 14832804045) (lf 14832804045)) (lf 141303956283625)) (node (node (lf 253979) (lf 9297978760649094119464) (lf 253979) (lf 253979)) (node (lf 125908377247941) (lf 1130533262130511942) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 1153049061109858372) (lf 7449927719) (lf 7449927719)) (lf 3359007)) (node (node (lf 10920940896786378424328) (lf 117659958689846) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 121510062301325) (lf 107763951239176) (lf 121510062301325) (lf 121510062301325)) (lf 132507057873101) (lf 3162467)) (node (node (lf 132503030849705) (lf 1130511268005314572) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832804037) (lf 1044913185855029262) (lf 14832804037) (lf 14832804037)) (lf 7986913395) (lf 8855355968876922372112))))) (node (node (node (node (node (lf 90119) (lf 136349106503696) (lf 90119) (lf 90119)) (node (lf 132503030833297) (lf 1130531059214909452) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 7231862345302922264590) (lf 1761367) (lf 1761367)) (lf 16577880243)) (node (node (lf 112711552835717) (lf 131955086458956) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548443) (lf 137999849816102) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 8560226089090658467876) (lf 6510338135) (lf 6510338135)) (lf 1024123)) (node (node (lf 10551960982613777399830) (lf 7822320299542938452008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026932878649892996) (lf 1130531063778312272) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577798375) (lf 8560226107782356140102) (lf 16577798375) (lf 16577798375)) (lf 3260709)) (node (node (lf 96768366002340) (lf 9150485886046581620800) (lf 96768366002340) (lf 96768366002340)) (node (lf 8117504253868195217548) (lf 135251742343176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104396091621) (lf 3260777))) (node (node (node (lf 2483200005) (lf 109962437656616) (lf 2483200005) (lf 2483200005)) (node (lf 1089971177462849682) (lf 1044920335231418382) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16711868617) (lf 936856480001851412) (lf 16711868617) (lf 16711868617)) (lf 139104933028053)) (node (node (lf 9731956871) (lf 138555109113976) (lf 9731956871) (lf 9731956871)) (node (lf 8389140541) (lf 138001864065092) (lf 8389140541) (lf 8389140541)) (node (lf 15101305041) (lf 1153049059096592422) (lf 15101305041) (lf 15101305041)) (lf 141304224751857)) (node (node (lf 99517413531813) (lf 9298275998224501112872) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 140754334580840) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 1153055658985029712) (lf 66528037642281) (lf 66528037642281)) (lf 3178809)) (node (node (lf 59926403915789) (lf 136353133035596) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966907023) (lf 140750776483848) (lf 14966907023) (lf 14966907023)) (lf 1957999) (lf 3342711))) (node (node (node (lf 4764917767) (lf 109962840309806) (lf 4764917767) (lf 4764917767)) (node (lf 65424767508519) (lf 138004547862548) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007711) (lf 17181310998) (lf 1007711) (lf 1007711)) (lf 113038991888536552793096246)) (node (node (lf 10035389073414974177288) (lf 9150449838557864919070) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228243487) (lf 17181925552) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1098992670099800144) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 10847144912192706764806) (lf 109962840309806) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14027399365) (lf 96766418583560) (lf 14027399365) (lf 14027399365)) (lf 136904835899561) (lf 3195205)) (node (node (lf 8707709974640019669132) (lf 11812429832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 936825693675880460) (lf 53331750363153) (lf 53331750363153)) (lf 1657386792527921232) (lf 98965710602256))) (node (node (node (lf 9597722763) (lf 138550679928886) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136297) (lf 138005219033110) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056395) (lf 1108015258624950294) (lf 2056395) (lf 2056395)) (lf 66528306077753)) (node (node (lf 1243022085866012676) (lf 7379508369780556333096) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 17248559281) (lf 1062957274601717828) (lf 17248559281) (lf 17248559281)) (node (lf 15906676901) (lf 7674737355146901635140) (lf 15906676901) (lf 15906676901)) (lf 3522833)) (node (node (lf 1384489) (lf 136351522422836) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 96768029392904) (lf 59928551661581) (lf 59928551661581)) (lf 9224444023324234301610) (lf 3391829)) (node (node (lf 8781505959783715651750) (lf 17181138952) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 9076734909961325903884) (lf 14430150867) (lf 14430150867)) (lf 141303419314385) (lf 7379454313390888255504)))) (node (node (node (node (lf 1138821) (lf 109961766567966) (lf 1138821) (lf 1138821)) (node (lf 8855234388183685070992) (lf 140746883817484) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104422856248672278) (lf 936826793187803150) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727329415221)) (node (node (lf 918828891648401546) (lf 131955623329876) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1564827) (lf 1044926383417786406) (lf 1564827) (lf 1564827)) (node (lf 1827031) (lf 9076734923155465437220) (lf 1827031) (lf 1827031)) (lf 2072701)) (node (node (lf 1302673) (lf 9298059825442386935848) (lf 1302673) (lf 1302673)) (node (lf 1468220762355195910) (lf 1130537660848177232) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040911047) (lf 9003056051943247773766) (lf 16040911047) (lf 16040911047)) (lf 3211559)) (node (node (lf 127555161366694) (lf 9298113881832055013440) (lf 127555161366694) (lf 127555161366694)) (node (lf 8707854109071898083468) (lf 127550328602632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104396091565) (lf 3211631))) (node (node (node (lf 13221601413) (lf 1376296) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 140747891392526) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843413) (lf 1108015258624950292) (lf 1843413) (lf 1843413)) (lf 139104664461525)) (node (node (lf 10671480971) (lf 6420223629252828135454) (lf 10671480971) (lf 10671480971)) (node (lf 12953559221) (lf 138002669371472) (lf 12953559221) (lf 12953559221)) (node (lf 17248821457) (lf 127555160834104) (lf 17248821457) (lf 17248821457)) (lf 141303956250817)) (node (node (lf 125906229469349) (lf 7084360466799689891884) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 1108015261108060268) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820840) (lf 1153056760107286632) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359035)) (node (node (lf 97318390292621) (lf 138555109113976) (lf 97318390292621) (lf 97318390292621)) (node (lf 999913480043151502) (lf 1107999865461932040) (lf 999913480043151502) (lf 999913480043151502)) (lf 16175194343) (lf 3187075))) (node (node (node (lf 13356032135) (lf 109963242962996) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418983) (lf 17181925396) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 891820483057057814) (lf 1827037) (lf 1827037)) (lf 135805995245751)) (node (node (lf 9731956877) (lf 9298113863140357341214) (lf 9731956877) (lf 9731956877)) (node (lf 12819292335) (lf 127553751547960) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1108015262517346412) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 127005338443943) (lf 7896026217641687826484) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044949476249747652) (lf 738668406630367240) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 132506789159081) (lf 3342661)) (node (node (lf 11142112669538808283150) (lf 138001863180296) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027432137) (lf 1153011673955860492) (lf 14027432137) (lf 14027432137)) (lf 141303419363561) (lf 112159850332176))) (node (node (node (lf 13624500363) (lf 117660629778496) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023593) (lf 96768030367780) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321749) (lf 7674593222366639472676) (lf 6510321749) (lf 6510321749)) (lf 1693419988130267192)) (node (node (lf 47832447049751) (lf 98967321215016) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734412128261) (lf 1130538759554515012) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 1153030369411907652) (lf 1892455) (lf 1892455)) (lf 3293461)) (node (node (lf 31338833174537) (lf 7896107283534492270646) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114897932) (lf 140748494503944) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129722662989) (lf 3375457)) (node (node (lf 8781505959233624260750) (lf 137998104690700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771796639890) (lf 738668406630432782) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9445818464107210014928) (lf 7084360451406527102992)))) (node (node (node (node (lf 80273610948740) (lf 131951999451166) (lf 80273610948740) (lf 80273610948740)) (node (lf 1466419) (lf 85221680791566) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 1153035863346249742) (lf 16577650887) (lf 16577650887)) (lf 68727329169461)) (node (node (lf 17043571204107) (lf 131955757547606) (lf 17043571204107) (lf 17043571204107)) (node (lf 2056371) (lf 1130534359494672422) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 1153055656032239652) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304224719085)) (node (node (lf 1843345) (lf 9150503887250951602216) (lf 1843345) (lf 1843345)) (node (lf 14430052551) (lf 1062977065811017832) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 1153051260267364422) (lf 15503777959) (lf 15503777959)) (lf 3326247)) (node (node (lf 11745468587) (lf 9298276011418640646208) (lf 11745468587) (lf 11745468587)) (node (lf 14966988999) (lf 1044942872669356040) (lf 14966988999) (lf 14966988999)) (lf 130307497500845) (lf 3457393))) (node (node (node (lf 1006706695) (lf 105564659515436) (lf 1006706695) (lf 1006706695)) (node (lf 103366241173668) (lf 137999849668628) (lf 103366241173668) (lf 103366241173668)) (node (lf 1843401) (lf 891803990382395414) (lf 1843401) (lf 1843401)) (lf 9298276040563618513108)) (node (node (lf 11745222791) (lf 9297915704756752678942) (lf 11745222791) (lf 11745222791)) (node (lf 16980091061) (lf 138004548419692) (lf 16980091061) (lf 16980091061)) (node (lf 1594336947366314084) (lf 17181311032) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1157563658807279808)) (node (node (lf 810742502202318980) (lf 100067101294636) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729796874249) (lf 1130537662861443182) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205353373736) (lf 1153056760912593012) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3350935)) (node (node (lf 130304007577765) (lf 85221680726024) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770662473870) (lf 140753058463752) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16040911023) (lf 3441021))) (node (node (node (lf 40134926016521) (lf 136351522422836) (lf 40134926016521) (lf 40134926016521)) (node (lf 135252682399922) (lf 16844783638) (lf 135252682399922) (lf 135252682399922)) (node (lf 1810587) (lf 1044943972181000214) (lf 1810587) (lf 1810587)) (lf 1117028513516011702)) (node (node (lf 114910844559503) (lf 6420241649148895789096) (lf 114910844559503) (lf 114910844559503)) (node (lf 1581121) (lf 138004682096696) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1044949469739221048) (lf 7852564517) (lf 7852564517)) (lf 3260681)) (node (node (lf 100617059360903) (lf 9150449850652492824628) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772262603) (lf 91262015422472) (lf 15772262603) (lf 15772262603)) (lf 9150634525732254580904) (lf 3260743)) (node (node (lf 97318524477583) (lf 127553751547912) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948553) (lf 936845488912203788) (lf 16174948553) (lf 16174948553)) (lf 141303419363505) (lf 136349106503696))) (node (node (node (lf 9887652990688889487364) (lf 1572928) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11511308769138242404392) (lf 1044925283906158628) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8389369933) (lf 936845490522816548) (lf 8389369933) (lf 8389369933)) (lf 141303956300009)) (node (node (lf 10256777044238822162438) (lf 7896026211044618059816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125907840344261) (lf 1044943975603830854) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 9076734940747651481668) (lf 7047274535) (lf 7047274535)) (lf 3277079)) (node (node (lf 57728185999397) (lf 9150503894947532996662) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323589) (lf 1044926379994693640) (lf 130306155323589) (lf 130306155323589)) (lf 68726792233005) (lf 3490145)) (node (node (lf 132503030849709) (lf 138000521592844) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916741) (lf 882783596853772302) (lf 14295916741) (lf 14295916741)) (lf 9445818464106941382832) (lf 100065222246416)))) (node (node (node (node (lf 2483101701) (lf 94569274638376) (lf 2483101701) (lf 2483101701)) (node (lf 16308936883) (lf 96767426281486) (lf 16308936883) (lf 16308936883)) (node (lf 14430150857) (lf 936838887815544852) (lf 14430150857) (lf 14430150857)) (lf 139104664576213)) (node (node (lf 9961376916589078724614) (lf 1835104) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9224227824150015983770) (lf 11812429880) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818512) (lf 1044931881714122790) (lf 193520556818512) (lf 193520556818512)) (lf 9445872513900345131196)) (node (node (lf 29140078370853) (lf 9150539916047970631720) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777927) (lf 1130537662458789992) (lf 15503777927) (lf 15503777927)) (node (lf 62129454227529) (lf 1153049061915164752) (lf 62129454227529) (lf 62129454227529)) (lf 3359023)) (node (node (lf 15772016811) (lf 9298239987019668127816) (lf 15772016811) (lf 15772016811)) (node (lf 16040730767) (lf 936857579513495560) (lf 16040730767) (lf 16040730767)) (lf 8855504637150434525356) (lf 3342709))) (node (node (node (lf 1543626759) (lf 131952938975276) (lf 1543626759) (lf 1543626759)) (node (lf 1098981675319574692) (lf 138001997414420) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778333) (lf 107763951239190) (lf 778333) (lf 778333)) (lf 9298276040562678857908)) (node (node (lf 9346855575561) (lf 7822230222052832739358) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362592303) (lf 138005085290612) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 936857585956028486) (lf 1925351) (lf 1925351)) (lf 3195139)) (node (node (lf 1026919682631049348) (lf 7527082325669036064814) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147973) (lf 140753864188020) (lf 128106595147973) (lf 128106595147973)) (lf 136904835915977) (lf 3506497)) (node (node (lf 6936768500368374268044) (lf 90170355646472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388905489) (lf 140753998102536) (lf 44535388905489) (lf 44535388905489)) (lf 62129856946257) (lf 86871082516496))) (node (node (node (lf 9740205152082650513412) (lf 112162400469046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737953558581) (lf 129752774836246) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 140750776483862) (lf 1826971) (lf 1826971)) (lf 2039929)) (node (node (lf 936845489248256140) (lf 94569274638376) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 175926223028284) (lf 17181925432) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 1108015258624950328) (lf 15638241477) (lf 15638241477)) (lf 3244301)) (node (node (lf 1035927981531660455) (lf 9150485879449511854132) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1679437) (lf 114354578178056) (lf 1679437) (lf 1679437)) (lf 16040960235) (lf 3391821)) (node (node (lf 131403384971407) (lf 138004682096648) (lf 131403384971407) (lf 131403384971407)) (node (lf 132506252353741) (lf 936825693676175372) (lf 132506252353741) (lf 132506252353741)) (lf 132507057856689) (lf 86871082516496))) (node (node (node (lf 112711552835723) (lf 138551887888456) (lf 112711552835723) (lf 112711552835723)) (node (lf 94905178124558540946620442) (lf 140754334023716) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 140748494667812) (lf 16980353237) (lf 16980353237)) (lf 17249018101)) (node (node (lf 1302683) (lf 100066832859176) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 1130534361642156102) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798663) (lf 9076861041537218084932) (lf 7986798663) (lf 7986798663)) (lf 3440927)) (node (node (lf 97318121824421) (lf 9150666024534118629430) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323533) (lf 108863462883336) (lf 130306155323533) (lf 130306155323533)) (lf 132507057873069) (lf 3195235)) (node (node (lf 132504104607919) (lf 1130512367516958732) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443482325) (lf 1062927584632946702) (lf 16443482325) (lf 16443482325)) (lf 16577896691) (lf 9150503874056812068880))))))
set_option maxRecDepth 524288 in
private def p26613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4c0b24dc5859e094a6e1c4b9097616e26e0c7370f1536fe3d78751062136f601181a7024536ee03380ba811b019c046465b8d121ad232bc6570982196a3d5c51502c90dbe165836e8e4b1eac3924db9838207240cc808a9b6f019c0454db58206022a620cc41198536ce0cc801698b700f462d4db1848e051a6d7c503062136b602483129b5714442624801828e1fce3a086d28fe320043f986110fe120063098615100136a602e87038e06369e3d886d49ab71d043c14c5b8622017462cc7510f5e1b4a62bc3370656274262ac19703c9312656c822b149531066638661199130e6262868b0c0a11aa619c34b0aa11ede282855285b70afc16d47a98f6e19ac365c6cb0f511a462398690983b1c04601c7af0ea1300622b8469070d1a46343869097f71a2c5fd4bff866a1f9a5fec4cd06620bc25fdc60108d51c9e11584cf004e0492386c2750e1a1ebc3934bf9832e01ac05d44918c661a82049c4910219023e047800f01252fd6395849a97e70afc6ad462f8c5e187c2624bf1855a15dc34a4bef854e11cc2438a17893a1cae16f84438eee1de439f436f832e07cc0f5436b86d6110c1b746ef881e1da437f46a389021a8a363c6890d421a8c2ff84e309891b0636a86bf80161b0435f46c389be0c0a253c4e103021552201c4cf024501560628039007a00dc2018c5517f201541cf8c5a80ab00e4201803d1882031462a80550cbe317c25582e70bda1ae202ac039080600f401a803b186e310401b8bf903ae368c62b84f1018a315405e805518be0b9c2f6821280ab00e4201803d006a00ec61b8c41006e2fe40eb8da318ae031462a8a1700a6015405e800102fe30cc62484cf0a661e143c386c10d861c0c395812304ee068c0d382d70422179462c4403818a014c01c803b006e00d42018c4318722fec28b8da302c231840bf8c351896133c60e8009000208ac092870901ce1b1c3774403807200ec01b8bf1080600e401b839b07323002201c517007200dc01a8bf30806368c253839b1805129e5f980350a2e100c0b0817f1b46285c0298055017a00e401b800107362ff45f78bf509e2133c29987850f0e1b0436187030e56048c13b81a3034e0b5c10885e517fd100e5f98517007200dc01a81d70806197c253814b180a300e5fe8c0317e930162f583430ab1300e3328c0506821c2e20b8320894f197c28b816303062ff46018bf488072fcc0eb851700a6015401a840302960d04190842b1219100e5f9851700a6015405e8039006e00d42538163030605fc5fe870b17dd0fee1fd840308d5369624a811a9b47142c0c181609b4301ac0ee80ba8967191c25985329b3f088c14f4d9b88fa0e2a6c3c21b04a9356e15382de8e53363c3944c5d845e3232627c1a304212fde4448075108128663c8872a942f090c062805300aa00e401d803d006e00d40008d5b142e31545fc8c4f188230dc0eb816502ba12e425f84ef0a2a142c0bf8c5d18ae30cc62484cf0cca14cc3c286c10e06048c0d181a71b36316250bc243007200ec01b8035142e310c61c8bfb1aed285e12180bd007200ec01b8bf1094f00e401e8037006a145c6bb816317ee0cec190839107360e5c6c38a19142e07f42538c3f882211aa5fbcbf7187d367601880169b370ddc2f2859e9b330c2c1e783089b2f11f42354d958f621baa6c9c2af02351e76363879c894f129c1ba83e29b2313b401883069b1b1db43a64d5b9ab6090c0628039007600f401a8d8d18aa35dc61c4d8d9ab6090c0298055007200ec01e80351b22310461b816502ba1454288850b02fe317462d8c57186636346244d918486356c01c803b006e00d46bb8bf187362fc26c7c7b10e053636332870a9b1317fc32c4d5b848603140298055007200ec01e8037006a36245fd8d8d07360e645f88c010a2e058c0c1817f17fa2fbc5fa870b0cbe300e3328667180a300c2ff84170cb11c2e27884cd0002356c29980750f16048c364c6c90e1501c6081807083a707540e9829e9b13031401c803d006e36226c6cbf903ae30da5fdcbfb03ae30e26c5c50f0a2e079a6c0c47906aa0f441c34d7d8736360237ecd7d0df92fce01c803717e6362a368c6fd0da21dbc24e4d8b807200f46204d899886361e6208bf387362fca6c2c6fd0da21dbc21f4d8388e621fa6c0c39903d52fde0eb8bf69aff02e40f54d7d8f7a1dba6bdcaad07362aa26bccd69093935de28b81648dbf1e8c36f4d5b89e2356a376c6ed01d535d63c886ec8f1b1e8c3c64d738bfe18da6b8c47b056e35be34486a29adb1ec43a34d6b8a2e058a38dc7b50e3535a63d987708ed31b2c3b44d679ac620726b2c1f905d1358e08888769ac31d343b687089abf12041c64d5d856235326adc001099a0bc42998d598e8e1ec43c24d578c260aac3494d55823e31e26a9c19703cd354628385509a9f065c2cb812b0381156e25c86548ab3156425c855a8f2f143432a46cd8d9a1e5a6a6c1970389352e34482b90b321a926a4c127056a06fa391c7b50e45351e10d8d45832e0ad414f4d438f661cea6a0c4e906111df638087418f5e1c32367c6cf0e811af635e877d096d1c863cc87208e3f1ef438f4d3f825a06323d9c7b50f6534f639c84a18f7a1bf2171c2b503810b86171827b05c1127e07e84890582041a21fc4a1087e127a69dc567053211aa69cc35b0759) (q (ReplayFast.packedGroup 6 0x142412884dd0aae154471a818684a3375464383b5009e31ec284805306460c84203870b191e30d41248c7704a2060c70e85591bce322c2ef8c8d191217f433184f989f21e7222dc22f0cc6256a1dacdd50dc50ec61d8845b0769375671c8c8698bb13541f9861892b705bc386c2470e1a018a3d7c0a10dc31ebc37047bd807a03843d0c24b081a375471446e38dc62daa375c5a90e2e1cdc3ca46e3990a1e846378c35190e014c1948c8118f605bc71185030092389c38787b10dd61b8c60f8dd701c2101c2068c8f0a0e256c62e80e68f3f1c5c30c87370f3d1e86643850b00a60c8c63b81830aae137c640832916d51cbe3de872f04fd1e762ae86470efe1e8237bc6f70f221b5a378c24908021b8c64686f10bfa198c39b87a70c8d1b8e1f88401183e32340708dfc80a7321c02986e3009e31bc5b5803518f61e740b78e230cf6017c64786d91c26018a3cecc6f18f630d463b879d0a0213f46478c8b0ba63962719c5091c6539662848345082e154425e86528f3b05bc122879d028d1b8e02986e3190d395e25f85529cab17fc32947478e8e38fa720c4db0abe17242cf4e1f89620c426f7c6db0e6e1d6c18746ed8136316a371cb6b190a30d43718c7b006a388c1a5843b085210cc6408e1f1c4631ec01a850b183e03843768c8f081a09246f746ed983e31ec720895b0e9632343c8822f07e61bb2720cc1f12b6323471bc4d507e60bca4adc4dd0bfe18f431b865904360adc11b46e3986a2dac64286e318f600d4711895b1c3f31bc0b7805f0fe6389a4adcc7b0a16379c6468c77183e08f41178e1f0cf610ac647840d12b51b8e0b38c3516d631ec01a8e2300be1b643b687150dc6389e1228e2880a7014c5b5475580c617f43238e270e2d1d1e0508ddf0ea91bce3a387b1009238da13bc7af0de5014e643805304ed094628484c70306094471e8e409ca709140a34e47805e391a720ce41191139460e585a89c8313446404e3b86aa0eca029ce3900a5376e01e8e448f3b388c6ed4793848a30d20dcc03b0a023772029c1b91c7606e4029816718ee1e4c1a28e1e8f273874645850b02ce05840e58c850f3a390427d8793191106e60dc803b006e39446374e1f9c6a15620dcce230372387c6424e5198ee393c6044e1f9c3e017a727c1d71b4506e671181b89c97092c6f68e291c43384c3ac41b99c42323c01e81b91c951e4e3ac855d0eda1e4c2d485bb19220b9c25686b89c9b00f402f4e4b89fe0c42724c4db005e0cfc723c383060d38867108e469c67137c7194e43891e11aa710ce4318de00ec7108e448ea336bc0dcc1b90ea1390e7218e47990a1c2e28383450e15390e01e8e431c8b388c02f4e43807a1b6c39b875b18ee390670e8c8b1c7f13ec18842518306177c2a9424f849e094414f4e018962316a371ce0118dd09de64386e304ed389e39b87a68eff1ec43bf84b68f3b136c0b38e268e9b1e743a646e39c721b8a71ec509067e137c2ab46e38dc6059c1a285591c6a31da71dcc6f02de31ea001c003014138e63418c908dc71b8c63d4e378ea636ba71ac5e919211b8e642803d02ce05bc6378c770a16058470e81d70396322c60484fb06221d443aa87af0f461b4c37180a10006016a6d8c03b00c714046d8406180c200040314e33867e1542718c02105e538be646822f183d389e71385529c5b17fc34b86369c4f176c6484277990e389c13b4e2b833e0a7a6d3cda70e8d389e61a803900c2387e36987af0de614241a28321082e323c61a8e1f049231ea70fc509068a0c8461a8039080e03dc0708c1e84ef3214643803d1c46017436c876d0e2a387c1218e2918de142c13b865f0db61cdc3ad8c351bda323c71384fb191632442e78e2d0296154c25e8e2a9c5b16e42618e2b861e101c3294e298a06051a70fc03d1c46017436d87370eb6387c6d78c6e84ef388c13b8c8f1c4b13fc62d42779c4a31bc01e8e2300ba1b643b6872d0cf6387c1218c7b04ee0b5c71384fb1916324425685cf0d71389e7118c5a9c3f142c70f4e25807a388c710805c9c47007460f4801848a20040304e218db61cdc3ad8dae9c3f38040b14e1d83b2368a6f9cdf30e2d37661228667045e1c346ec4e1b801a13a470cc4010611385e6ff805e83731ebc369805e835f06e40d7829e9c2b35b43a94e138eda1c52708c4c30b71383e01082f09c1b13242994e0b8a6638261888e0798061e0a702c59d1c07130c31b4e01830631da6ffc6db0e6e1d6c1884dfd845e03aa6fdc4f302f6191c13a85fb045218f26fcc5ff09d213126f7cded1bde03da002c03901ee001402f4df78042017a6fac24b1bb137ce39b878b0a5d37c6191833d0a6613346404def9ba61d5a6f6c4ff081a0c4a6f5cdcf007a1e246f4c05f04b71db436c425984b20a2c12d4de789ba1a042ab4de58c6e087c2d04de3848e05c40a38d5b0a6937863888ddf8f461b8a6eec16f028a376e3f9805e9bb313dc02281469baf038412281471bab03dc3898dd38f221bda120c12d047b0904141823c9ad7013c6b549338692137c2a8492f92662564156892e92670a9c15182a5126518fe01681368c770b042448bf48b4b0d541d745a18c7e12f431d44bb8b4a12ec2d0471d8f321c724c7c6130c2a263a6e8c3b5075a01b405d4dcf89ea14ca6e6c4ed027d372e03380889b9317fc31c4dc785a2) (ReplayFast.packedGroup 6 0x3ac60b78cde9d4b006c05f8ea498b331641884eab97723aac757cc951d5b05d466f4e9b97720c8c19683291d353a9601b8ea49d57337c754c167177205ec6678d2b1d4f06d47214ea59baa316662c805a9c2b0d7c1888e1505e13a8e014822b0249394e0228e529d4313ac09e4e9f84360b3c12b4e9d856a3532721c4e102750f9e1f38e4284f308ac393872904f13a6e6908cff09be324274cc50b09c2058c0b0813d186a04ea74bc4ed02793a5614681c49d2713b409d4e91836a04ea747c2e71a693a362eb8d348e0f35d43834e8b86f20f8a744c323067a0d0467f8d210b8237ea1c7c4f702e605121c4c38908a60e3a743c51701560582742c5910be530262668c091bc53a0e29b8355089e0eb2740c1e30a220592619c1e3186538167028de281e303840784e1f85ce046a2b1c61b098901a62b180688ec70b241744761804a0d8c3b0444d893611343b84761879a1d8c3b08d6d1806387a73fc21b046d39f628a81609cf7191c39a87869cf3067c2624e7783d60a4c0ce801701c639d622c8461076539ce6e38e709c1713d42668e0a9ce3124c0864e6f8aca01a603481a09cdb141426d85c90aa539ae26d85529cd30d845fe4e6786aa0e12732c2e71925398e23d869c9cc313242e1852c9cbf13941854c1f808a307a63dc4cd18f5397607686be8de30c442e086f09cb717fc33888f89c9f13242e185309c97132c33385329bc700946f14e4789260b440864e2f8d0638ba6f5c2451bd539166ca86f49c7f141c3398e549c730a4c129453786aa0e1a29ac537096214d23d8c6650f6138be2f485589c5b0d640384e2986c60bc270fce1f05e1389e34084049c430f044854e059ab237ea6fecdfb099a00a43c28d6d05e537ee26685309be3143c1904deb9b4238846de4de386c62ff26f0c5470cf61a046eec60b0989376622c8461075d355e1ae80169a9f02846f081449a770764619c51102c11ed622787b497e312342d2495b8a2e0c82400c5090641027604e86be8f6b114c1d747b189ee378a3d2c03b1bb91e8e1978dea8f4305bc400472d89ee1cb23ccc03b12b51e4602487a08f031a3469d445b8076116a3bcc0491c951dde0248e268d0f1a1c5f844918d1212423b6c4df1865042607e8108820f03f4083476b83e2353a3b2c6871aad1a4e34386928d2b1a1c34a47438ce238b2373c7430dcd1cde3bc87768db71cdc36d400b8eda002a3acc76d0eb11be63b686f88ebb1e643ae47198f321c62372c7990dc911363da844c8d8b1ed4362475f8f6a1d7a39ac7910f491cce3d187648dbb1ec436e44b78f0212da226c76b089909fe39a827e8e631ccc13f46c58e6209fa005c6c50015375e34b84e31c0937560218e3e9b7b01247144daf89a636f26d0c0491b5d024e07f80928d471a24351472782ee1c9a253c50b094d35de0258da081c70404071460b8d16182a2b3c68d0acd1a8634486a08d3f1a2434f469d8d121a72086c0ff02191a9634486a49ab7012c7274d4b809e35da6a3c4811a9532461bc8306991f0a4c14682548df71ae431386b6839313dc37d81468387070c14281c8991b114c1d94c898b6617ca642c5bd0a59320603280a098f713cc37d8df498df13947234c35859e351a38bc7370e2d307e0b88c8896d70d541c548f98a1a194a3d3cd5b0a611e2e0b88dd88e5b05c433280630df7356c29946f19c0e14c2204c4610835014e0298b6b081205ec63d44b38396028224cc49308170d541d6440996d61e2c63d8b6b183e0074259832300a60cd4640832f190a37c461a80e10812101c20b8c8f09e6092437880f70df61be439b876d0f4e1cb432385fd191a13a4648867f1bf51026259832300a62dac1978c8518f6307c19a8c81186a375428d832109de144c28b8c8f04b231bc0c6824908b6375c6fe8409081610e421a88f911ea11bc24c8e2387ea1dc43b3c7b50ecd37c602986670cca32346478e1b082e376e28983209917034c05d46d98926046a259cb6b00a6376c36c8407082e323c61a8c7b0cca092471184f3096531de0e681448db31b643c58b6a8db331ec36c8e4516d51b665b586d90f1700e461a46d98db21db438a86db0e6e1e2c6ed8053186a38e46448c6f009e145c63b8321191e13cc6f84c8989ee394a63bcddb0a2638e436c876d0e5a1b6c39b878b18ee014c02783211be213c464581d91aee090c13a8c891caa38ba71cc0530cca323c2898e389bb7376c6424e3980a6197c3338e551919376e5b5803d1c721cdc36d8dda9cb302fc02e4e2d89c638b271cc75b00a638d627a831089671e2c3d384b29c471cdc36d86fb0009384e00e805e9c1f02c400b4dfd98f6014c61a8dd50642144c28b8c8f04b2199412488fa9bab014c0278e1b18de37646464dc1899a383a644c6791921321e27a8e08981335646e7479d8db6370429847939b821b6a3aacda700bd0ed61d3846a8007000c02c4251808a375a029cc871c7209446378c7b16d600ec643805309ba32341da8c8f08b6307a1dacc87097a0ed428486e3882e194a029cc7b16d60ed43718c3504a231bc122804d181205bc01d8c870a12014c19185570aa2061c2dd85d30bbe322c64484fd039a157437581468dc709446378c7b16d6321c1da850900a60c8c19084070f261b8c64687550e16323a3aac16f0076140433187548dc70ed40298323190e))) (q (q (ReplayFast.packedGroup 6 0x96c6c786e10f12100c29881a3199e16ec69a839b1832019405081cb01ba0b9c1084371800634ac6338371192a133c1fe437197720c8c0018d2b066e34841978d15066a33fc5988b2f09da3644018837106ea0c241fb839708d50ff675a8beb000634ac5dc83371a420cbc68a8ebf00361ebc01c80591772000c695833519fe0cbc68a83371a420c8c75a8beb00361ebc5988b2f0daa1b4c6c78741024a30fc76283fd072210521fec37507fa0c0c2748ec9985e08c46994c3f800634ac6988bb9009e013461f4ec59772000c695832f1a2a0cdc69083231a62256c1cd8c3f99523b0c60c4415882a30fa75fcbb91d5b02fc7564eb5800634ac3d78bb91d6a0c8c19b832f066a348468a8cff005e0de46488d91060a131c2748c9507e234cc00f8c2f18ce08c407080eb81d6049275acbb91d6a00e46334eb5800634ac75f8c95099e3ad43d78bb900be1b546c7812519be08ac6174ebf9d6a1ebc5dc8ec5183200dc02f8ec518323afc6674ec5819e00b466781b51b953afe5dc8037005a000c6958d310da6096c3a087891d7e32a4761c1cd071d324619d8c909d7f34c40018d2b09e21ebc0da817f0276131c2758cdf0a66199c6994eb597723a9600e8c2e8de313c437840038006333a74cc4d905e2048c1af81a3011936fe6df8700992300bc6484e2f83023a621dac3a307691c1e11687068dd3137433e855083ab01645dc40038f5e34c40018beb03aa06140c18c9519be32a427e8c2f04563b145dc801b0dd2039c0708c669c5313641784e1789fa006c05f8ea48e0f135c09241d583aa38ba1a1c329062107560ea8c9506860c8c5dc800317d6006c38387af1a62031402e86d51ada1b5c7648cfe8daf136471441d59772000c5f5801b0f5e1b5c0ea84ef0a1234543838e171771075627081d51a4217ac2aa81d50687348436b8bb900062fac00d87070f5e34c41a18d1509f6385a0eaceb519fe1b5c0ea84e11772000c5f5801b0e0e1ebc1dc80c506c60e2402e87e90daa081c6b6855305e2135469a867d1a653ad636b81d509c2000c5f587af1a622ee475a8ebf1a4203147618ec9867e3454763c4fb1d653b0e2aa82070fcd3afe2f583490aa93ad636b800317d61ebc5dc84ef0a12142c68a8ca91d6634841a48ebe9d67006c0628c5a8daf0c8c717435786ae159a0eac4e1027604e400686d71952142c0b0816303aa301610d82568daf138409d80311a6213f467f800317d61c1c3d78bb90dae1b4c3a081450396073460c8c051a420e240628ea786c6034c3f44c058bd6035e06b820e8daf2ee400d805f00b20ccc19480bf1a423ab468a400397723ad40018019003e3a9c64a400399be000c75a85eb01b61c1c3d78d3117721b5c65484fd180a1b4c02f83231d363454284839b0aaa306427081cd192a3acc0a24c059a6213f400187070f5e1d046018145039a30641cd8d151d360c4236bccdf00063ad42f587070f5e34c45dc850b1ab63064761805f0da61b5c6018a191baa34541a18c051ad6129c2aa865f0486325426e8275045a34ca761c50b06463a6c2ac84a70aaa345432f8c95098e13746b58d33048608b409287298e5209d2383cbb9007600dc6548d5b183103ae38380ea9d6b34c40c18ca909fa2ee401d8185192a007c66f80030bd6036c3d78eb3028a073460c839b1a2a3a6c3a84eb39772007c38787151b1e096c02f83231d653a6e5dc8e9b065200bc67f4eb389560f8c1bc8cff09b23a8c61740038f5e34c45dc8d21000606140c18c9519be32a400f84fd1d660c8c1998cff005e137c1848c2f07e2319c070822b1ca603ac6ba87129d6734c40018183195213f45dc803b030a325400f8cdf0f5e3b1a627cc4f0241000e6908bb9000632a46ad8c1901863acc5dc8d5b183200dc28587af1a623ad467f802100ba1b4c6018dd51a2a0d147174eb5805e137c1a58309086a155a759cbb906460ccc1968cff1a2a00bc26f83091c7a013c75940038f5e34c45dc803b09fa3ad460c80c3039a051438887151bbe096c0014eb59a6213f45dc803b19be1ebc75a8ebf1d86345419f8cff00423b1e02f86d31d8b1d047298c669d871ebc6f58c669d83072c3d24ebf8282337c63382591d7309144794eb597720c8c199832d19fe345401784df06123ad40268eb388422002757c4df19fd3aae27e803b01863a960e6805d0fe60512717ce2f1a691ebe5dc8ea51d5634ac75987af17d600b47574eb3801a00440078bb9199e3ae467f83331d6617ac6904eb9977236747574eb38646059c5dc83291a2a14242aa8cdf09c205d464a47af999e3aac6958019001a2ee43d78eb29d5b0e6c60c4da3868a155a3d7cbb91ab6368c60c81cb006e019405f805b0f5e1b4a755ceb917713a966988bb91d562fac7528ebb1d5a3254191816717722cc45978cdf02de333c6548e99094e013c2f58d15065a3482756cead17713ad65dc8e3d180a33fc1998d209d4b2ee400d8ea51a2a3ad460c8037017e016c36a86d30dba1b8475d8bb9017e019401b8ebf192a05ac6548ccf009e12cc6d14ebf8a122ee400d816709c204ec0d1807906be3af467f83631a420d0c2aa85eb199d3af619f83069d6b2ee475e8eb51a553af60268167177205cc6548ccf03ae3ade28b81609d4b2ee47528c191d6e3aee6958eb982f6337a75bcbb91d6b333c6ad8eb39952) (ReplayFast.packedGroup 6 0x33c45d483291a0d3ab61998331176d3aa667c8b9d066e33f2752c0a7063a0ec2690c20b1a413a6e6f282369d1f13ac09f4e8d829a061a0f6c151030d07a60f6828d03d13a2e05585b3040207aa4afc14b04b1252e745895f04ca252a745c26b04be25ca744c14b191e079a740c4e1027d397628d86689cb3047c136852718f938761598d6e9c33012c0ae4cb39ad60ec2658ccb10d2e32ca708c2ad10fd3756273813a9a87130470846058c0a0fba699c4e7027108ce10c826104651a1e09c84eb09ce1a9223bc4770d0d34ae1ed85b301560eca690c54d03210c7e18f83b09a2b18a4350407186ba02940384cff82ae371266fc58b0afe1312155c2ab0c2e1a4a3d2c2b90f4932560408c94999f086c654c127046d325603d801698cf049c0c34c4f843608ea61bc4e5061130ce6a18694985f11ec35047258e4a1bfa3d2c47b0f493066288815e97d708845dcc3e901c51eb636787ac8f4b1aac3d24b75837e139c09e4b5d8a4e171a5abc12704712cbe18d84c48fdf012c00b4729897a1ca23d2c58f1add1e7614981c08ea311d4308869287f30fe4235473189d604e2394c4c30b351c860a581e48e07138409c43fd87fa1c0c024804716ad1c0e1fe8b75008a2d721fec039007600f461b42c38e0e08b439441d589ba1e7203bcea30e060182001cbb91d4a000c03b83a91a2a2ee41cf8d21065a333c16180771ab632a41fe81d500062ee41d487511a290ff6001807707fa2ee2161c07700062ee416183fd807a0ff2161c07700060ff45dc8ea5177234ac19784f51bfe0b0a1c7c04b1d010b0e0ea805f17710746267801f0daa1b4c6c78741080604941c782a9032a0742050c0a100bd074627b803b071e051c10c82c303a21c84398479d8a0a173c33e85528dbb17442aa43fd875234520eac0770006059c13b81d5195109de0258c3283ab3ac45dc407787fa32a45dc8c19006e30bc00e8cdf02de01dc05e8059013a319a0a1c02d0275027636982770e821b5412280e102860274078407780ee3a3c6674077985e2ee466f83fd195205bc00e8c19006e1fbc25881d51a42030c02c86d50da6363c3a08145199e072c36e8211034601dc0908c948dbb3a340014077977230bc00e83fd1952337c0b78c19006e030c02c86d50dba068c0da8beb00ca01da0eac7ef096230bc5dc8cdf07fa32a40b7801d183200dc70e8ccf03aa017c3d286d503961b746c782110346048470c8c94824308ac09041d5999e30bc70e87ef098e2ee466f83fd195205bc00e8c1900060c8c3ce8d2b0a0a07542aa86d50da606146c78741192a396411581cb189d1e7619184c7099a133c2658cff192a1e7469947ef985e2ee466f83fd195205bc00e8c19006e1fbc6908e1d165e34ac72e805900be02fc19a8beb19fe12ac6ea4e5d87fa32a45978d2b0fde34846678c2f1c3a2ee466f801d183200dc36a86d30dba363c3a08727071e32540e58211034638660da8beb00ca02fc03b4b2f8fde34846678c2f1c3a2ee466f83fd195205bc00e8c1903aa1b543698d8f0e8238640e58e5883ab2ee401b800303aa017c05f8beb1d362cba72cc3fd19522ee40b78c19006e000c0a28503165d387600185d9199d1fbe6178bb919be0ff4654816f003a306401b80030186016412d87890fde16ec66785d31a5613dc19b85308fdf333c3f78d2b177230bc00e83fd1952337c0b78c19006e030c02c86d30e821b546c78e190396050c1228c669c33084c10881850346048c64a47ef977230bc00e83fd1952337c0b78c19006e030c02c825b0f121b4c3a086d51b1e13dc3938337071e051c64a8ccf0a66072c109821104c2099409387ee9bab0d1c74544b389da12ca69ac18102790ff61fe8cce9a63199c00e87a2987f13b4018830a9663006c62d46e183420a7a1fec00318322ee41fe86e10ba63aea3d7c56503411b8600181d90a22059c0b0804f001a2ee475d8d1518ce059c5dc80371662337c0ba8c951d522fac00d8065017e027e02d86d50da6300c370830f1cba027a1fec0030a2230641fe8d2b1c3a060c2e9804f1a2a2cc43d786d51b1e34c461f843b0f6d30fe5dc84c709c2137461f8c949a63000c28881830ba62ee42538555192a131c26e8c3f803e3b240924b3197720c8c1948eaf0aa90ff60018c1917720ff43d78337065e3484597c3991a291ebe5dc803706e22fac3d78c95003e017a3d7cbb902fe06d4016813b09da37dc67f43fd800607642888bb9183200dc3698c030f5e32540bf83fc8f5f1b546c78cdf0e4e30ba1fec161009e34541978e348007000c63340d783ae035a1b8c01b006e3962050c05500c1000e1b88bb91d6a2fac00d87af0072017c0508c95177200e41b88eb517d634c40018d2b09e21ebc36a825b1ada1e241fe8d211d660e5c6f18d15098e132c67f8d3300623a2470c43fd87fa333a3cec401096700c418443fd8da61b846018741014232545dc803906e23ad45f587af1a620ff460c8dd500ca02fc70b8d15195230fc28b817f096605821fec6d318060dc469880031a5613c41cd83111a2902865dc803906e23ad45f58d31000634ac27887af099e0e5c69080a11a2a37fc3d7837117723ad45f580390036017a1cbc01b09e203142e0879d00b902865dc8eb517d63ab40018d2b099e2ee401c83711d6a2fac00d8d3109e21ebc02e86d50da6)) (q (ReplayFast.packedGroup 6 0x115c039838b0202040c1838b17072e001c6ce81851d4e2b9a1cbc03b02820134381430793b6031400d803b00ba1b546b680fb077211a422b80730716378c5738d9103a310cc61f40fb93b6006c062809f136203ec53d8307162e0cdc0bc84cf08422a4c01d839703a20172210c09f145601cc08180ff0096001c0eb8c8a867f075c0258d3b13d50c1e04f8a2b00e60c1c5498d5b00960972183ca7b0d7e2b9c18389db02d60cfa183c4df13b60ee4234845700e60e2c22f829508ca0c8c1968421060e1b0c57d8781001a142438584011bb90cfe4ed803b09be006c062809f14560ee4234845700e60e2c02e86d318060cfc18387cd001a034c003433f867e368457d46bf93b6006c062809f14560ccc36b8ab50e9e356c36d8a93007605ac02e409f93b602541dc846900e6117c35f809f04ba353e02783ae813f02541dc846908be0ecc56986bf0036030403280730842027c0b3817f03060dc453d8b170daa363c3938a44813f076401b873d15f6027c52f46bf95261afc512c16f15a51afe5498037018201940398a2516521afc210c3b908d2115c1c58323065a0cdc1998afb162e2b9c26f8ebd0d8600340038df10ba6108471946bf80ca00dc52f801b06e21b5435f80e1148928960e684fd1a9d280626481730a6127ae234845f0e7a0eb24e9c52d1ab2378a4dbcab1065e2aa239ec04f1d6d1c7638e873c936726dc4d980bf0182274a4d9c9b3018628024dbc9b713d6031451247f385ae046a3c8c0a701bd1c0e5498a5f15f62b4c5848503065a1e822aac4db052a1194282870281d3136c2aa40a184ba27d40508a1f017e271a050c04d0096271c5548a8114a6031455680a1018a2ab4281801b095635d451c8a9f01c205bc729879104a21c3c56084071b2a19e421e83f101d10286281801b06460d345588a9f02f6394c3f980a09db30a64147810301fe02ec1d481e69c03017436a8d6d1c020bc276bc4db050e115c2aa8559097e1a0434186a10b351df63be814493e3007c00d89f09da3130c2d14d75850e0a3c07f80d509560ba408d4931803602823a5c55f1b551d0e5528aad0bf71394498425d84ba2ac42fd8c01138d17ee12e8ab11d963b246ba801913ea001c3a18323138e0cd419b832f154a2ab4554803106ee29bc18185fb024a1c2412d874a8e8709745588ecb003227d400389c701421d0c54f4ec9899a133c552803114dd36be09881be8e87096c3c486d51b1e35b400c8daf154a13341798de307e22ab476485330e8619945604ec989e213d455c839915511d0e7258abd0e862b126d7c03114de1c9c51c4d759d96001c27284e7006530060bd8a9e868f13941a3893186ee0c1a2fdc401147208c455e425d8202040c12e801689a705d402f425d938e17ec0b3825d154a27d4003846908be24c455680c50666134c1a28aa9007a24cc28283ac9267136c3b085bb1286154a269c9c7000e17ec498816709b6134c234845f0a0a14241d6493182ce136c2ee834d0aaa1c1654f850b02de2a0236fc4bf0b4517ee12e8aa5003227d414c828f0bf613bc282850b0a12079c55489c70dbe3b2237bc323068a0d345548ec7155917ee12e8aa5000e136c4fa85fb0b92157c382834d155a300401983630b3e04a441445fb947209745528019000e136c4fa8ab90bf6271c4a187bd155a03141998ec715520d142ab86f703022a023dec4db0bba0d342a845fb8066097600384db006229bc4e38079069617ec12e89430aa11c1626d829508ca1c0e2e4855f0aa237842aa46f7807620043858a53080e2b040708ed504961bdc07b45fb9472271c28585090a0e2a042fd8aa88dbf040c07f80bd017e02ec50f45d1848e2392269c55504bb176c56240079d960974552803114de271c003807982ea2a7a003cecb156a27d412e8aa5006229bc0d389c7003236bc38287090dbe096c2698ab10ba22ab41b280c5066e01e4003805c8ba32ac45378daf0e12096c4e3874b15520cbc38144d3806229bc55a89f51b5e1c2412d8a39138e00642e8874b09a62aa42858507150217ee56087bd14a517461a589f5156a29bc0d38a39050e0a640e2846908ae0a541c58aad0d860d942008abd047e08c449844d389be29bc55a8daf0e12096c38084d30e962aa42fd85d11266250e3418ac48bf72ad4234845f08ae11943c08ab9098a157427d85fa8e970e6c5298a1f017e3b52381ced11b5d09764fa8ab51d960a1c14c81c508d2115c17584d106ce0e3476c81a714de28e44e382eb0032115c232874b04ba0bc43a786db0e0604e42758abd080a0fcc4414703938e00640b380a084bb0a641478295066a0ca41998ab115522ab438183990e160e6c0c08d7d15722b0412e8a1f153e2a040e6824712851d2e4e38287052a04b43a5833506522ac455485091dae08ea3a5c22914720064178874b1aea039c0708a529db3115c23482eb071a27d455a8367050e0a640e2883a9daf0c8c6f34ed580720162769c367066a0bc2768c70904b602822fdc5fb0d793b3e2448eae9d9b105c12b4ecb8202040c00b4ec98652316a248c47f056e1242762c14b031d3afe2be858909893aee0ce81ea8af7161c2bd84c49d6b188431884c49d67130425c863c819310fc06486e78dce1dea758c05701993abe08486fd8dfa126a71dc48f08120eda683c3d31c7533c616686b89753) (ReplayFast.packedGroup 6 0x1e44db8402937f001c08180bd01121e846b083828807100c02e49b7800e1b546b68382880704040818035002d00de0ed89b106e2018403c8103012236d40d180bd136e100c384825b00ba00ec01b80cf143526de0038103012206f4537437180c20cec00341db80c2001c1b8855f03b51b267048e4a83b701e40038103155200f427a86c90676017436a825b1ada363c3c487a1070602440178ec9154a28e42988dcf05e638dc2dd865f07e22af46eb81da87070d7c1bf8383155a2ff455247a180f2001c0d181bd080629ba19dc10306751b2601e8007020602f436480190042022c1c18aa48d9302f403c800702061e8404584d701120d7c1c18aad034606f45528bfd14de1d3c36484028f4302f427a8079005a29bc3d0802f154a3b2427a8e1486e301840038371017a2aa455c803d137e00644db49bf88d2117c26b83ac936f13d403c8007005a3b2453786f1155a0dfc3d0c08f034636fc201437180c201e4003810306e20cee00c8021003e2a945378383037a0242030c33b1552097401a80a100f22ac419784f5166213d41978dff00c227e23bec4cd05e119de2af85cb0b710dc64db8aa915622ae42788c5a86770dc412e804f0cee01340068079000e0e6419d877d15010cee19d85fa8efb2ae44f8825d006a0284381871504b601743a6cab1066a2a92381c4fd028a1afe0e68a1e8cef0974026804f006a01e400383710732035c55c8aa51502287c55889f5066a385a06bc33b01ad0dc6147825d009a0a6402781e500f2001c5408a1f156227d45298aad09ee006c19b8eab06e22ae436a86d304b6157c2878d6d0e821e246f18df5154a2b046fc8abd099614c42dd85b88ce735e434a40d786ee364203cc00701ae271c03c846598022ac203cc16708d20a1c22f845709b601e425d825d138e119428386bf009e012c381855f0b9239b407486770ce61a842cd83cf075d1c0e55c816700f212ec4e3825d0d7e013c55484650e06141c26d83230e0b19ec2ab470389f6059c03c84bb138e27d400d825d006a028462c4465938e1c1423246bf950205bc54f446580f2059c25d825d001a390c26d846908be119473685570f7a0d141d6446589b60a5423286810c1613142bf843b01d112ee016870280f3271c03c8a6e867f3ad411d40eb806203aa06bc0d7000d0856025877c841f06ec1bf808e81af059c234828708ae0a5406b820f09ce03ac0db802d006204e41c3823b09761afc19f82148977177c25d86811cad1afe50489d7138605c44e5421588d2035c107816701d6003422f86be841f035c0b3846908be083c19f874d139627ac10a89d68e9b035c0b3820f067e11a422f874d042a297a3a6c0d702ce083c19f846908be276c10ac7a1068a0eba107ca6b137e270c0b489ca81bb1d3462e40d781ba035c07f84ab02360b9c4f340d78bca059c53984e701d606dc016800d0272059c10781cb042a0a1c14a823b14ee282406b8d3b140a0b9c56e4a0582f628145138b1b017e019401b8a2b06460d043a38af6945711a422f8a2b076d28265048a4494ef0d34340855894e7059c53b834d0f4229ae539817502de29aa539ca8502d629ca53bc9db14bf2b3c0bc8a7293b705ec4ed4a45959e05cc5424a2b82ce0a3c14a817b02de2a3c512c5171ad6013c7668320941305ec0b78a8e93d705dc0bd89be93b7275c0ba8a768f43177c28580e88efb040c07f81d701751c0e27381bd0275135e1bf8db48977177c26d859e83b70a1c22b84bb0b3e138c35040eb836e375204ec4d7046203aa003cab5000e2c2407f80dd013903ee14c82870206022c047802d03810276255811b05ce2cca003cad30e06001c504802f0f4226c454989db0efa076c5158037018603ec53d801f14be291404e805893630404081804f002d1c0e38187a183b6117c23483b9075d1c0e07d8a7b15ce136438180bd13b60ccc3be8a4500ee2b4a3bec16703b603ec53d83b908d2117c0b58ab51526013c35f47038772115c234838515ce076c51580fb14f6001c5048299050e117c1838db50346070400689db01860ccc01b842102ce05ac54986bf9a760eca210c4d9005636a409141db81f629ec0038a090772040c07f8ab501a20c1c0d186bf009a108405d8ae70396076c0eb802b09b22ca454984fd13b605ac01d877d02451afe0038a09156a034407d8a7b07721afc4ed804b152605ac57d89db065a297c6f58ad28d7f11a422f810301fe02ec0ed83ac8843001c504802f0202040c0268016860f11a422b8103011e0224017838481f7001c50483b908d2040422b8103005a03ec6ce830681f703ec1dc846908be0ebc0038a09005a040c55a80d1036a02221cbc095075d0c1e1c28397012103ee02689db006a001c50483b901f60c1c1cbc1b5156903ee51580c314be03ec1cb8a9308422c5c27b87a115a510860c28ab481f70e5c5498007141200b419180fb006a276c196833706662bec58b8ae714be013470d8a2b148a030c00e842102ce3b5404e8ad2884313841438295047604f21cbc3b908d2117c07d804b1a9d0c1e016846908ae040c0488e93070901860bd806081f7001c504809f805a3b2a003c3b900e6027c51580fb072e0c1c549804b000e05fc19f439781f6276c1dc846908ae01cc1c5832306663644573430793b6289407d89db018a027c51583b908d2)))) (q (q (ReplayFast.packedGroup 6 0x2e426e6c1270406070a13ec1a904fa0b7a6dfc591038536d61aa838d14ee12ca18fc5b7002e2ccc18f4da9833e159a6cac3bf1d6135ee2ba8b5c9aeb04b411b4d618d2e08f26a7c127047934f614982369a6b38f41c44c918b1a1a8a3dec28b05261ef2645c45108c20e32642c7a1023517c62a685f099033aec00b4bb9843a2ee262ec68d03360a7a62dc28b050208ea4f8c60d13e131660868ae7816a2b9a604c2d91a7a041a0bec0570a5605f2600c2c702112d5e3d98694966702dc70740b3820208746a240ad816602b2598c131047929ee04d82c714f50f761ee8e849653071c2f181be963718dc11d4b178fde046a552c47d15492c2669e82de95f707f47624af78a8617ca573c0af002d02b6056801695bb2ae4569c293050a08ea567c21f0c15037606e89ea94e71a543ddca730f75159e1ad8566958b087400b4ab983ce2ae40f5446988ae11a4183838a834339e414f406f9cde0684037838a958300b47214abd805a372a55cc04b02c52ad610f829e956312f425c8658955b193411f4aa9853e066c2624aa585ea0e1254fc06b03412a4e09881c2951f066c1ab4a818a9e07f42f94a7b8916042253bc3cf16d529ce36782de94df0b4414f47438406049c3a1823694d7153c5134a5f805a3a42529c0ef0916041a522c21b128528e609781908c9b0a4c0e346498c9219342624a2b8b5616bc2624a278406287e09381909437123c1d94a09856a07dc09985b1832e07022d6c5ad0b6213123b0c3250ec10dfe33f837e86770cac19d4a0189ee28023a3c0430e8d28161958c0893f30cc470249f5864e382a3d5c1f70f55108627884208693132c1a44343807a0d0a4f8c2b516ad048601381208e9b013c74346d780763b0a011c0230dad1bde15b874c841f11e437b40db81b6083a23ac02b1c510aae23a82aa93d700a471b49db89c234d24ebc0471bd91fbe24987ee939700c4749495b809e256a4e1c0311b9926fe23883c1093912be25783e2936f0adc319823a9287052c6e249338c92193475f47ef85a602e408644198a26106419047bd843a1c423d5c14f0b62354a207c48901de103c24f84410df91bbe37781068f4f098c1704721859e1c823d0c2d104a51d36314869e8e870a4c141812703811c460f381eb00ce1fba382c2b50f3a08e2381c2b5024e1e745ab46f786aa0f441c546f180961eaa2e4c5c907651afe2cc86a28cef1b4408445fb87a62daa2e4cdbb009a0eb21c0c373070211aa2aac04f067a105c4ad44d989c61d2a26bc01f099e1e8a210c4c919090f9e23e835507cd100e28387048707105c32b437f8d2e0dc625486b0869313cc33085328677012437841e38f4e05120edc3cf0b49062e12281c88247189c350410386ee166a01bc037138d01de12b8d4a80c3013476c4037806e001c0c5834906762ae4030837f04b90186003807703c601840c58aa903b60d24234845f18de2a9408180cf075d040e03c80070206022c044835f034606f453784d902450cee00381e300ee0d24556806103162aa40ed803d00f2040c27d8ec718b60c444fa80bd01861d4c6378089143e35b46c78aa5037a3a6453741e380360cec4fa407786922ab4003806103162aa40ed803700f20d2c552802100ee141c2018eca80ef0e0c01b834b154a00841a4800700c2062c55481db08d2117c0f18077075a001c26d8079050e115c2af85c906e2131436385ff0b36167455e835f034606f426a8a6f02470bc46b0812283c70d240c5846908be0eb403c818b1552001c03081db06922ab401b834b154a00842018421158213fc1c18c5b01fe02f40618a1f03c636ea210c4211581100e56084030186287c025842195021de452944039c4a2b021c1c03706962a940108349155a001c030818b1552076c01e84db00f211a414c828708ae02844fa838700ba1bdc1b186d50da62ae46b687410abe141472082f1098a24cc0df84d503022af454f8a810bfe018c560437f8a0a2b141b8c46908be19dc05b83ae869300dc1a68007006e01841a48aa50042062c55481db007a01e41b8835f06fe02847004371800e062c01b85dd08d2117c25583e301aa15541db4349869217ea0edc32306520cb43a1418b83160c8c03b804d143e01844d88a81007600dc03c80070aaa2ae438181cd0e22377c0ed80a1190227d20edc3231362040c7248aa506662ab42ee837f1dae02440de8186831701dc0268a1f00c226c4540803b006e01e400383450aaa2ae470b870313ea1c5419d825b1d56017455680bd09ad01de7658061806e001c006825d005e2a94030832906662aa4556850912861ef2030c00d04ba28e40168a6f005e2a9400c8079153e018401c8a5280c301846f4870880c313647514037800e018401b832318de1d3201bcab100c2076c01b8077000e2a9455684e5192101de01b806100f2001c0818077001a00d4556837f09ae024405e81a3037a0e0a03bc03703b60dc403b803703b6018403c8299051e079c5408aad15723b2c016818b06820e6c35f88e087071084537407783b6018401b807706e30e645564077936200b414c828f00ee07ac0c8873c80ef0c346bd403780c2076c1b88037005e0e0c016807914de2a947648a3900ee2a7a1c1c079000e02f40618aa5143e0ea455c84f10b8237ec3c28d6d1b1e0e0c3d0808e806f01841b88037137e) (q (ReplayFast.packedGroup 6 0x8f27b9c2ff1b953dc66c8823c9edf04b4019480d8ef61b3c170880c8107020c00b4db988e620b236fc4b90dbd0ffe0e181c11b720a4c60740bb88e611c4445400f801e003405d43f987fe0fe27b6c0c9105201d440f4f6b805e34f45944f6989ca17ca554c2b515513d9e4a0826319362dec6578cad066e22ca69acd350be53d96239846f11253d8e635863b10113d867988c6701213d7e20483ac9ebb0e8c6504e1589ce06cc2d14ca1882a10f20d9c2b5036604c47a648b189ca0c0a131c8b104c620221c8c391082a0c7407d825c98e30ad46e681271dae3b2a635c2a5054e210a37ec4890dfa041a5b6c07510212da6243849a96cb2db46358b6902da05e45b24c6b96da05ec0b88b6496d32da40b98c6a96db2db4650816902ea2d925b6cc7d18e205bc5b647e9878e0eec3f441ad81fe0ad40d681311c292ab615a802f15593d6e27885309eb304cc26e8704993f176c2a283090711326e7ac8c9b193e05ec5b84f599eb22e0c0b88b7a9eb305cc0b78cae95ef162457b4f57864213041f74f55802e3d4e10e80e2998b0f0c4628cc506ce32ea7a8c04b1c153d3e2398dec9e9b2b1414f4f4b981e2d446f284e309ba17ca7a4c4c1097218da7a3c45307591eee15387bb1bd93d16295866e9e87379411e494192823b3a664ccc9170232746618cad0cca1e624a0cf3d058e0b144a048c58786032233bc489058219da131c26f04c62312463c2bf054a06547718f4317e922be45782631175230e1638ece916322c4463826711853d0e39c844708921cba7a0c3c312093abe1e180750191377e3bd86cf05c12686239847108de2682480c2c1021212846ef48f191e22404458848b058a3aba79fc48b058e3aba79ec48905823aba722c461076d17fe11d85ff1b352ee65dc8ae69b373b7c58d4d658e6e10fa073ce4501cd26264c9893908ee2622315c355010a0f546cd4627877a18aa22bc47f0c4d01e622b8d6500f118e627586389e7702fc5f44dd59baa304279cccdb045630b279bc52b17513cd615882e8994332840b58b8e9e671654312869e9e6304b40c34f2f8c0e089a126c2c504993cb6316823a9e571cc4699869e9e2b0acc1648f1482470acc0914f29863a0142793c2a305bd2bee2898c388acb153457d406f8aca01ba362c19505521b120a9c54102a6063a35fc2b90d7d3c760948f1c9e4b0ae414f4f23873e2daa736c5451cd93c862a6818e9e3f139c2cd466b8c8619aa78ec087037d182630483ed044d3c6e15c85991dfa351a78cc22304a932362278c8c844b07c40a582cf1aa503e65c48bdd018a332a07ac68b044a0a7a004c0f9001203d278bc43b12b5048e23f81229e2b1aa41744f1384d60b72788c58d0d3935962b48e1c8b270b2c6b2456389021a8c35085810b26158a787c15304b13c3628484c49e1712042c685fa9db712042c683551db5189e313869c9e131c8414989429e0f065415f81cf0d8a050410b87a083bf08844a1406b83be01aa782c221053d3c0e0cb8d4d038204f601684e102792d762b48b5c94a70b145294e9782f23372392c0311d2d0936077848b049a1c940834f0183fe0b2c1744eff89ba18e277ec1c5038200b47504c0f805a08da5efcbdf171a02fc6074efb854a06aa77cc2b704753bde15b833e9deb0adc319847f0d493bce1eb853b06320d3a778c47d071a11842024eef8b66341a5bcc17116f10b6615e82d89ddb138426e823c996732cc0f44659898612fc32c4eeb82f22dea774c2371dbe04ea773c4e70b3938ae3468e2a8b6f16d42db84c497af052c7054ab58d162ad25a8c02d04791ebe0f581e50a22058a035c06b0f5d2d1e5a38b51017e030c5eb455b8bfe156c31b4ee587da11aa771c2a505bd3b8611d8edf17f618da597c3b307620d6c59741439dbe050c11b4edf846e13ac11d444b86b6168a1b4c75f0ece0da422583f49db30d541e983b30b563b62537c21b14dd3b76240858d0d4906a60ca81a89db72dac1c2802f1b952dde6dd800d1b9511d61b0847496e711f41c2462b8a4a171a30ec62b0c3a28aa370c5150ca91b06360805e80db119c036835b0dc12d965b98b6502ee2dda76cc3d3076616bc2628ebf09d20e125a9c0c516a51bbe24586ee9daf065c0f881c09d9736ec0068db69d930c6c7584ec7852608d40e04d619ac20702761c5110b713af615a86310b2a1a7a666c50b0aa532d665a8b8702f6333275dc31907613ade30e8ace9d63337c753c56709893a8e10f86549d331a2c34684c49d0f118c0714b9f864e2e7a605c21b1d0e05825e0c58509892d465a88bc1018a302a749c44f08a60eda517c5e70b9e0ec24e3c2b5145d119623289c69d232724551817b15653a1e28a8256968f2d445a380c1170139e61aa83b69cdf119c1db4e6d8a7a131272bcaa3150605bc4e44e4997f236ec0e24e41862e38de24783ac9bf337e45bc4a2f8266137411c4a11945e279c05f8a109c672b7c593817b13d137566ea8be09c53141c32a4e258a4a171270bc3ef08d53856573821d053d31662498c589c1f328c5bc817518e5382e10d82529c0b19f411e4e01842e08fa6bfc1f7032e35fa6ffc2d31a8928262c58a089aff0b4c6bf4df996de05b45db4ded854e1a4a6f4c1ef02fe07aa6efc73905c135fe2d98d7e9bbb163c35386f69baf272c11e464d856a193411b4dd5817e) (ReplayFast.packedGroup 6 0x289c6bb8c9f17b617cc2b480369aef04b46ba8241006635ce2748de497b70f4c64f85f3031e30dc6bb8e83156a2f6a466c8cd0d5a018409a8b1b092a023c7b78d3d8236042c62c843d198b0fb47a94c9d80ea21244368c85857e3b8a605c7cf07761f32466c8cd07722f5621f877115531ecc2c48844919b04d424a86b5055e0824466816700c2120c3ed80a1163612543f48b81155e32b465d8c4316963d742ff8cbf0436087c1948deb0caa145464e4589911a11dc4554135892a018409a8b7b0d6a0b9c1e982af144e2f542b485890bb604441728aa897b7145c75f4aa9806e1254554882e95bb0f1c4134aa99d22326c0258aa91aee2ad414f863704362b746b58515047e2d2a5eac3d306aa0e2c69a823e96f70f4c76d413580c22dec09a4bd19d9e20225bdc3b916f52eae64d87c0970f302c70c4b7b812a1f6c441c43f0eea1b947b680cb00ae20e421f87750dca032c02b8eaf10f1085e04a82170fc32684166cc9b0db1085e0258aa8826b220c3568135041a02e46d2413580c22c6c44186ad0d12025424a806d011e046c07f80b9016a0b340198135081217cc34d869716963be473e821719361f9c7b687e0881310242ab8509047d220e24a86b505ce018424a86b5055e120c44185f30ad21b7c4a4803704760a5c10d821f0caa2d2e21e8f5d091e3d7a441c4950d6a018424182af11060a5414b84088fd30f1c1e18878881310f47ae848f1dda0eb420184088fcf1fa47a087e6955305842608aa8963736441818af789d208f2554c04b02c2386425c821b163529de10d8e0b04ae06046b98238944f3d2c6e549ad995a2e040b78c9c9293138c70185a2919b3d2c046488385f2155c11d84c10c6d0be626e84e1047107762ed838500cf137c184406180c2153c513843b07ae01842a781dd0852125403382090d6a0adc1a7823f11060be46ba806d0436117a441cdcb14ed0e8e152884083bb10ec18b83a300c2019c2f1820907ae0cf424a86b51ef20774036845f90d221dc22f82651151117e170873f0e6e0e9e24d84871135077635a82b7043608dc0bf8c8480cf10ec030854f07ae17cc2b4803703ba0d3c03386ad031e064461f8355075a117424284931aee0abc04a82e5053e086c7b282fb89361dc43d9876f094209ee40e810904f60b1434a898280cf0f5c030854f03ba0d3c2f984950d6a019c7a141dd80c2153c1eb85f30ad200dc24a83a3074e0c6417d82af0d5a063c22f857d1d7e200c55a81dd153d200e16482cb1a95117e18b82af09062dc217dc49507ae01842a785f307460e9c18b8569006e1ad415b869b0d2e3dea036c47108de220a033c12d0321018621d806107ae01b417d8067040a117c1a785f31d0a397a22fc0670d5a0bec102806d07ae01842ed8f650a360b94088880306aa0eb4720845d08be1214466849b0ede128440e889b14a621a2466c2b5186a3d4472448039eca0ad404a8db7038a3a741498d771c7210a43f6c23b0c1a23343ed47df90061f7c79f87ec919b233446a86d8919b126c21f8489090e0f0c46648d58ede1dcc25086cb11aa099e337826710d123564a489ad14f6235236cc8e3118622e2033c2fb056a01b41eb8061047e125435a858f0d4a18c4033834f06160d5436c83ac80cf125435a82b50b1e0f5c11f86a50c4218c432d85e90a761f8c57b8aa900ce399c0454aa9856a0714146829915512bde1858355075a117c554828d1d611f8e15a8ec685f701b41eb8061092a1f8c17d834e94ef0adc7a186a514ee18c418542fb859a0bec1738f688fc701b424a854305f70b3415786ad0fc50b3635a811b056e02bc05a8ac51dd101b603083d700da0ad409882cd1ed60d3a166c06d02620ad42f485db1a7a0702036c49500c20f5c036834f05f600c416682af0d5a3a6a166c6b5023602e411e820d0d2e17ca036c49500c20f5c11f85db0a76150c0368da9098a113c10f86b5055e0b340188236859b0f5c03084950bb614ec2a1806d047e36a422786b5055e131410f85e9012a08dc7a58db505992ab65a58bab06ce2e52166c88d198a1f6a036c23f001e03fc24983ad1a72131410f844f0d6a0abc166806c889f0adc75a86a4847f113c7a34061887601842f18317063201341d383a3092a08fa463c367105108fe173811b0d6a196c07f810b017202bc15b820d035a231c7a68ac503363ad411f48c780222ab401981af16a21a644634aad856e00bc55681c703363ad2462c67f04790f76123866511f506e6462891a80c310ec18b83a707460f5c24a81b91efa0abc356806116f6176c5b8848307ba2bdc3f1c13b0fc52dee03086ad062e01341d383a307ae17cc71e8b7a80c326c40304b7b855e0b940888b7108aa120c1c480671b9636ec5628d4496e33ddc77041b9862e0c6402683a707460f5c19185bb092a3df415786ad1e96097470b85f31eea17fc6cd804d04ba0abc00c822905ca044455a800f03ba072c64d8cc90f8206e45b88b5917062dec5c380450f6106e60628bd517a206e45ed4e178bb6385a7bec317074e0e8c1eb84950d6a0adc1a285f30ad21a6c34b80371ef73ddc11d4f7989020e127bbc21d118d3b4625e8ed09eeb004410f88c71d7e120a7a1c5870b1a0c2a70bc0111e9634d42418ee1118f0a5c10f8e168fcb2b1411d47e39e863ba23f0c7e30fca231c3f04e9b9d36))) (q (q (ReplayFast.packedGroup 6 0x2bc05a861d16621f92063c49500c216bc2d5806b056a1ad42e783a90baa3ad476e8b3104f634f2035c0c700c216ac2d785d50b9610d477a806b074a125435a82af05ca10cc1b6846916e60bf417b41b98c6a159a063c495018e1abc08d80c70d4e1abc03083ab074a17542e5843b03722af446241b998163322063c06100d6175c2d585af0b6617542e785cb018e0abc35682e503722ddc10b846907122ad426284ed15ed085e5bb806b0fb6085c0508a3905ef2ad4262427b869e30fc57b830a8373044406341b3869e0bdc26240c7892a046c24a86b5056e196c030806b0bae17542e780ff021606cc55a838f0f2e3b6c0c7822900da38e4214845e80c309ec06383d30bda178464e827b018e17b42f38a1f0bc20f4c03081ad056a06e4724804b19360d4404a86d8818f031c21a8060818f018413d81ad056a125435a8205018e065c50482cb03ce15fc1aa85911d0a2dcc0e0850b05ea162a2bfc061092a09ec0d686b5018e0814165819703ce0ad404a8c9d0bb615fc50f8691165208dc0398db7043600bc6b5834f181603243ed46918ad200dc0cb81e7016202dc211843312b60c7c70a40c784f6125403081ad0d6a081406385db143e0b944178c9b0b93012c5c340c784f6125403081ad0d6a081415a81b90be63924026823f0fbe0d545b985fb0b920bd4039848f0096025463386910fce0f1c21f87750dca031c02b882e8fcf360c4a388c311951f7e24a81ad0d6a081415a8e490a3602541728f511d9602ec63881c50526108c3f6431f88ba119c1d6427b80c209ec1e983d70bc20c7a2a1c6af02350d46239847112310c7e77a836c84f7018421a81b900c2025424a89c706a217cc2b4827b016e02c408d82af0d5a0b94219842306da0d5423e85430fbe0a4c10e81e712b60eb422c831f032208d46ce8404863f0d541d6848515720c7c17f87db05f611cc6dc8d83114e0f1c79b47df88fa08ec2008537181e372a2a1c21b128608dc0a189cb070d09ee24a8061138e0d442f98569006e06e404a811b16ee0abc356843308460db41aa847d070e0fdc200823b052e086c1c084850d22150c21f876f0ee212843d9827b0f3b11cc45546918fbe11cc3ec4543878e360c17d435180c2176c1a8835508fa17ec7b98b7286a3125403085db1dea1ad417282af138e0d446d4836d0a76150c54083f90476159e31184c487f30a4c10d8ab886a301842ed8ef506a2153c1b6cc0b17a90d4603081b9092a3bb42ed8ef5001e1ad415789c71dd20a4c10d821f0ace3864262853b105e302c4d641b980c210d4030849514de125403089c70f3a17cc4d0810b016a02e4030879d092a271c24981b9170e326c2f98569015e03fc04a8bf90fce10fc3b8875f0f6634d415786ad01761fac4418a7700e6022c6078b51052e18341fc869106a20db448c4a77977204c453b8401047934d624a80950d6a06b47b687ea97f310cc0304a77826200ca537c5e10739271e2f182e71dea1ad24d0c58d072906e60dc81908f3b018424a85db073b3bd41cac1110d69077604581310f3a303a0dcc12d177106ce07f8a6e835b163c77a4135896606d41c4406180c21abc24a811b00c204d408581b3035a0f4c3418e848367042c0308135036606b646280b5015e04c40d681b918b106ce0308135056a06cc2f083ff015e0ad4098808b038a0a4c33f823a8367042c03081350d0617cc46280b5015e03fc09881b315ce06e65628e8680c304d403081b9072a0f4c2c882051d0a1ab415a82e5073a3d640ee81971aa60704285858b824e155a0eec3d31d0a16441aa800f1c920774026823e873b0f4c7428355056a124c05c80af016a0eb41ce81270a8a061c53b8d4a873b3a142848591056a34d42ab8f4b158a271a1cac1b90d5a04d410282b5092a34fc241858b073a17841ca8c9d1d96071414982991dc1162e0dc8135056a1ab417282050b1602dc058819715ba2ca412e8131156a2b146cd458b9a7e06e476584950d5a120c09a82e5134208140308095087a36ec2f985690b1600dc5fc804b18ce0b325fcc48f056a2fe46e88ab51d9136ee15a85db1eb231c40e2840305320a6c5a54d3f822206e256ecf4b011506e609a82b500c2125435a858f03720d541e984811dba3de41c586310c9b00bc18441b9892a046c09a8add03ee080c2f484950d6a163c32d8095016a042c0d68b870c9a2d9403981b90fd5327615a80b1032e3a740e0802d01152b7609a84950d6a163c0308d3d0fc70ad40988b310fc608da106c655083504d609a80610d5e2b742f185e90bda369404a80b9015e02d4106867f047a09040bf8ac5047634fc1508c9d18171fa46054add826a1a9c3578add07720f4c1ce83951b4a332605c80ff012a1254241842b0cfe3ddc11d82a1193b10fc3bd86cf19921f6c21f877b0d9e32740644cc990ee24b616f82bf12592b7609a86af00c236ec70185db1b4a0d5424983ad045210ac33c895b031e332464d8add0f81380e2f98abd1c0936ee09a80611b761a9c70186af1b4938e66648c9b0fcd385e21583209c071b7c24980b5085619fc190823d1a72379627385a29b7704d46bbc6830be52af62598abd071134fe69f818d1b96327e259838897b712ec2598536944f00f44fa48cd831e17cc36f8164826b018424a8135119a2dec35a82af041204445bd83d305ca) (ReplayFast.packedGroup 6 0x5a172c4290762037c0378a1b1a96155c1ae8f6084fb0f6c24780ab03d232cc0a78d2b07620d6c34c8eb5048101a603684950d6a01441ed843d0372195c24d806904fa0adc2f98697047608f410f8c3f1de615ea13ec54f068a28bc04a894104c62032034c3db015607a4659814f1cea2a0434b8068842f0144087849503ba1ad41ed8ef5136e18cc219847f0bb6163414582930436087c230845f1d16116473a857b075a025428b8c9b031e3d9c238882883bb045402841cf86aa17cc1a58345047e0e120dcc489090e234a0d9c77b0d9e1dc438d8c6b04fa24b2037c3b11d760c6c21e40518fbe0b9c028406188ba0eba028c0510b5e16cc2ea85cf0b9607740308495039e06e4037848f0856108c2d286b51eca0c741ce81651936063c0afc2170fd501be0ee8495023601bc3ed4141880208ea037c05102821abc35682af039e16bc2d985cf03ba0b940378a1f02be326c6dc821680df01442d585af0b6617542e785cb03ba018424a846905f63d9421e806f0476087c0d98d4b1936063c10b42fd8136230a037c2fd1472063c31b8d4b156a1ed403742fd82be0e4217dc3550b6611f45b9806f05fa2ad451541cf83ba12542a181dd092a046c02885b30baa173c03086ad05f6108c0e787da873b108c157821b05921f9a0e7c2af05ca073c10d87e6839f073c50f8c190723326c41742fb8d5a01442d985d50b9e077403082fb0fb5050615782c902810bee05d82af05ca05040e78a1f1832326c10bc5671171073e0478b468283086c12b8e5b047501a6567857a80a3077424a854300a21c1424a81dd032204b40c78a39143e018408d82af0d5a0b940a081cf076217cc28b804f1362220c73b8217191a0cf41aa8ebf070e01a455a42178be6287c4a48c4f1199073e1eb85e1087a33141ce81cf1c7630146a541cf8bfe145410b4141884610cc4ad83b107720f4c5ea405183ba1c1403082fb07720f4c1eb85e1087e1dbc3b884a10fbe0abc35682e500a2108c554836f0fc6050464d87eb117212244718193813630020a0c3ff1b2204cc0a0895b1d261874202860d0c460e4428a8c0502ba004c04581c503261f6c05d81cf1196206445c80570a562e0a0e7c43f039e159e471809b058e2f420e7c76f0e3e159c04d82c7039d159e4a380570ace23521c8c653180a057c6d484c480a31f7c17286ad055e0bec2f083d707a60ee424a81dd0e0a018421e8483091e33143f085890fc60ffc0998391076e01446ab439187a60e4418d868b04091f8624787e10c3a106c2ff851504363a8a3f0c31b0fd9162621f87710f66326c0f487eb11721f842c4809b11ad1f7e24a81dd02350bee24a81dd0e0a01841d885f30ad2046c15786ad05ca1f7c441842312b6326c0f48e0b0fd636e417d48838d2215a401b83b1191a10f46508cc5063a0d6c1ae83550d322b7470a88b100651f7e030849503ba1c142f9811b055e15a417286ad07620c6421987df0fdb1cf46b583f90fcf17fc12b47df9eca326c0f48e0b0f820bee45c848905f6026c410470580c228bc1a285090bce39d434185db03ba125477682170aae038c08d82af046e35d409386991002162c36ccb470fb51a6650d831d1aad1a4622e8467076518d675f89331d6d187622c8e448b17004c0068088873b053464043958a2e1312185c2c11dc5085e149821f1d4d07760ee8217092a175c2e5830b0c3a09ea185c5d70b9616ac2d7827b1d6a0e5213dc2b50e0a08ec099827a83bb018418581dc86db32f41948cc085ef381c1a14205898a066c75841dd80c2124c10b849506da07742f185ed040a0ecc35a8453035a0d4421e86310c422cba0eec4931a0e0bdc1db83b106ba17841ca82b5035a10f404981dd1d290bde08884931a0e196c35a81ad0b1e0e7421e85f307221a6417b43ff856a0ffa1cec58f0bce14241d9845306b6113a1b6c0610926085c24a83d71d760ecc229835b02221ad42c7844e842f125410b836d086a172c1ce436d86da10d410b446188c2114c22f436d82220db22bfcb830acf2df41938b7e86db01842498d0706da085c24a86b51dea18cc23f85e10766118422fcf7108090eae25c832086db085c0308495086204441eb84930d6a3bd4319847f0b960ecc1d88461067a101210bc061092a085c18581110d6a1a5c17b421780c20c2c0308493042e0b9c2eb85ed07660d6c22984950d6a0d4431886211d6a2cbc75d843c86a30adc352421780c2085c185c67f05ef316c73842bb85160a0411c427b843e28aa10bc11104f6085c2f3818f0baa0f5c2498061092a1ad43f782bb076e10f4229835b089e145471d42bb9c8e352a13dc111042e179c1eb83b900c2125435a82b7087a391c04987ef05160aec21f8ee90ef60034367815d1936240c771881e842f018424a821704f6173c2d785ab031e044435a844f0f6a013c739427b8926018424a83b3076217cc229835b0a12113c1ca42178222085c2d585af0b66173c03084950d6a09ec24087b5011e1cf45a38baa84f7125422786b4842f124c03083b3076217cc22981110a12125435a82b70d4a18c46d141b98b5616bc063c481089d01ae6ef843e80c301842e585af0b56175c03582b5018e06e43828133098a087c11d40c780c2175c2e785b300d6031c3568a1f04ee326c7b2809502221b62063c0c700c201ac15a84950236)) (q (ReplayFast.packedGroup 6 0x197c3d1425187fa11840c282970522094c0b384ef04a22a444e28a8b15360cbc32586d304b6300c3c483131c96101c54c86750cad192e197805f003a28da128c3fd08c206140b382510a1a2c8c4f28a6716060cbc60f871504b6160602f801d1499094627783fd08c2061414b829104a6059c28c8251048a26f452e8a5b065e160432b8c870dbd160652d832f097213bc3458689080e192c18987530eb235b43c48e4b14ca18dc20083f114b21334718425189de06140b381470e2a1d642c084070e0a296c1288a3e8e0b059c1898673065e29741288a428ce7059c4de82511375160632b86730b011bc626485bd0a5d19ce32b816709de051c3a08783030a19cc36fc9bd14ba0cbc7258a690ce22992339c673064637aa339c65712ea19e4593832f13d1118614b829104a6059c22e8463031e183c33984ef0a8214f4284841b08c218d45a2446187fa0a4414b825315462aac2308a51049210344be446180c61c543ac846114a91a66579832913d119ce0c784e11d3119364f28b0306522bba323c9c515160ca454446358d1212b43584623950e295c565877915b5183e34585070cf619522fdca4d0f162cf22f1c54f0bc629445458a3715320924206822f129d178e33282470bc629945198a5b099608bc2fe879f1b79178e3328c1f0e261cd42f1840d16021e2c51f45e3848e1a24128897b129e191c3078a4a8b132b7c3328b448b0f0e6457145818cf22c122bec50f1575159e346868b09da13122a7c4f509ee2a2a2a6caf915ca0ca44ec454b899a132c57645438d5e3c0226bc4cd064e373a242c4f70a651186023840d0629037611780dc83c713dc0f1445f8582122450b4459855a15cc07a42d984ca0b6222bc3551b2d0a3e14a828f04a5103e707816f02d22dba204c5df16d50ffe0da8ac0873b140c6d6439185020a0c4ad8252871f0e3c3fd83bb0ff90e3e1e383c313350dfe1e283cb0ff10db60298d27045a336a1aec2b30d3d0d6e3d48dec86af087c2db87bc86a30a9c2b98c331dc50cfe2c682cc85f709ac03542e585661ab464842d59dc6359439f41238d52048a166c6a708ad0a862c0835684f70a8c789426386da0cd41978cb8842f17841bf41e182f2135a0e7c2b91e6506ce2da8da882cb0a6401b8569050e07120b0c01f00a5054e2a08de0825b190c20740f588e619ca06cc10101e902a615686928123144c72a406f891222e2034c0690bae16ac2d785cf00a212540378091031e0e3c10d8115015219fc33c821b0476034e140825681533bdc35a409180de01a413b85d70b9e0e42037c0690bae16ac2e7805107b60454087806f0d4e19fc33c8435087610ac4628f65096604740488f211472256c6ec8acf1b5502462eb805107b606e424d876f0942037c5a880730b5e16cc2e785cb04f6024473387b50e7a326c12c80a903662322054c8ff14a6248a048c09100260584054406f80d2175c02883db022a037c2d585af0b66173c2e584950d6a034c0c78a1f032204b403780c7012101be15b801300de0592069c0690bae01442e785b30b5e16ac24a81150d6a0e4415b8c1900df086c19f406980a201bc069805107b63234037820104160ec439e82070bd2178c03486a70d5e19e421a8f6501b2341c733849313962d947b1887681b310d47b2842b07621cf408780a98372096424d876f0ee21dec25087b30d9e02a440688c9115e31ac642892c815302a4635863a81532174529898880df01a402883db00de0d540e780d90a9a3c842f9857d03c2025405480ab014e029454f83db0a9a17cc2b480371a4204b41aa86a70d5e10d421d842b12b60c7c1d684591eca085c0a98634842f06e416a8f4d0542126c4a087710f661a5440d41e18762286c78b41cf87b6021474285910712070c2a5862b09650366034868300a20f6c03486af0d4e01bc2f980d9015210ac0dc842b087610d433c80ab015202542b488c51eca2f6c11f874d193609640f040d980a20f6c2f980d900d101be034806f039e153450f41e1893625044788771116e0a9c5ab41cf80d2014403782b507b619fc3418b310be6036405380a50fc901be03486a700a20f6c037854d1e4234842f9812d0dbe073c02781dd8876385a0e7c3db0be628e42d183b11a72029c05284591ea901be03780690d4e1b7c2ed86af00a20f6c08780d9012a02ac0538161193602ec33c82591282202206cc0df09762312037c06900a20f6c6bb406980a20f6c24a81dd0d6a01a42f1820b0402081c037848101b217ea037c1cf00de034c1d8873d082e0962037c1cf092a1ad477a849501a60ec4646873d06a21884037865304b1073e24a86b501a6043c6468ef500da39d424a806f089e0d6c3c0848509361dec36781e104c6073c47188df058e3b8c48141e18ef61b3c1708876839f21dc3d3826f10c901a624a81dd0d6a0adc32d805107b6085c0e7806904363b7c11b823b187e1a5c31085f303c2123c7528429198a2cbc05280cf002e09746ba840883c310f471f8ef30a9e0d1412c8c05145e012c0f08160839f0d542c68f79090217ec2f981cf04fb137c3264069842e0144087849503ba1ad415b865b07b601b4034848f1d4a10a4662827d05ca17cc2b4869b0d2e161c01b823b043e2cbc04a80a51696005c378824105990b962148b1b198a3a9477682e5014a033c12e84091ede) (ReplayFast.packedGroup 6 0x13bc0b3868d0d162a9c2308a390989118623383b908aa15a41c284b1096a00841b082f10e9235b43c687850af22acc27985350cbe11845808b3d082e1dda230c61312c509d6002817f1391040e002817f139200140bf818102062aca02fcdef00bd040e002817f02ce1a3434584f5065e09d427685671b5614543bc86391c96040c33284611679040e70685350b761dfc3468689156e040c557477f8b822aea3bcc00502fe2a8a13ac275000a05fc3648abf099a008401e81670d161a2427583fd0f461b5432f8d6d0c6e0fc43aa46c9800a05fc5534275865e13d401e816704ea1b24564427582ce0cbc27a803d1c1209d23bbc68b0eed09d626584f51b9e37ec725865f0b7609d23bbc5150ca51d6619389ea8dc7144c3714755899a0cd4718474d9ab212122fdc5cd0bf51cd633c8b268dbf252c4b4895304c2261a339c6991609192e346868b1e19034601681b5011b03440464639865e00f464345e58bca17ea311c68d08ce0a7422e845515de2bec57044d78eaa38c2230c4ed0d161a2420086370cfe2d1219dc6651be636c213ac63515bd006e00d80c500b909c6344865f06e100160b38291052e094c2308185000a27345438ad1007613dc1388adb09ae0cec5648347099a1a2c6fd85330b76197c2fd879704ea2b521a3c78904b60ff219dc9cd030a2b4426b803b0d1a119c14e845d08aa13b457d8acb190e159c2868ad708ba11543468467053a13b457d8acb006227340c28ad109ae13dc0b3868b0d120cec56c8623024e06dc31c8ad50cbe383219dc4f709960cec2988acd0b7a0d1c56a462393860a2434482970cea10042ff44d7866a0cbc5648acb0a26159a138c005139a2a1c01d8a5708c20614568816705120a5c6fa871504b609c426b8323066a2b244e185e3828212ca26bce13147509c62308185000a2b44543816714ae37d43a0878309ee27340db827115aa0cdc727427188c206140028ad1150e059c52b8df50e821e0c3878d6d09ee27340db81b515aa27ec1388ac909ae0c8c19784b3159610042c38ad915ae198437844d789922a1c52b8df50e821e0c32084f70c4614c42c382758b7a2b5a138c01b09923b4a06bc36705e10016230818502ce1a3434580050c82135c06b8a91007636c4387871504b6178c572802100be01642a68333160e09c4114864b0ce604ac13a84c48ce71404747813f163e131c27385fd16321dfc2ae83991639192e0168a07017e0e6c51442719b621c4c50c82470d121e64138865f05ae2c9c2f686b28bc7059c0c28a911b621c5412d86410d161a24276856704ea270c11487990cbe198c58f8519880218da13ac185152200ec0b381b5140e006c02c80bf018a28a4583839b073e146206bc461000a135c14b829104a619942f180d70bf609d45288a95049213242de867312fe0c8c19a8a89086a12ca13ac0d70bf6169c33284f309ae19040b3803b1b621c543a0825b0f061bc43cc822904ea0ff457442758bf606140b385670a32270c0da8a0b003624c402c8337017e2c2c1cd8a2c81af199427984d702ce16ec10182750a6a14bc19b8335065e132406b864b15c617b4579464b8dbe270a06bca8d15122a2c06b8a9484eb19943c187870f121d0450c825b1b62294401c824904ea0ff411489c31511178e002846109ae0a5c148825302ce192c10185e30c9b2a5c2eb8a9c8bc7193433284f3007636c43d8874106460cd419787830a5e131c2f186df84521e622f1c68d0d16178c4e184c50a1e2baa325c64d0bf61b7c2648a610c962a5236fc66509e614bc3c187410ce60cdc6d886df152d19ce33286730e0b00ec396467394a209244bf843b12e1193633284f30b7617ec3268a9514a22a5c26485c300721b7c29987830f12300c12d89d707fa19ca36fc335065e19ce2c38a8a8c9b16ec2fd866509e600ec03187410f06192c5318a611c1a170c19a832f0b0e296a2fdc68d0d1217ea325c03b00c61d043c1871504b6199427987990452192c396805f126238342638019027e06dc0da8a0a8c9719943cc82290076018c38a825b07fa0c8c19b832f0bc6161c57584b3080229243c58b368b0f143c2b385868bc7190422e846308362b8425983f10802178a26bc18513b227144de84f70cca135c325864713be143c4e8840d0ce5192e0b38df50e821e0c022866509ee1ec42978323099a132c4e789e1080212ca323c68d0d1216ec2de89dd0bf706dc77344d782ce37d43a0878309ee1a343458567139e133463d84d70a5e0cc44e889d5098a139c4ee85bd0b030e644ef400588c2061414b829104a6059c34580050b0209444f245818d16160454d82518a2609422c0c03b0316144c5918a67183e1c5412d83fd15de160419184b3080217ea1fec3351bed062e01d868d0d16159c26284c709d60ff4323825114ce2cf4333818a8c8f1a2c32343fd8d160ff4323c25116450ff6345833515de094620b865c800b11840c282970522094c0b3868b04a2159c002864d0c8e153432e854f080e19cc0e4c32f066a2b82002c3fd0d161b7c00289d9138a27944e782450caa133432f81c8800b1b7c002864a8dbf1a2c52e8a6714b629642a7865d0caa101c32f83131c0e135a002c245000a1ddc60f8af8800b1a2c38987151ba6096c002805f080e008432e8aee8c971a2c5488a8b15362a2432a84cd0042))))) (q (q (q (ReplayFast.packedGroup 6 0x17b4551427381d613fc2dd8dfb0f06300c139834313d109ce07585ed139213fc2dd82f71bf5012657980190bda2a9a00cc049003204f4075800509521a2435b82e701bb3a44488404980320374320813d000a0a44344829709520dc42f586b70cbe10c416b8049163a2c7c4ec8ad10c8e2a4412a816f07fe091c38988fd11ea286430b8272809300641b8865f0bd6037427f813d01d600142a58049073e2bac4e78ac904ee05ec29987831806188a1cfc005073e15e413b8e910b5227d21cfc9df15ae00f40bd89f4809300642f5854b06e2197c25480dd027a03ac36e839f15ae012454b439f8d121adc1cf85a909da27d236eca8915920126024872c8ce710ec1b846478af22aca311c0eb1c6a16a601e8043137115e634681d91d85094612889dc8033037409e8b2716762bcc56385a9166a1334075868d003212e42dc839f03b228c454e80430e5a2b7a00cc0eb000a006452f8a1506ce1df42bc87448033001400c8025027618660da8a148b53179456340dd8b52037430c85bd158e179459a4619827a16a406e80050c3209c471989248c33197c2d480dd09fe03ac57984cd0a5a1e0c2bccc0313ae29a206ec5a9027a037425c868909520dc42f586b70cbe152c30c857905ce188a316cad502f62772311c0eb000a3a4421d890a8af316f42bc4619827a03ac34686890bca166c1af8e911b9e1e146b689c91b822a9a2d4c13d164e04f434485a881bb1a3434580dd098917ae33f837084e3190413885888bc70a5c11d45dd9632179455940dd827a1a2427380dd0af216f459385a98ace2aca2bcc689156e2cd42b3c4a9094f0b9c35b40dd827a13ac25384e7098e13fc07580dd16322ba4596852d0f0a35b43ac8a4681bb04f427584a701b913b61738e90894f197c1b88b270cc22d021b8c68906e1037627584c70c8204f407584a701ba2b42253c55d09fe14b43c18c0313ae1af42fe8a64827b0d3409e43ff82de36c209ec005027a129c2f583ff0ab210e41f144a7800a03ac27684a71cae2442276c5e7158d04f606a813c84a317944e4413d88ba0c3400284e109da39ba075c32304a204f46c880eb0ace050434c45678ace0cb41948ae28acf275419289ce81d70c8c09e8d9101d609444e88ae106662bd4291cb05028312a40a044ed8a0a1b721ffc4b5000a119c22a85e507fe0e3209ec25101d60c8c09e84b3096a12ac33981418d12050225ac00508ce11541c384bb0709050634185e70d6104f61288323000a0a2414b84ed0ab212d409e814104a2001419184ed0ab212d425d80eb08ce11541c285e70ce512d6002846708aa12d44e583870bba0e32276c251000a115423184ed0e4a389a276c289052e3cb225ac29b08ce0a2422a8591071617ac0e2425184a203ac191800505120a5c25a854c84a303ac191800503921c942598523039307244e88327139d051662b89d5065e2bd2075c0eb04a2051419183370a42090c0bd8173159213b41ca8a868a43148425980050e4a148e14482970281148632f868b0a421b8c57745218cca2b22121c00505120a5c12184b58bc61c92121c00515c6148457684b5151235ac4ad82430732101c20b8aeb15de13c429185fd1cf512d627b839915d6148c3c187410dae12d2291c6f115d217945534521861a00143468467053a11741488455052e13ac1ca8afb0c4609545648a89048e23ec33f8af28a3f152c574821715e5118612388fa81d705141a38323000a27644e789cb0e4a364425980eb0a461324265851f0a4227744f085910c5a2492075c145139e13b42b3850f13be117422a868d08ce0a7457d89e5068e276419184b307e2159c27780050e4a08a420089e10cc217f430c879b0d7a15744ee80eb13910516345868d08c2131428784ef072a0944198833513aa27144ef839b1372073402089c90c8e17944ee855d0b521e5438b814509f305c44e644b78bda27a2230c25106620cd419189d5029313ac27384cd05220a5c1cd8461006a013c4de89c513ba27844dc84f70732277c2ae81cd02922794258c253020505262fe824b096e1c5c0a4446189720c84203839909d6139c26689dd13c2277c20b89bd13ca19842fe84f904922732128c34704a227621a3c4e10c950946191818195a20014148829714ba2894548825302de091447f41038d160942002c29b05220a5c002818102fe040c191877f0a2e256c2b38461096227641998347160d12c6191895b05360a4414b833506620d1c4ea44618646256c14d8291052e273c572833715c60d1e6be841700ed09d62ea8b048207040c3bc84b108c209d4002817f0302059c1ca84e709d62acc2bc83468d9300e41fe434795462afc52a866700720d1c29a4579956e2abc2de8399157512c625886c8896b0e6c51144b1820600140bf857888c3040c002817f08c213ac258446184ea00140bf818102ce118425a877f0a2e0e542b384c71566170c29887851ada18e455340dd963e2b945918a430bfa03723bfc1030ef300140bf8aaa8c730084734457989da12c225ac00502fe12d42738ab6896b040c002817f09632aac1cac68d0d160e52230c275020600140bf81810d1a1a2c277856708c212c458c84e7098912c6002818102fe040c13a84ef0ace11842798103000a05fc3468467053a117422a8aab15862adc2738afa88c311842e18ab288c3) (q (ReplayFast.packedGroup 6 0xbcc00185c304ef2a540b989dc811b000418982168087085c00084b5000a010c04684bb0092281c17b827713d9023610b808d0bae2acc10b808d0bae0004189c30d08ce11741d78277800a09dc54183430005023602182170006000425a830d000a119c22e85f900be023417b831301a227cc0b989b4862728740b989b885ef0c34233845d072d0236186846708ba281c01681b5011a0eba021c5bb042e00a40018001061a03ac002846708ba0bdc021805f06262c6454884d106e31bcc06b431388ba119c002830d0002085c02f802901d6378c18987451806197c075868b153a0e7420388f90b11010e2dd8043000a175c5598a2104ee2a0c1a1c17313910bde10b85cb05ed0c4e27a84cd13a50bde00084b500922b1a021c04301821d82179c68d0d123c7a014c029042f0c34000831e805300a457284e10d1a1a2c09ec50509890186186846700c1016e1b280c107990126346868909ce06dc2d1402980062b240bd89ce8007000400184b50d1a1a240148ae909ce166c02d85cb15e500a6000800315c612d407580050d1a1a2c344856900322b9427a84c90b8614c43c1813d121e2414485857706ca236c4fe81b50be601241b88dab15de00a4544404981d6001422a868908c613ac099840500922bb209ec01900020c341a7405f84ee0eba014cc030e8236f41ce86450d7a24ac2b5891a80330004270830d0d1a1a2c2628505063d000e00084b5000a000c09e805f09c2000c26880190052000425a80eb000a085c17b83f105e61d3c36d8e4d13a90bde34586890d0218da10bc68d0d1611543448463080a2c3c10b83f305ee24842b884c50a76247202fc003003200a400084b501d6001422a868908c6017c2758405062613d41a18b0f07e6248448985711bf90d0e7348d5906850c4e5838b1f06c20fcc489405f8006000425a800500be2c1c09ec3611235017e02f8003000212d4002813d06c2170c48a413d8006000425a8005027a297c4638a02827b0004557405f800613442b480190052000407580050d161a242dd813d09ea14c402f8dfd0f0a297c1f883f31ada17e47348b0f0cfe18da09ec003000212d418680eb000a2c1c1b0834f1209017e26884f50a621e146b68e6901ae280a001c019000212d4075868d0d161a240018b0b09ce166c2dd813d160e13d46fe83f107e62c3c31b867f1629000e00c8001096a03ac0028003071a1074216831307e6241c254805f163112a6002868d0d161a2425d84e7140e131429d859a885b00141b18828883b000425a8003071a006400284f5083a0d8c4fc89130b820fcc55f8b370bf62cb220ec0190002000c1c6851b061a03ac002831307e60d3c483438d8d161a2427586370cbe19fc3408b27140a2cd400284bb1429000e00c8001096a0c3407580050d1a119c345845d08aa118c20284eb071a1074001842d120a10c448b442d88ba119c18683ad08ba1a2c233868d000a03ac18684eb083a000c25b8431085a12a225bc005125112a64848a2b1c41107620f841d120a242426283c1121616bc1d6400389d60c34002800312461904346868b05220a5c32188ff04aa36ac18f400389d61a3434480030b4606dc5618e3f1565000e58c8e3f00050e361f8868d0d1213d46fe85bb0b362cd455b867f05ce1aca1a1c4f50b8637ea189c005165a12ec50642f79232244c26286110a7e245a10bc689120e243c308890d0d062c5206bc02501ad04f62ed8b1480bf13840028a0b14be2ada02dc30d063d00660008a41003200f625a800512350066002836106c6291c25d89ee8003016c00080eb0032017c4f48adf09ea392c3c18c03007a2bca02fc019027a38ca00cc00100b6006409e80eb0952085c32f867915de017c51389e4842f132c34486b10b7617b474884f50a621e0c6018aa7007a272202fcadb02f6279202dc019027a2c8c39a8019027a2c8c57280010d160a4414b82170972139c32986551632101c52e825313b2011c075802100b63a4402f405b80b62c74139c5d90af1016e010804709aa03ac27d83130ea61d6c6b686db05e2016c1af8367017a281c0da808e842f006409e8b2300022b44572860d000a1a34345828908aa0a5c231823b080a290c11783f311d213144ec851502de2a42000c019027a00045688b1f1646085c1398a9102de2762139c68909d61a2c17b4217800204f458f84eb042e2c640028ae508ce11545598a5f140e0e344634217842e2c9a000c001099a132428f400184e61e143c187891ada300c12d800115da278401ec4f506850006601801901d612dc0008a3d139e00f4709437198061a3434584c50a2a3684544400189d603ac345868906e218dc1f882f3000238d21b8c67f0cea2d12139c4f501d61a2c344827309d612dc29885330b76197c1b8863707e22bcc527802905e61d3c36d89e9007a0ff225bc4eb09ea0064075868b0d120e7c56d8ac9147619d4014863707e20bcc3a28c03096e1ddc52b8407008e0c4a25bca8702e627321cfc17b02e22714275868b0d12279417bc6750c6e108c3bb427381d62b64139817b13c109ce29885330b76197c1b88b408093243c483861711cd0066024813d000a00641398ad10c820c3422e8291052e118c52e841b04ae103412488f684e704f474885ed027a2c9a024c049003204f413982f702f612dc74842f795be) (ReplayFast.packedGroup 6 0x2acc0008029072a13ac01283470032000c07585c3154e18e46b68785157e3a4429a8667154500a60148aa700060094075801900020d1c0148ab30b8618e46b6878500c100a60128001068e006400180eb00522b94548802109a20d8401d82f10e9e1b6c01e805d02de2b4201ec001068e006400183b9096a030c0628a2901a2281a014c0250032000c1dc84b501d6001434685c3099200a454481731402017c3c181cb0e8200f41b289fd14be034425c8a230dae2bac2dc85d715e500f600183b9007900a600180250b86006407586391ada1e14500802902f62a1a014c0eb0032009400185c30c7235b43c28a0106c20ee425a8005122a37ec278864c804b00041a3801900060ee425a80eb0d1a1a2c012802915d22c6401083631416010c595850f098a13ac5968049152a05cc01d8ab701a228b4061805d0daa35b44f58a46809300a40008043165600140278d3b156d010e0148ab70052000c0008049152a001439e85a70772010a024c029000600945748363141600041a38b19003200841dc84b501d605cc7558a2d01a22ada014c02500060ee425a800509760124014836313ed00a600183b9096a035a012c003077212d409d8001068e000c1dc84b5011a0064010800100060ee425a80eb099a2ff43a78d6d0db61e14012802905e604f42dd8f5a805300940148018804b006400183b9096a00940bd804915a90096000834700322acc55b817309ce0e54541400180060ee425a8001004a052457e402580022b840128af900060ee400c834f096a03ac0028361120a05ec565402580022b84001802515fa0d8400c802101d6134417887450e821384346868b098a141c2858b0315160ffc565402580020d1c00183b9096a0bcc2ed8b048033006400080248033000400c89d082930124555401980060ee425a801913ba01244e4413d80060ee425a868d0d16139c024857d098904ee57480d780922a9a046cb1900922aca02dcd3b0087075c3484019803215a400183b9096a03ac002868d0d1627644ef89cf0b86143c1b084c509d62784021805b1cc21e146b689eb1375016e4ec84f709e627144f2804f1a763a4448a89170cf217e2021c6671399006600180eb000a16fc4ec89cf09e2272400c89b513f2378c3a48733008626e427c89c503ae1cf2021c5bf00b5006600185a7077212d406886908007000400c800313b200961a389d0800700640018001004a2be40008522804b006400183470682060200cc001004a0064570858715d500660128003003200042c089d080330094001800100862bfc00c8001159605ec57f8275160a03ac002867312150066010801909920004075868d0b762aac1398a8b0a9e00ec565872d1606143476085b880bf05cc01d81e280870094001801909920e641a0851b01d60014148829715ae05ec0218a2504a6298c54b88f30492062a021c5170a262a5c3828b38804b000c00c84c90a3603ac2de84f1004a2a9c4e48e910a621e2412d86c914a90096001805f09e200642de84c901d600143448025011a35b41a0804302f6243c48585ed0276008406b877d0aee186446d413b8a42090a021c019099203ac0028289052e2b2406b804313f5023627885bd0aba132407580050f0a1e3c2988a0102f6023454340258032132407589cd004a1e14298852d0cce19941cf89e0804b273c00c84c901d600146b680d7136a009452f408d9ca21cf2030ca011505017e00c800115c22aac4e884f10b7a1324075800505120a5c565817b1bf61e146b680d713fe010e0da81430c7d00961a081488033000400c8afd0bca2aaa00cc3470bba0e640758005003200941a08910804b17943164019800a0a6c148802500322a0c0b98250804b009455340298d922982012c025099a03ac3468467053a117422a8abb156e13c427385331bf62bec2dd82711585009607580050f0a35b455b84bb13ee00943be835f05e6178456340199afa1cf2001c4b500060234585400380062b8c0008af5068e2c1c26680eb00522c3c00c8043161a017c2104043959a000457a8347160e00a4587801900062b8c26680eb0d1a143c02180610b7616e455781b503b2280c546874d01ad01860008af5068e2c1c566804300522c3c00c8ae301d614d43c28d6d13d6290202fc7851ada035c0308a028053000457a8347160e2b8c34684670d160a7422e845509d60e5457d84c509de143c58685bd16262a342668acd02e20cec4ea400395c6000457a8347160e133425a80eb000a1a240018a0302762c2c1b380d71ada1e140148b0f09d6017c1ca891911ba2a342b98a0113a900a657184cd01ae35b43c2836700322b342108b0d0a1e04f40218028827b1a24021891882771a343448de480531a2c58a80291626105c33c865280530d242fe84f30f0600a446e856b0d7900a62b686bc8033199c5664003800a00b409d863f05120a5c76f40018002000c014801900be2c1a046c049155d01860da8aae80bf2b34021c17b13a900a6346868b042e00a4270813c805300a4002804306c20d8c02f8b190976281a02fc08d042e00a402183610006000425a830d000a119c22e804900be09dc58c4043842e00a400084b500860bdc55982f3163213440758579152201840688371140d0bde0218001096a0c3407582f7069e266a17bc217008602342bc8001096a))) (q (q (ReplayFast.packedGroup 6 0x764005801f009e1a240ae8169895a129a0aec5ed063d040e00f851b001619fc748810300020a5c1448141847200f447741038282007a027c29712b6105c148851704ae352c512804f0d1207740818297052228940a0c51b00020642081c1f903fa1aca041ce7d04ae0572031c0010106018c53a4083800205dc0b88a6c80ef000414b8289047201dc472406382ee05b4543405993ca00044e089cd05220a5c4e2825502d2174200fc01f001601642f482e70105016600f800b0d1a1a2c344806300b2050434186351cda00045518a7100ee2724557817511ce0ccc1968aa71c7a2aaa031c0010d1a1a2c144829704720be433e864b098a142c03181870ab1018e29e806280ef00045518a71045a2afa02cc67d1dfd00f6000803d14ea29f41178a34807b312411682311475008e0008a7113ee069c55b401f9566000453c8ad100160a4414b89d902ea008c0c68a91007a040c00f8b2304aa091c47f401f9522000453c801f15a205d43458291052e144c52e8253048a195432f867105862c7a01ec00b00462a44000818d15a229e44ec817505220a5c52e82531d71008e0008a7913b2007c56881750d1a1a2c3448a5d0072008c01e86d50da635b46c78c0303c21c1c5838b1f00b20e542628af909de0c4202cc00114f213a42718ae508ea2c62011c9d90d12040c02c8ae50666008a02cc39515a2297401c800114f2007c0ba8291052e13a458f87070e12096c02c81ef160e030c514855503ae01da081c68903c2040a011c1e1160d006e0118da7003507be34481e18bda159a0aac68b0d1213a428c41538d8a1cea0a8c001099e132c53e4103828a2c1c4ec832d15f103b65598aaf06562aaa04bc00105360a240df8c6f04e9018e2ac85cf0bce0c7a005c9e900c603b40a88b270016025c00081e114fd002e0008a7f02a22c9c03180ed13d2040c00581e11609040e0a88b45164e2b7c0008a7f13d22a741ff870f1b1e1c9c527400b968a040c005851703b9040e0a88b2700c603b44f4800114fe0784582810301da2b7c0008a7f13d205d454e818d08c1040e0818151164e018c07689e915be0e542748a6915e6092419a89728207018c0768adf000229fc1448297168208e4116810282a3018c0a8860f16890546031800b15be000453f89e902ea007c346829708c605443408b410e0e1c043a083ff153a142c0a9816282a32b7c216806301da00041448297084208e4081c951049229a2076cadf0cbe03b420e8b450cc610845a040ed8cbe2b7c000868b05121a2414b8b270cce16245a0865509720f32031c45500c62c144ad8291052e3b32031c4550d1a1a2c0768b270a1613140318183158d03b656f800114fe27a40ba801f065e133c534803d0daa363c1cf812480170a4414b800b04a6002c56f800114fe27a40ba801f0d1a1a2c22e829100960544027815b02ae28c40868b05098a018c593832f09ea238437688b280c72b7c0008a7f13d205d4144829709ba137c17c8b410d3208b4473400b95be000453f89e902ea1a34345845d08c6002c0278b0514d2018c5a2841b0492103447b896f02aa1a6419784c509be2c9a031c04f160a27a40008a7f0d16145432a867b0cbe0784593400b80162d14031809782062c12031ca9d15be000453f89e902ea140c0318715012d018e54e850300162d1456f800114fe27a40ba801f1b1a018c5a087070e021d0404bce5314d1018e34486750ab6386c20e83f115e61d54593400b95be000453f89e902ea007c54e803500c61c3c6c7870716821c5412d824714d200f402c8097160a0c7400540979c361a62005ca69153a00d40008a7f003e0a6c22e8291009a28c408680c3162a0e6459d81ef039a22ec4a280ed012e002a22ac291052e094a210c0010d160a243448297084110b60008a7f0d161a24114822d16821a0477f4421846e3bfa20ec68b1c510f3611b8dc8873f000453f822b149d0e7625c8652872f0f2c50b428585260a1411b40838d121a0c359407d80fa020a12ec4e70e95027e04f825c871f09bc170438d88de126a1bfc2a317e90dc61e5806a86c71a9c648424d88e609321afc3cb087d0d260cb81f503d50d1e35486be86870b2c0f98d52864f08243b143138d521bda0bccdf902d605e4653430d85ce31e45c18175195d0bde0bd817716dd0bd605581e884eb0a6c13a42f386560cdc5c9429d973a0a745d342f185e20bcc697866319b90bce330866719c90bc66718d370cca34b214ec327176d09de15f82de84eb00040e04273859607cc79a42719d5a3aa2131c2b71a2909460e4854c80cb07cc032424d854e2fd2121c473054e18ea10bc38f07820dfa0f1c32f1729074622182dc836b0ae42c7869e831711fc356858f1c3906062c785b082931ab4248413d83e23c2209dc21904c2190c12640eb8ee21ecc15540d784d20b82068c3c3093902360f98d5c80cb0b2c62a40619aca1ee202fc335173d017610d82b51951016e0fb8e9c80930abc2a14043897212fc2cf403d8072007c269402980ca02fc3a3402584c615fa00cc633189d0016156857308e61a52001c3c31349000600c843b0002006400180050e4a119c14e828908ba1154344802505ea2dc2012c00103a2006614480010966100400285e30e49000e0008429084612ca000c00500060ee400080290e7a013c02d8001068e) (ReplayFast.packedGroup 6 0x17c0f18ce6819b10fc37380cc853b0b8c14e447597623cec60b44659b6638b2129c22104a507c60f881271d19118612f818882cb163c0b2422f854608ba22ec42907c511663ff83c110090a161428d6088af052c78c42c9802a0c820dac6a70572163c0da81cf0c360b22169c35517f63b62168cd47016213ac15c858d02ca00b40cb80ff00b60b4c75081710f56180c2d681e10989081610d82051c8e0b442e487a088ab3ce4029442d88e22212210c5950b06131220ec51d0ade171a207c43312b5034603184a10ede122423880d0861b0ad407f821b05a23174186440b8a4e09b433743fd82f62de21fdc2ad07190fe624486d100c507de3458d9e81670fdc22b40ad841e30dc6c0405b85a603fc2c882b5032e07dc504805b156a07ac04385ad016602b2128c2a704a10f9e2408d4706aa1664235860119162dac1fd84e91b3200441f743dd878a38921c6c7511ad20e321e6c2bf142d0c662c784930d1203fc6a384811e160d541e98f7917f613a41fd808714560774184831909310ede0da858f1d7a188451581dd0a7617ba1d9c2a30c750ebe3568f00809707cc02543ab89d20c0a1cfc5611add0e6618b8355079e38da1cbc3cf154907b610581ec872b0ed420d43798742106a16ac3cb05a90d6e1528bf482bb11cc0ae876486af0d541ef84790b1a1aac7858f790d3a0d260178d40860b0c14181800d07550cee18188b109d21a72027c1f5009d0c7e30887ba8623190c16280ef0ddd04ae101812b0a8a0642186c21b1dbe1924602416f99ba2edc0b78ca685c70b8c67e83291a250b8e19a832f19dd0b7610d8ef88593065c0fb85ad0be23bf2161c3d117e10aee026880085430aec705422d899608b214dc377116109d616781f91d1109c62c8808c84bb12341e8840a813b12047884027804e027212acea904e2347c19a8bb082d7103c6518c7f02d62e420bcc1791bf231cc0b98c9284a3122406e424787961162122c4731af20aaa11cc12b1dad08c635482b30ac507961f3895a813b038404e416583ee35320abc4dd09b61a72010c02109ad03de070824901ed013e167819703ca055c34482b9009e32540808f04809f0ae434482cf032e05946cf804e845f09ac0c4422d82f634c2102c0ff1bfd017e198805e83fb00047174181840e06020f7c2c91b0d006615b801883d70a2413a41e18b0a2a3a0eeca2b0409076e14a8f7683ab0a2c1fc4135836e04d20e8c0751b2902d605a8f2883930d541ea8a1a833f0f1c1e5890a8327123c777418983a2126a0c0c0851b7d05c63448f2481630ae4058416d85460e5a099c525026505a62398f4f02bb35a45b4415589120e320a2c473093504ce16e87ad0cd903d61568573078a03d2067c25f05c102c60fb818080a30a04129404b809605940a282cb0166065c1578295181e1c44174823b046e049c0ea8465105d012e0a282cb032e351402581330162012c1658197055e2ad417481bd047a138c0aa80cf00a20b2c15782e9009606f411e8697032e2ad427181451a8a02c424a815d01661c4404381690c6e166c25f83f9143e10cc374416989c60b2c15782e90d2e150c33e859b143e12fc1fc415d837a08f434b85cb0cfe1ac20aac1eb0e960792099c2e3026600b41ab40b18232227a025c145186a0b2c6a28197055e35240df813100962b1405887ae80970abc0cb81bf05963a742738ab50b6e0dbc025834282a30c340a881771dd505465b3817b18e905161578141852e000411b40ad815a07aa081c013001a022a076c48f062e076a06ec2c11612064a06ac19f0541025e1ea8b6a81070f1c21f4077890e0e32031c489032501661538a72809f065c1a481f503ca353412e81be807b0adc350403b8c2609ac1ad401b8666006a011c4cd007605cc1fe87930909007e2af850f0989002e005803d0cf2057414b8291004600f4005867900b2013c00f80630a3600040c48097039101661298382807b013c00f80230016016401e89c9066e2aba01ec023003e013c01e8077138a0cbc1cd8a8a80ef002c011801f009e00f402c8297052209540418077139a0cbc1cd8aca8107007c02789e5065e0e6c58140778002146c0c480630cca091c47d867f00ed016634481e100b22a3419b89c480b3057433f81510cbe018c34484f702d216ec29787830e82016456d8c1f14cd01660318df514ae1a240b485bb09ee05440008297051208e4031851b0676063402c89e1045a270201ec00b007a057401e804f0046007c28d800b00020a6c148818903ca18d404180d51506146c3458a21039a2aec2ea88f9082e03b206ac01f0046018c47140838522000428d818900c60a5c12a8a8315460f74561403d803e008c031851b0016000414882970cf219fc12a808303122a0c5518001052e0a2411c80d5007a239206ac2471585020e233845d0d1207840b485d70765013e011801f0a3600040c6801f0046018c488402381aa007c28d80010322008c005804f0d1a119c22e8291052e020c02583b7075e175476140d58016007c344804f08ce11740f081690bae0eb204bc00105120a5c0aa81408047002c00f804f0a36000414d828905220a5c081815d0c6a3a440c880dd028a09442ea85e102aa025c0f5823901aa00f446c802306f2023a06ec00b003e040c0ae851b0002064406e415d895a0b9c32d41038206)) (q (ReplayFast.packedGroup 6 0x7cc04681970e4201941b7812901420ac416581f7009610ac24a85b30d621a24210824f1e063bf421484af042e08b46568cc302b220aa046c009028e07cc050842b092a023406580d90d5a172c2f082cb032e0ac4098829f016e108c24140d98012051c04680cb03e60284165819708561254358868902e21a6c05bc2b10096065c1658179091e0ed423583a5068602dc6db80111e5e0e5205bc0b7091e012c16581f3032e0ac40df80fb1666070c06c814f04190236004814706de16cc00481470596065c0f980a1092a10ac358817106de019428882b1009605e40b1845d0119058e24786890d361084235860706f102360a38009059607cc0cb80a10562012c0bc849508561ac4247808d02061ebc1b785b502e2019428881c1047200b40fe84c50c06181c35281c7042e07aa0acc6650cce3492046c68906de07cc046869b08d60e4c5a3412982b2088207dc0110252058a065c1f3032e0ac406540a1806e02842b480fa84a31854467422d995a26b41168cc30a16155c270805302ea2e02116c17b17010886328825883370a4c0cd82570c9e13120a3c009085204440a38213878e22020a3c43f0ede12840a341eb988222a20e3c3170f69032e04680cb038105ce345848503d505be0b783fd172205cc65141c383e6065c1588b750119068e06c84c4833f122440e417988c6182414f413188ce39040054009801221da05cc495162d016e0808b32801300243ed4055856a1d0a004c423092a046c09880550ef61b3c004817900b60c6405c4179826210ac02a877b0d9e1fbc24a86b90d7e02e2098c4950262046a0aac26510d104c6214800900aa1dec367842b05c21fa4454826510d23314723809515ce04c40648073163600ca0a3c81d00c6212a086c8690f4e20ba05cc84b17e622aa02ac009092a043409080551eca01b46a386bf073218c431086b90b5e077202ac10d001204d405c843f0796051c0aa8591073216ac2d785b3018e01520aac155102d051e4098489093502e609a8121021a10fc1e58895114a03b405c83191152212c45582bf063d04d621f83c311190486213810d81062202085c39f0d8d03de239887481e71a9c35f40e386aa0f4c1d64047999630340618b888013108c6d284290fb610ac0048047063216841e984950d6a03cc11380e310d503ce24a86b50b42216c454826b19c61854309889281c70f1c6934047892a011c08d40cb805a36da023c7db085221dc0048d7f08561fa421f877b0d9e216c4258047115102d62c782cc81270f0c1fc4055909622ac128881c8013108c00487da808f0afc13d4009892a002408d403b810e0d5415c85991a8e12046af8db50602071c31e829917f500262158009092a10a4005805501261afc2d08f65008e1fbc07f8355091e02d43208413007611ac065837d06f60dd4440829d0a0e15642a884e1097a070c25d86550306042c1298ae68197169424c8d2719b630b45d88d0d15ce143411680e31a3e08843b686df065233e205ac48f08360fb457381471cf2169405a8dc31b3214442a880ca81270d5424786bb19e212040808c5880ab10a421580550c8203fc005848f00120d54209846b08da120401d85a1092a1aec043804701260dd407b409389321434049403b878e0f2c4cf899d12ba00ec4c24093810e349c66d8c2d17623434665822d026a347c3b6803280ab12542158009091e011c20d83eb05023acc6a386bb08a2021c3f78429080e03cc049809500aa03de01981290ab2032e14e888080ab0ee421f877b0d9e1dd43ae86e5092a1aec75984ef03460bac259829b0386084c06580c902ce015408681211e1e03dc36f41219862346464c8315183a048207bc4ef02f2146c2858339062a1d5c3ad8dd30e2e0ffc61080f7187505e61788179049226020bccc5f065e3192086cce305c2089a049c087091e39e472380931baa14141bb829d0dbd03ce25c835507160e1c24c874b096614140578179031a067a023c7ef01fe00241aa8429001610ac2478495063a104420b841509021ae42d08047028e168424a86b901c60a2c110810d1a960e6c05783c708c902be6938cdb194a34a4616845b1761011e214841706aa03fc005841508220c6c3f7842b010e0ea425e860b1a86154414182930446129c6a5839b05e212d42598129026a095464d890c801310a424a8217023610ac08280090d7210a41f1842b080e318c6868047185a2ec407080f31ba61d5c18a830f09de13d41948d1f0eda33e2004c7ef020a10a41f1842b0346101c18d831d082e1ae46318d29001230b45d88cdb194a00e407b8d4b1ce6371c39e86f504ae02bc0b38d8f0442005c090812900a512ee2478e791c8e1e5a253c08701260dec64643a9810e0c6c24283a901250a062288485010e024c6458f23050111961e5887a828f2b9c03f40938fde051c04943a9890a021c1cd83a907120a060f083010989051e140828d038a071c094821282030404772404587860f2c4434009808a140412580090df21c540a38167094d01fe232807f002d0f3615183cc896f0b0413d44b5896a06fa05fcbe7175e02fc60a44b59a96063410944a9817e2f92253c2131995000e1e58002844f089c4ab89970c2e2632113c98f12b218444aa4163844e13040b144858b2e2f02232c465002d0ff61fe816e85c718a46a341e39752) (ReplayFast.packedGroup 6 0x3ca095c01f022a04ac42581db003e066c0df80bb03621f3c1fc841f0fd106c60cd81b0837f05240d8c06d05fa1f3a0cdc42308560b947b2800909120bf4080c7d902021f42095c01f022a04aa0adc8ab108a03d4440412b83b6212c211808702560bf43ea412b814e1f6a080c7c307f61f5a052c2c71d9e021e23788948077001445b401f913610ac0ed88771096007c00e80870202029409888a908e2081c244849b0ef61b3c1c7812b007620ba095c48909361dec367838f1156126c3bd86cf0ee20a9c16c81c28077086c10382b5198a049c0958d7503da056c01d40a5814a3692080ccc5056e066c0808130833711c404987db014b11c4244849b0ef610a436780a5071e0e8c31d40a5891211c424d877b0d9e32141ed8839103e0eec10580691995021e0ed88771096029400f819b0176021c31d419b998a06c40cd842300da06fc31d41b1891200240df80dd0f9d066e2c7820704f6066c0388273002d04062c78207033609ec13c81c4814b04040ed801f0362093405241b1820221ba090c3c707f104060ed801f109621dc126842302020b1c244821282030f4c09884290109007e44d842b003d029e1e583f8814b090c44c401f9136076c00f887700fb090c455401f83b606c443b801f084601b4244863b09360a943bd86cf05c222a41378265108a20bc1168868803f120415b868909121254247801f07aa0d5404a80a7014a01740808f3d120201f400b846f0242099429b80311cfe218200fc48f0d12120400f41db803a20720dac2c10e5506c600e8da4835f110c18541ad854a117a0d4c2a508de18ea0c0c4810369055642c8833048e2152019c23d006610046b94135855a01843a8888e81ff190c3fb401d803a358a079c7d50fb200143e1401d821e0072078c265129902160428591193e060202ec2b700b9039e4d1864312f102d615281a880bb18cc2488edd0d710076425885b0fb6007407980b50012125407380f101fe01b409888a916d21dec02286cf00d60e3c132882f00ba21a207fc0190c6603fc022806b04de099411e8127104903fe09884870006038424e877b10ca1b3c3d38d4f105503c624982b70d1203fc24085990d7e0d541f38ef519e2076c14f81af03620a12073c1310d12163c0d6831900da039c4548b690ef61b3c0aa82e081cf0154102401d803a2114642873f0e6e04d2070c4711111007605a80f303ba093416b821105ae041424a86b91846311c65b8b8901c2099401c801d01ce03c213bc49504c71ae424841dd874609dc39f873703ba093615b8069192107761af88a0824311bc44840f3849a0afc63582df0e7e1cdc05a88ab08e60e9c15f88ab08e6108c454831f112902d613181210262121c05a885b0c520b8c1868869111a26fc3bd86cf0f4e353c41740b582620a3442a82b90b1e02d435380f30d3e214c03681cf10a2183430d807707ca28ac0ee87710a721d9c2f783f507ae0bb4427428d9bba2292131c7db04c6212c15f82d51089098e3ed884b0242216c215889b051a11b423782630d4e0ac2146c487057e0a341ad883e851b121c15f828d08761fa450b82a510890b6e215889a859b10d47b2412190960484126c131090e0afc12688aa824304843ed42b1886a223a109cc6b1eca2fd2090c2bf18d609dc39f87370242226c03b88ab112a2fbc2188212824331ac13b873f0e6e0482146c6a70902098a140cbeb00f909ee0408a9284f336cc139c3db0f21066e1ed858f198a3254053831d1d4a1ed42d585af089d056e1468cc51c16066c0ad8db2816f11fc30f80b683c311fc0f04097810a1664240809684e308042d982f480a30a0c02841c980fa072212bc35509020f541c24255808639aa0f7c21b05f2154c666850703dd094e55886590b3d007e1aa801e83930e241c582ff06b2005a00fc101091e0f540e485a5003e0c7403e8b6a849f0654642871d1df505c630d8170833333140cc422d8572333a0ccc1f5032e07c401d4071833201c2110c2ed17c5083608f8bce83fb18842bd41f791621b0c2fc415385620eba03fc2bf04be08640a9807e83d707ec39041e185721a9477a8efc838f0ae42ca823883871ecc1538f4f0d2a18342b48703104906fe152883a836b1aa413141a389ca13a41ae41898f9201d441a4179861620ca0bbc3c11af505ce05585b3196505c61ed8a2b0be901861e58061000905960c88d910539058e3e280751061000e001845882b30f5c1db401f9a86007a0a8c2cf08ad053615c8164828f37740da41318012226a094c2a51e0d03ee173815081b30b0460440cb82ee09e205bc2b90b1e1a92050c2a50c75023623982a70311021e153888a80ff0a9416d403b992a352200fcdc3003d008e19a802280131f6c01d814704e60022032c0571101016e17b8bb6807700241588147032e07cc025808d007609c42c880870382016c1a189db07a6322202dc1470b6600ee24a80090856051c046803b00960b2c0f982b100b60d0c0f0819700ca3c6c3584065832e1dac78e814f03462cca02dc495001210ac0a3808d0076012c0f9819705621ac434484811e363c7424783a500b500ee0f9836f00ca14440b9804b032e123c2d9835508461ac401d84811e3604040a6807e811b00240a382cb03e6065c21582b1092a028404681f7025202dc065842119be1ac205bc1470012)))) (q (q (ReplayFast.packedGroup 6 0xe0498043086a010c0018005008a211402e8243002e086c67f8019040202f424488a7105a09bc06c806b120202ec1dc80950502037a02ec05d015e0184121804480c3229c433803b1131017602288450006010c08a8495084601740508471085a038401d885e808b00140218003022a011404f821b003233fc21180f7106e21d443782ad16d21dc43d984770d261a54436860d0ad211f41f08211039101160218003022a005c2118048800b010c00280610582011400c8c6b1d3e10cc320807908e609ec6dc8d83114609bc0994079808601140308005015e00640508079108220f440f838f08862da2022c061058202bc05180451dc61ce439d84a10f6609cc05c847306a2294c44b404580c202bc02240a38086000c08a8276808b210441a883d04ca0112030c0af0086000c08a809f003203dc0308b6910dd01860218003022a027c00c88370ee21ecc030409f815e000c08a804990e6217401d886e800b010c00181150912125405780a9002e001402481af028a0b047718739094209ca024c0491081005e0fd821b0296077c67f8f31002e028c0ce81ea800b03dc24480c709361dbc3b8809f09421ecc06d800512d6294c4c840db932603bc4b640c7927624d401d893881530454131409f89121dbc250849f020e0b1442e4003808610d43f784950fe6027c3ce80af11362da406380030ede1dc425087b3015e226c5298a4510ba027c3ce809f055e22ac054860d189e21a2063c09f00f2122424d80030ede1284057889b148a294c49b40af8846010a030c4950d6202bc03040b990ce0014431409f808610d40218633000609044db823d15a60a2c10f821d025e16dc5998de880c326540028998809320f401d8834808721140498895008606a40248877056e0eba021c04303522252021c89500920184452846f0086045443b404389121fbc24a87db079612743ba86cd023618a415b83130d5206042b480430b8e08ec28d821b043e1a14215865c80c321dc08a82cb000607e445287db08de0f2c21f87750d9a1dbc2508003009222a404f889b17ae21a41628ecf012a018444685750c4e10a44404061891e03b444085250b8e17142b485a7036639e40f48517018d012642287ef103a01847b280d9055a012408a863b10ed01267b2848900c202e406c82ad0202012431d87ca81b31f6408a80a110e902e67b2848909361dec36787710f66018405c80f3022a0c2c43a40b99eca122424d87710f660184156800501e6045431d8870815f04540d8800280c3211404984891eca126c3bd86cf015e0c2c030804910ed01864558061114902be454809309123d9424d8771115607143088894813f294c522886881271fbc40e407988e6210a037c4890201016e211889a808b121c52980ef0dfe03643b4812d074500ee16280ef0622110437e40298902010a012c02500b62e42012c0251d2e31fa012c17505ee324a001c03b053e1fbc24a811b0596000c2488ef50c6610cc4db82851c3e08f45698559052a087c27385b7008a362c0124003892a1fbc08d803b053e20bc014851b0ab23bb41a68345069610a466687b700060b9c0b58ac1047e3a0c12a8e1c80070a7c04f803b0fde06e416582b7135a079c1498ad302861834741806d0006126c3b986cb04cd00a604f803b092a1fbc08d882f05960adc3448029087a01bc173807902de06fc0e98d6b03b2087c3708e3a80df12543f7811b105e00a4165803b056e0ba407d89cb013e326c6b58025804a2202014c29f013e00ec24a87ef023620bc16582b70d12072c19184290cae01bc173807902de06fc0e98d6b03b23a4c1d886a11c3a0ee411a856901b610fc014877505ee1b3410285c7135501be32b849502360ba40e1889b07720d040498213081a32d2022c2b703aa38ac77b403b813e0a7c3f784951b2602e416586b105d201142118433050a226c0dc8559007605bc0df8d6b03b20a746c1849b1d261874202860d03e9011605c82cb092a1fbc6c9829f0d620ba404f806f008a10a42ac816f037e35ac0ec828d1c7501163f7829f013e02e40378f65092a364c3588657087a06e424d8771026a3bb42a9834d0696333425f8f4903ba05ac2ce80af005a0e24022819a826b0c8c32b889b00de0b2c24a86b105d2072c0b781bf1ad6076410283b1079e023c014817b041501be7b2806f09361dc43d981350f8100ee2438db909361dbc3b884a10f6600ec5298824813f0a7c3f7849504360ac415b8e7f0286272c10d8cff056e1a2416e86211dbe39fc167811b1d3e37140f785150342027c10a82e71caa28444f38af1164a01e42148bfe85631fbc24a821b1b263a7c6e28c4f0bfe14542118e54853f1fbc24a8d93017201a4780428d8bfe087c37042858802375a13dc473114d09e6237807707ca388a139c89914a6219a126c355072d084e6558b7f02f63302049cc4301262d641a6817b188900ee45a803b1159084623e83e91bae1012014cb91182233540148be084172efc5d3840d16c508166978d13081a3192014c02919c107d60e2877083bb05bc721816a83af318c2068d0c838b1ecc45580a91089070e64d80fb1ad6272c1a74135905a20ac09a881e837f0ba40eb816e83630abc2c9412b83ea065c15a8dae812730f41738c4c803f226c00f812b022a0074425881d08e2024c3ed419b8f66) (q (ReplayFast.packedGroup 6 0x354352862f0c1a053c334866f03ce19041308c8f10d101be04c805b0912024c037809f90f6091c3e6409380920014001806f109e209c43d887f02460acc23f855910fa1a1c72c406f81320124002800300c200a42ac809300de20bc08f852b04da31f2037c8a1105614a4037811f1cc9024e24a89c31a6604dc31f81390e62003425c8ef108460c8410b83e303c501be2948d54805310d4002c005108900661368f44800b225400284290032226c03788ab00ba121c04f40198146001404c801900520124172808f0d5a11bc17e80391092058c052403985660eba00cc099000a028c053804905ca023c356832308de00640498b6d141e284c05486150852204440a848707ca09e45e48be117962d3422682ef01ca09b401c83530d8102a600c843b1031029e02482e50d5a0acc23780190006029c3e382fd075e212a053c08f00061f745b688bd014b0f5c1e18be881472294001802910b611bc1e5805b0912029c24e87710ee61cdc39186cb01461854205884b009203f415482b3105e164c0fc807910d20b14130821904662a8465881a504fd01e6762807912bd028e03788a88127026400c87be80df10ec002c0050032024c037887d1c22203c244838d10fd01be037800501260f1c02d8489013e0914455409f800621641fd885680df024c0028099003201bc3df40939102012404c8019013e1ab4172808f01461f6c05283c708de122424b8771000a000c42d88a9111a185403a8092814b2db4110881081470b9435681a30605028608f826d18fd027e014846f000a012400c8003103a1224090885b078e11bc24b87730d961dd436688a9114a212c30a85250cde1714334826d04c2169c320882f04ea21a2014c0990fb5008e42387e907f1001616d809900460014001885b00ba22aa002c42b00920acc1d786af08de0b5c01483271ace001417e884a800b1f4c00287c48053012415982e5075e006423781b909361dd437280290fb60bf4410884903a2211a014c7750dca203c404881103a21efa012c18910bd008e237801900c2008c0cf849b0ee21ecc15588aa8047012435482b300c211bc04c801900460ba41658881004a00a405081908053012424a82b30d520ba400189c30052151c2a0813f046200b41f180f90fb500a604f818e804b000c79580a50d0200940af40238856012435482b300c2197c04c82d7003212540148593004602840c680a50c4a186c05486a307c6085c05180528153256c26c8881053a0c2414d800f0761029624a86a1014a120410b40a58d420db424083e28147347c61680cb19b5028635484950a821a0411883e3042e0db204fc8030539008e02486a90566164c32f8019000612544e1817f030a027c35183e3042e2ec467c8ca50046347a04fc11d0ad20aa423781b909361dc438d81ab032a212a014c0490d520acc03080990006125479580290d460f8c10b84548053012415986a9013e1a0407480290d41027e02482b30d52000c7958025105d026e0aa87c6813304540244021878610fc3ba86cd0ee21d7c03a857502ee0dac06480cd083a189c010409385da0da2010c099004101e63208e5c80ef09b40be405d81d601da024c87700b61224024809505820424250873900063c9c0bc40498032125408d8877009210cc02e805b111a11c41d984710006213c41983bb035901ce1dd845e80bb01e4024809300b6026c2118003108a212c42d88a9113601f409d858d1e1621a412b80730502270c02e81ed023e20ba04dc0790092016c19f807c812701e402483e104e216cc0c9840f076101e643b804900b601e4452407f886a228203cc06100f201fc21f83c5012501fe15181b480f306bc21f83c500f10186001885a8093012443b805b010e0eca02dc01910390126001884d0032000c42988330352202a021cbf70fad0066021805b00320124021807f08661fa2024c1110092000c42d806110ed024e21988388033044403f8019078e010c03cc4331101006602180790006216c43b8061090e0cfc455847317de127415e80190ef621a42b286cf01ae20ba03fc10f0fb501e60878043020a000c21a87db114a0f2c6b3885b00c30bec4544049886a010a00bc615002d010e44a8d630fde007415180190092391c04a82df0e721cec38f8043088e11244228129109501263f7801d0086111c224884510d201fc42540438fde007400c846f06fd006615f884a802f09843354003802e08a400181da802f012400c82cd108a08a4001884b003e005c0214049812611bc00c84351129010e243849b0ef61b3c03040198452000c00e881d008611cc00c88aa808708a4001801f090e126c3bd86cf1096010c00c806110862fcc41b404380321e7400bc115002d00660498229008601e477a8569003218cc15b800310960b1c07e801f080e1114024809b032a3214152824f0e721cbc08e8e00813720d401d8840812708a402180790032000c42582c7003e121c24d86fd0ef603bc3678093190a2172049c043003220d203cc1150452010c0a480031096007c3ed8a7b09421dbc21f806b87962292021c2290006007440e80870452000c00f80431096121c24d877b0d9e2114030cc8510ed0176642871d0169010e08a8042808b1bf407788688087000c42587db0136029200bc00310960bf43ed4005858e1bf417e80ef0f91) (ReplayFast.packedGroup 6 0x26bc2bb893c811b0cd44404087877e2202042c3c91101020e199888081030cc4440407f865e220203ec32d110101ee195888080f30ca44404077864a220202fc337110100c61a580308083010402f406b8512050201ec03d00090126614806b178d00c621786c2803f01240014001800200c44d8833d003d01be5ef806f16a62f0a03ac3bd110101ce03989a90c2e259a039c6110c262592038c03b0fa501be06180c116910096012830880970d3c02540458f4a0f7c2c684690d56027423d848d0089012e025888080db10e4002406b86ce0d94613406990ae224430b88a680c3005c030892680c712f41ce40618d1e005c48f861711d5002623c83550011017e27e8c7680bb1094002405b92c2097c4bb404b8096078c02f82f280b3105c19e8dda80af190c47f404f882a3d5a025c1e300960ccc1928ba080972e5c1968ce88093045c3ea403d88f600f201bc4791ccd00b614c8287006e15a40e08306804b137c27285f88007000c44e4023817a009200fcd9103ca12ca00ec003022e227a00cc019117e184446040198c26094200bc0171242184c47440178c2218544764009891a11aa002c89f000700643f78005003e000c00c804b1b49001642d801f000a005c00e88ab02ba0122002c0170fb60074002876f0ef6002425086cf10d2033c5298d66800b007424380050936020c02b85990045002600480050fb61dec367802d009310d4454402d803209ac1c78371105e22940e38225016e16b2004c019000a065c00488770246062c0f988a9114a016421f87750d9a01244af89430c0e00b2024c1e116ba20ba016c95f11f2089200bc017112a22ac02e801c802f005c016801d0546021c2438869057a1182016c0490fb6005c01680051a8e1afc15c8087090e126c3bd86cf0032013c1688363103a12dc454404f85ae006424a86b9114a19c41b8826912be20ba00bc02d009e0074043848710d2126c3b7877309421b2c5298877000a0d1c454801702222342027c02d009e007202cc06b0fb5013e00c840710ee0acc0028197068e351c2cc81f31d663bf411c8e5502a218f2016c04f005a226c03788aa805b01b400c8005003a121c24d877b0d9e016443b80cf10d2016c0a68147016222a4016838f1b6e04f4417405b803a1f6c036848710ee016c40e87ef0031016e160816d1149016602c811110390166002801903e6054c036801d090e126c3b986cb0ede128452988691e2a22a400c88950c2a01e4034401d803e012200cc84b0032044400f80050262121c0308019003a016c2398877057e018c1e68059078e15a4011801f000a04c4037c05d1129016e0308019003a001400f805b00e222ac16b8019092a01ba038c2a3057e04c4243808717e901be35f8d4706321bea034c82f08162292030c019003a007c002813100c2016a031c01f0fb5018615182bf090e015c5fa405b9ac6006202bc4711119006600f881d10961f6c02d805700c612843b78083000a00642c8802280b7212c3ed805b1eca0bf202dc057092a016c172811a80af207442588a500ae1f6a02dc0190fb5015e03183cb1b09013e0048004809304c4002404596f60b4a014c029113500ee07f880680730a0c06940299152190c4344023849a220200fc01f004610ec45440238046007c08a810f000a00e4454802900b5007e08a8877000a00ec02b82c10912007c0118005008a216c5358069105e0564137808d115501160308056803f001400f803b88e211cc01d40398b2218ac01c403b911a025c455401f800a008c087881d07b6018400f81970b6609c40558e8b07620b3c4ad80490332216a00fc005021e207403082c10912197c42d849b003e1dec01d80450d9e013c10d838f115620bc4f8816880c30b04244822e80b702ec43b88ab1102207444682a700e500a60118005040e0ae42c786a7039e05c434f4023822a21dc0118057076611cc455802300ae0ecc002847100b5008e452802300fa015a011c85b00ae122403089bf0ef61b3c011876f0942001400f8a530052013e43488a9071e08b441740298c520b74434402380ae018442d800508e20f0433b8095009e0ae4014802300de07c40938ac5046d01be24489bf0ef61b3c0864061800a016e04b888c80af043c40e4049840205ca01cc3e1010900a6040812a803f08a400f402380f601c2010c45302150016002884480332234068884a800b0014219801908e6016c24480030052126c3b887b310b61d9445440198042026402d804900321f3443f86ad05ca023c43c847100ea008c0ff8bdc8033008400c88ab0092082400282b30d5a0b9423f86a11c3a187c2bd853d031e145c0b240198052000c04c801910b21f64453882d078e10fc08f87750e3201da00cc0210132012400182e500c20f1c00c882310a2015c03a80cc803301841e3800508fe012415986ad0d42183417280031e56016c037843f00721dbc3b984a10d96018c00c882080df023c41580430419018602486ad00060acc79587c70fae02843e040218132016c2448021013e0084239868f0132016c2448005000603d404d87d5078e12743b887b30eca01fa010c881009201bc04c805b000a00a403088a90042228c244815a804322941e2843f0ee61b2c3ba86cd0ede1284292847f05660fc43ed802100c60f742e3888d1096169c2b482cb03f2))) (q (q (ReplayFast.packedGroup 6 0x24a01fcb470bbe01b4029888900d2021c05c84a90085008e00e805d10020c84289803d018202c402e88011be2226c1908513007a000405b895b002601b42fb85ef011a096400d80ab049201c44bb81b70046021c5f4403d80ba256c069806d00020c1425980ad001a226c40080590186006e0c68b6504b2015a000c05d00da034c009801d007a0034081858b0b22006c4ad803f0166019c0008b65105500fe2c884b30165006e00e803d0206162c2c8800d01a6004c058801b00da011401f8069047a12cc03c404580da386c2d08f49009601546f3403f8136019c022403d80ba034c009801d0162006c036803d007e31bc25983490bde08f46f8804780d2011604c804500fe01ec5d640459746017c684403f80da012c4ad83210a26020a01ec05d01a602c413e8074807701b402980690135006e06a80df011d00660438048802f0a840308c1b192e31a45f68d27177a340c01f801a8027197c06880b1019601740698027002600f44ad8045002e1424400800d00c6007408182bb012a226c00c8259008e00ec69b406381aa055c017869d027e155c2ef8186808f197c023823d1dda155c0c286d8808f197c3f8822700e601bc05f808701d5006602e801d002603440698027016200f400b88010206142415d804512b6025444d80cb019e197c031838308060e4432982231b8a1a8462780810fe2089c00c848b00de011c1358475040624bc06e8087127d02063ed80c5030a177c1018097000e028c5f64017808a004c068805d01a6009c058803d01ea256c00e80cb018e197c044851300c60e0c1c8865306420a3c3508c4f098601340818c39074217bc2fb844b036e080c5b287eb002e340c696808108e9011600980d100ba034c01380b1007a03d400e804500ba197c048808981a203d402e895b0cbe020e12c804f80520302022c03d12b6226c40082bb020638fc12c803b1a5234140418bbe8077197c073803b010e11d201ec0790d8601da009c0cb018e02c4067802700ba007406880d30026036406d8079001e019c03b4013808a226c32f803d1e920c84009800d1c3602b40448591006d00f6022803d0a6e00dc2c8858b0642200428982f0807b002c4ad865f0966004411e828f167e195c0398b42805f00f40744011819200bc1c08c3701760044006804e81db00ac05740d7810602045db40cd852e0a44258409f818e0eb203ec09f1a3a2ed403e8d1081770dcc45840a9816201da046c0ed0152023402f8c50801f16cc0074077817603cc03b807d176d02ee68f8d0d00fe2ec205ac205013e075c03bc07b01e5007e00f80b500ee020c5bf40b596fa01f465c4007800e009c05880b4800f009c0588bbb000e020c0588d22816703240668e66800f001c05d80f701ae033401b8355018e03240598415005d03de58c8ae909be192a06bc0f50162340205dc0bb01622eea05dc0bb00be001c07a80271616035c208800881af001c07a8027161600bc1fb8008805f035c004802f061212f425c82c907dd03d6069805d060902ee02f802719e5027e05d8ba500be342a04ec09d013e020c03e8cec81e7344c02f8ba681e30174036865281df141400140538d021682020c05306c2301c6368041190503b65af8b5b01022d82052cbb3014a2e6202dc05b01d709ac07840018406063c0008190812f014c04b8bcc818b2f6466380c51709010e5e28c13018a2d52002c043000900de01b800481d335c400240e59cc60012018c03100090116022800481c330bc002400980120012056c0ad0009037e1ab800481b7097400240d98586001206bc20f000903563d2800481a710bc00240d1886e0012067c113000903361e880048197129400240c988f20012063c4a30009030606080c7175e02045da40c7811a020c68e40c3800a0d5423c801105fe031c4f189e50185031e002835508f2031c5908b230185031e002835507a211e402f8b111626030e0278008818333ec5cd805f19ed02ee03d807f175d02e60438aac80eb200403c402b805601d43e740b79b020012001c5590006154205acbbb1a4601f468b407580ea00ac3ea40a78ab2000c6a84079814e01e2021c7a500da010a045c3d9000900ae0428087110d000e001802789560012001c00509be1374270800300a6059c0158cd919a2312c0138c248057137c05884dd09c2000c02984c702ce332c00e81830056022c3838125045630aa045c4e10006137c01584db006e02c42a481670e021c243a0825b176201e465283ff18c634a476a870b00260034026808b08e902c625680048147069c422401f803e32ea03cc0a319f1009e1f98026803f2e0403c8cbe800702c42a285490006221c043801e8007136c26f83b90a8a02c401b8002816300142a48075010a0ee408b87cf09be136c01b40af99f22ec40468d1e815702bc055808301022e3a057ccd1171a023466b40ab9716017c66940a998c2020c62940a7814e01dc03e8b9c814f2e9c0418cee8137026c6848bad00f233d2052c081011a2eb2015c05302c200ac5ca409b813633ac03e8b988137020c04d40a3976201e468640a184561c3204fcb9b00ee2e9204eccf71a1601e45d7409b974601dc5d6403d83fa00f202bc057125101ce3218073130501062ae804109fa073437540999766346c03e8d0e812f03040628b4e812b04640024093934e) (ReplayFast.packedGroup 4 0x33f200cc95b00da12cc00d401792b6092412580ab150a004200ac7f5010a25fa009c00f00ba226c01380b101a202d2007c02701620344000806d01de000c03c800781b600c2002c419002a1812001c50900050006068808b003a00040098006800300140698001017a033c0588017168e007c01281f7001e036a00bc0cb018e02c402e8017000a004c069806d0032177c2e9802101c60ec40188d5b0076014412c821b0bfd00866b780e51c7e00e200cc0cb0162001400980d30002012c00c83550716173404f401781620174002801301a601b400080cb002e12cc00c807700ce137c785802100d600cc11e82370c6e0a1c30080088043004c069806d0002014c034840901890066036833b00620eac58d8046802f195c014809c800b01b402e803d000a005c32b804e802f008c026800100ba034c0098015003a02c406380cb000e26cc5a38005007a256c036825900a203342898605016e11ac0788e550742008462785ef00d23b440528203036e019400b400780da1f5a002c03d0002017405b85090046007404a80cb0162013401a800d12b6004c069806d0b761f5c5a3806f0bbe174c003803f01aa0014031802f1ade3a0471f8de700a2059c0218087003201045f380a117a5010e02d898a807f2d1c2ef800700da00fc77685571b9a)) (q (ReplayFast.packedGroup 3 0xc003802701a600144ad80a7003a0a3c00480f501d9003e000806d00ba034400580b10196000c003802701a600140078513064200344ad801d186e004414780090e5203c2008cab10cb2166c2ce80b7001206f40dd802c801f144c0078e5501c20a1c15c83910012094a007c5131ade03941c88d88800f0344013800100da000c05380a88007009c068800100da002c069805d001e00440778003000e0272008c027018e030403e830500222c84588805f13c5003e02e889b01a2034c00780130032000402e80d301a2002c05880c7003a009c44d800f002602bc4ad825900da00ac00c808d0156005c00a866501ae) (ReplayFast.packedGroup 1 0x68800100da034c02e80b1003a009c00180a7000e144c190800d001e00145588309006e03b2002c00100da0174068800b0162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26613 : (runProg 6 (evenMask 217) (s26613,get4 s26613 0) p26613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h63 h64 h76 h78 h80 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4185 u14 14) u63 63) u78 78) u127 127)
  have u81 := (R (R (R (R Z4186 u14 14) u63 63) u78 78) u127 127)
  have u33 := (R (R (R (R Z4187 u14 14) u63 63) u78 78) u127 127)
  have u97 := (R (R (R (R Z4188 u14 14) u63 63) u78 78) u127 127)
  have good : Claims4 f s26613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4887,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1237,Z6070,Z1237,Z1237⟩,⟨(R u108 Z2176 108),(R Z7064 u75 75),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u113 Z2927 113)⟩,⟨⟨Z285,(R (R (R (R Z5156 u14 14) u63 63) u78 78) u127 127),Z285,Z285⟩,⟨(R u93 Z1484 93),(R Z6402 u24 24),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z7523,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5367,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1757,Z6592,Z1757,Z1757⟩,⟨(R u49 Z2590 49),(R Z7762 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3488⟩,⟨⟨Z1019,(R (R Z5706 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1967,(R (R Z6821 u24 24) u68 68),Z1967,Z1967⟩,Z2768,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5074 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1292 93),(R Z6124 u24 24),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2271 108),(R (R Z7226 u64 64) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2979⟩,⟨⟨(R Z323 u39 39),(R (R Z5187 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1500,(R (R Z6451 u24 24) u92 92),Z1500,Z1500⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7582 u92 92),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3207⟩,⟨⟨(R Z904 u17 17),Z5401,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1815 u97 97),Z6666,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2642,Z7810,Z2642,Z2642⟩,Z3540⟩,⟨⟨(R Z1091 u81 81),Z5800,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z2015 103),(R Z6850 u68 68),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2784,Z3852⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5099 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z6204 u74 74),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2298 45),(R (R Z7334 u24 24) u75 75),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2999⟩,⟨⟨Z357,Z5245,Z357,Z357⟩,⟨(R u29 Z1556 29),(R Z6486 u24 24),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z7654 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3320⟩,⟨⟨Z936,Z5521,Z936,Z936⟩,⟨(R u108 Z1849 108),(R Z6708 u64 64),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2663,Z3619⟩,⟨⟨Z1143,(R Z5976 u68 68),Z1143,Z1143⟩,⟨Z2044,(R Z6889 u24 24),Z2044,Z2044⟩,Z2846,(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5131 u14 14) u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1417,(R Z6276 u75 75),Z1417,Z1417⟩,⟨(R u109 Z2322 109),(R Z7371 u75 75),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3054⟩,⟨⟨(R u1 Z408 1),Z5330,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6536,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7729 u64 64) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3382⟩,⟨⟨(R Z985 u81 81),Z5622,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1936,(R (R Z6773 u68 68) u75 75),Z1936,Z1936⟩,(R u113 Z2713 113),Z3689⟩,⟨⟨Z1191,(R Z6020 u68 68),Z1191,Z1191⟩,⟨Z2072,(R (R Z6991 u64 64) u92 92),Z2072,Z2072⟩,Z2880,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5057 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1245,Z6082,Z1245,Z1245⟩,⟨Z2205,Z7087,Z2205,Z2205⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z5162 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1488 93),Z6412,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z7541,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z748 u16 16),Z5377,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1762 u97 97),Z6610,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2604 113),Z7773,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩,⟨⟨(R Z1037 u92 92),Z5719,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1973,(R (R (R Z6828 u24 24) u64 64) u68 68),Z1973,Z1973⟩,Z2772,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5079 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1307,Z6148,Z1307,Z1307⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z7267 u74 74),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z2985⟩,⟨⟨(R u103 Z335 103),(R (R (R (R Z5191 u14 14) u63 63) u78 78) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1505 29),(R Z6458 u24 24),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2478 108),Z7625,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3303⟩,⟨⟨Z921,(R (R Z5416 u63 63) u127 127),Z921,Z921⟩,⟨Z1822,Z6674,Z1822,Z1822⟩,⟨Z2647,(R Z7817 u64 64),Z2647,Z2647⟩,Z3582⟩,⟨⟨(R Z1116 u24 24),(R (R Z5851 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2022 103),(R Z6857 u68 68),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2810 u39 39),Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5106 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1370,(R Z6220 u74 74),Z1370,Z1370⟩,⟨(R u45 Z2305 45),(R (R Z7344 u75 75) u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3029⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5267 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1580 93),(R Z6496 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),(R Z7665 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3328⟩,⟨⟨(R Z962 u17 17),(R (R Z5585 u63 63) u127 127),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1856,(R (R Z6720 u68 68) u92 92),Z1856,Z1856⟩,Z2670,Z3635⟩,⟨⟨Z1147,(R (R Z5984 u24 24) u68 68),Z1147,Z1147⟩,⟨Z2049,(R (R Z6916 u64 64) u74 74),Z2049,Z2049⟩,Z2867,(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z5137 u14 14) u63 63) u78 78) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1424,(R (R Z6292 u64 64) u75 75),Z1424,Z1424⟩,⟨(R u109 Z2326 109),(R (R Z7396 u64 64) u75 75),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z5345,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R Z1654 u92 92),Z6552,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2556 113),Z7735,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3412⟩,⟨⟨Z991,Z5653,Z991,Z991⟩,⟨Z1946,(R (R Z6795 u68 68) u92 92),Z1946,Z1946⟩,Z2734,Z3719⟩,⟨⟨Z1197,(R (R Z6028 u64 64) u68 68),Z1197,Z1197⟩,⟨(R u109 Z2116 109),(R Z7015 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2884,Z4790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5064 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1251,(R Z6098 u64 64),Z1251,Z1251⟩,⟨(R u108 Z2217 108),(R (R Z7127 u64 64) u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z2958⟩,⟨⟨(R Z298 u78 78),(R (R Z5175 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1492 93),Z6428,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),(R Z7545 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5381 u63 63) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6622,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2614 113),Z7785,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3501⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z5739,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R u103 Z2004 103),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2776,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5088 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,(R Z6168 u64 64),Z1327,Z1327⟩,⟨(R u108 Z2282 108),(R (R Z7292 u64 64) u74 74),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z2990⟩,⟨⟨(R u103 Z342 103),Z5197,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1528 93),(R Z6470 u24 24),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R (R Z7638 u24 24) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3311 u127 127)⟩,⟨⟨Z926,Z5434,Z926,Z926⟩,⟨Z1830,Z6684,Z1830,Z1830⟩,⟨Z2651,Z7844,Z2651,Z2651⟩,Z3591⟩,⟨⟨Z1127,Z5935,Z1127,Z1127⟩,⟨(R u103 Z2026 103),(R (R Z6862 u64 64) u68 68),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2820,Z3868⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z5118 u14 14) u78 78),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1404,(R Z6244 u75 75),Z1404,Z1404⟩,⟨(R u109 Z2314 109),(R Z7354 u75 75),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3045⟩,⟨⟨Z382,(R (R Z5297 u63 63) u127 127),Z382,Z382⟩,⟨(R u93 Z1591 93),(R Z6512 u92 92),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z7689 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3341⟩,⟨⟨Z970,Z5595,Z970,Z970⟩,⟨Z1871,(R (R Z6736 u24 24) u68 68),Z1871,Z1871⟩,Z2675,Z3642⟩,⟨⟨(R Z1172 u24 24),(R Z5996 u68 68),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2058 103),(R Z6959 u24 24),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2872,(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨Z244,(R (R Z5144 u14 14) u78 78),Z244,Z244⟩,⟨(R Z1434 u12 12),(R Z6356 u24 24),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2331 45),Z7495,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3079⟩,⟨⟨(R Z533 u12 12),Z5352,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1735 u33 33),(R Z6566 u64 64),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2576 49),Z7742,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3420⟩,⟨⟨Z998,Z5668,Z998,Z998⟩,⟨Z1951,(R (R Z6806 u24 24) u68 68),Z1951,Z1951⟩,Z2748,Z3759⟩,⟨⟨Z1228,Z6046,Z1228,Z1228⟩,⟨Z2136,(R Z7055 u75 75),Z2136,Z2136⟩,Z2888,Z4831⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5070 u14 14) u78 78),Z35,Z35⟩,⟨(R u29 Z1255 29),(R Z6108 u75 75),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,Z7165,Z2229,Z2229⟩,Z2970⟩,⟨⟨Z305,(R (R Z5181 u14 14) u78 78),Z305,Z305⟩,⟨(R u93 Z1496 93),Z6440,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7566 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3196⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5388,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u103 Z1797 103),Z6656,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2626,(R Z7796 u64 64),Z2626,Z2626⟩,Z3512⟩,⟨⟨(R u93 Z1076 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2009 103),(R Z6845 u68 68),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2780,Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5092 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1355 u92 92),(R (R Z6186 u24 24) u74 74),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7324 u75 75),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z2994⟩,⟨⟨(R u103 Z346 103),(R (R Z5207 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1535 93),(R Z6478 u24 24),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R Z7643 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3315 u127 127)⟩,⟨⟨(R Z931 u81 81),Z5458,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1839 u44 44),Z6696,(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2659,Z3614⟩,⟨⟨Z1135,(R Z5960 u68 68),Z1135,Z1135⟩,⟨Z2030,(R Z6876 u68 68),Z2030,Z2030⟩,(R Z2835 u127 127),Z3878⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5125 u14 14) u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z6256 u75 75),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2318 109),(R Z7365 u75 75),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3049⟩,⟨⟨(R u80 Z393 80),Z5314,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6524 u92 92),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2532 49),(R Z7709 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3357⟩,⟨⟨Z980,Z5606,Z980,Z980⟩,⟨(R u109 Z1906 109),(R (R (R Z6767 u24 24) u68 68) u75 75),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2679,Z3649⟩,⟨⟨Z1181,(R Z6008 u68 68),Z1181,Z1181⟩,⟨(R u103 Z2064 103),(R Z6979 u24 24),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2876,(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨Z270,(R (R Z5148 u14 14) u78 78),Z270,Z270⟩,⟨(R Z1439 u12 12),Z6380,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2357 109),(R Z7506 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u108 Z3084 108)⟩,⟨⟨(R Z537 u12 12),Z5358,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1751,Z6580,Z1751,Z1751⟩,⟨(R u49 Z2586 49),(R Z7747 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3428⟩,⟨⟨Z1005,(R (R Z5679 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1963,(R (R Z6817 u64 64) u68 68),Z1963,Z1963⟩,Z2755,Z3763⟩,⟨⟨Z1232,(R Z6058 u92 92),Z1232,Z1232⟩,⟨(R u108 Z2165 108),(R Z7059 u75 75),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z2892,Z4859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4893 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1240,Z6072,Z1240,Z1240⟩,⟨Z2179,(R Z7065 u75 75),Z2179,Z2179⟩,(R u113 Z2928 113)⟩,⟨⟨Z286,(R (R Z5158 u14 14) u78 78),Z286,Z286⟩,⟨(R u93 Z1485 93),(R Z6404 u24 24),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u78 78),Z7527,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u108 Z3095 108)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5372 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1759 u97 97),Z6596,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2591 49),(R Z7767 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3489⟩,⟨⟨Z1022,(R (R Z5707 u63 63) u127 127),Z1022,Z1022⟩,⟨Z1969,(R (R Z6823 u24 24) u68 68),Z1969,Z1969⟩,Z2769,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5075 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1293 93),Z6132,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z2982⟩,⟨⟨Z329,(R (R Z5188 u14 14) u78 78),Z329,Z329⟩,⟨(R u29 Z1501 29),(R (R Z6452 u24 24) u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z7587 u64 64) u92 92),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3208⟩,⟨⟨(R Z906 u17 17),(R (R Z5407 u63 63) u127 127),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1818,Z6668,Z1818,Z1818⟩,⟨Z2644,(R Z7811 u64 64),Z2644,Z2644⟩,Z3564⟩,⟨⟨Z1095,(R (R Z5806 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u103 Z2016 103),(R Z6853 u68 68),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2785,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5100 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,(R Z6212 u74 74),Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R (R Z7335 u24 24) u75 75),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3009⟩,⟨⟨Z360,Z5247,Z360,Z360⟩,⟨(R u29 Z1564 29),(R Z6488 u24 24),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z7661 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3324⟩,⟨⟨(R Z957 u17 17),Z5523,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1850,(R Z6710 u64 64),Z1850,Z1850⟩,Z2666,Z3620⟩,⟨⟨Z1144,(R Z5978 u68 68),Z1144,Z1144⟩,⟨Z2045,(R Z6890 u92 92),Z2045,Z2045⟩,Z2852,(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5134 u14 14) u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1418,(R Z6280 u75 75),Z1418,Z1418⟩,⟨(R u109 Z2323 109),(R (R Z7376 u64 64) u75 75),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3056⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z5339 u63 63) u127 127),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6540,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7731 u64 64) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3385⟩,⟨⟨(R Z986 u81 81),(R (R Z5624 u63 63) u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1937,(R (R (R Z6778 u64 64) u68 68) u75 75),Z1937,Z1937⟩,(R u113 Z2714 113),Z3690⟩,⟨⟨Z1193,(R Z6022 u68 68),Z1193,Z1193⟩,⟨Z2082,(R Z7000 u64 64),Z2082,Z2082⟩,Z2881,Z4785⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5060 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1246,Z6084,Z1246,Z1246⟩,⟨Z2208,(R Z7110 u24 24),Z2208,Z2208⟩,Z2942⟩,⟨⟨(R Z295 u78 78),(R (R Z5163 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1489 93),Z6416,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z7542,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z758 80),Z5378,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1763 u97 97),Z6612,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2605 113),Z7774,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3496⟩,⟨⟨(R Z1038 u68 68),Z5722,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1974,(R (R Z6829 u68 68) u92 92),Z1974,Z1974⟩,Z2773,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5085 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1321,Z6150,Z1321,Z1321⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7269 u74 74),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z2987⟩,⟨⟨(R u103 Z336 103),(R (R (R (R Z5192 u14 14) u63 63) u78 78) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1507 29),(R Z6460 u24 24),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z7634 u24 24) u92 92),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3304⟩,⟨⟨Z922,(R (R Z5417 u63 63) u127 127),Z922,Z922⟩,⟨Z1824,Z6676,Z1824,Z1824⟩,⟨Z2648,Z7835,Z2648,Z2648⟩,Z3585⟩,⟨⟨(R Z1117 u24 24),(R (R Z5859 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2023 103),(R Z6858 u68 68),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u103 Z2816 103),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5114 u14 14) u63 63) u78 78) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,(R Z6224 u74 74),Z1380,Z1380⟩,⟨(R u45 Z2306 45),(R (R Z7345 u75 75) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3033⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5276 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1581 93),(R Z6500 u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),(R (R Z7666 u24 24) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3333⟩,⟨⟨Z967,Z5588,Z967,Z967⟩,⟨(R u108 Z1858 108),(R Z6723 u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2671,Z3637⟩,⟨⟨Z1148,(R (R Z5986 u68 68) u92 92),Z1148,Z1148⟩,⟨Z2050,(R (R Z6931 u64 64) u75 75),Z2050,Z2050⟩,Z2868,(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5138 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1426,Z6350,Z1426,Z1426⟩,⟨(R u109 Z2328 109),(R Z7490 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R Z483 u12 12),Z5349,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1712,Z6556,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z7738,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3413⟩,⟨⟨Z992,Z5659,Z992,Z992⟩,⟨Z1947,(R Z6798 u68 68),Z1947,Z1947⟩,Z2742,Z3735⟩,⟨⟨Z1198,Z6030,Z1198,Z1198⟩,⟨(R u109 Z2121 109),Z7029,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2885,(R (R Z4798 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5066 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1252,(R Z6099 u64 64),Z1252,Z1252⟩,⟨(R u108 Z2218 108),Z7149,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z2959⟩,⟨⟨(R Z299 u78 78),(R (R Z5176 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1493 93),Z6430,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7556 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5383,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1789 u33 33),Z6624,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2615 113),(R Z7786 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3503⟩,⟨⟨Z1042,Z5741,Z1042,Z1042⟩,⟨(R u103 Z2006 103),(R Z6839 u68 68),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2777,Z3824⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z5089 u14 14) u78 78),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1329,(R (R Z6172 u74 74) u75 75),Z1329,Z1329⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z7311 u75 75),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z2991⟩,⟨⟨Z343,Z5198,Z343,Z343⟩,⟨(R u93 Z1530 93),(R Z6472 u24 24),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),(R (R Z7640 u24 24) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3312 u127 127)⟩,⟨⟨Z927,Z5441,Z927,Z927⟩,⟨Z1831,(R Z6686 u64 64),Z1831,Z1831⟩,⟨Z2652,Z7846,Z2652,Z2652⟩,Z3594⟩,⟨⟨Z1128,(R Z5954 u68 68),Z1128,Z1128⟩,⟨(R u103 Z2027 103),(R Z6871 u68 68),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u103 Z2823 103),Z3874⟩⟩,⟨⟨⟨Z147,(R (R Z5120 u14 14) u78 78),Z147,Z147⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z6246 u24 24) u75 75),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2315 109),(R Z7356 u75 75),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3046 u127 127)⟩,⟨⟨(R u80 Z387 80),(R (R Z5302 u63 63) u127 127),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1593 93),(R Z6514 u92 92),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),(R Z7691 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3351⟩,⟨⟨Z971,Z5598,Z971,Z971⟩,⟨(R u45 Z1880 45),(R (R Z6737 u68 68) u92 92),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2676,Z3644⟩,⟨⟨Z1175,(R Z5998 u68 68),Z1175,Z1175⟩,⟨(R u103 Z2059 103),Z6963,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2873,(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5145 u14 14) u78 78),Z247,Z247⟩,⟨Z1435,(R Z6358 u92 92),Z1435,Z1435⟩,⟨(R u45 Z2332 45),(R Z7500 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3080⟩,⟨⟨(R Z534 u12 12),Z5353,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1736 u33 33),(R Z6568 u64 64),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2577 49),Z7743,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3422⟩,⟨⟨Z999,Z5669,Z999,Z999⟩,⟨Z1956,(R (R Z6807 u68 68) u92 92),Z1956,Z1956⟩,Z2749,Z3760⟩,⟨⟨Z1229,Z6052,Z1229,Z1229⟩,⟨Z2156,(R (R Z7056 u24 24) u75 75),Z2156,Z2156⟩,Z2889,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5071 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1281 93),Z6118,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2241 u75 75),(R Z7171 u64 64),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z2973⟩,⟨⟨Z308,(R (R (R (R Z5182 u14 14) u63 63) u78 78) u127 127),Z308,Z308⟩,⟨(R u93 Z1497 93),Z6444,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7567 u24 24) u92 92),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3198⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5389 u63 63) u127 127),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u103 Z1808 103),Z6658,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,Z7805,Z2628,Z2628⟩,Z3528⟩,⟨⟨(R u93 Z1077 93),Z5757,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2010 103),(R Z6846 u68 68),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2781,Z3842⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5093 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z6192 u74 74) u92 92),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z7331 u64 64) u75 75),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z2995⟩,⟨⟨Z347,Z5223,Z347,Z347⟩,⟨Z1553,(R Z6480 u24 24),Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z7644 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3316⟩,⟨⟨(R Z932 u81 81),Z5461,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1845,(R Z6700 u64 64),Z1845,Z1845⟩,Z2660,Z3615⟩,⟨⟨Z1137,(R (R Z5964 u68 68) u74 74),Z1137,Z1137⟩,⟨Z2041,(R (R Z6877 u64 64) u68 68),Z2041,Z2041⟩,Z2840,Z3879⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z5126 u14 14) u63 63) u78 78) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z6260 u75 75),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2319 109),(R Z7366 u75 75),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3050 u127 127)⟩,⟨⟨Z395,Z5317,Z395,Z395⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6528 u92 92),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7711 u64 64) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3359⟩,⟨⟨Z982,Z5611,Z982,Z982⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6769 u68 68) u75 75),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2680,Z3651⟩,⟨⟨Z1184,(R Z6010 u68 68),Z1184,Z1184⟩,⟨(R u103 Z2066 103),(R Z6980 u24 24),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2877,(R (R (R (R Z4767 u14 14) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z276,(R (R Z5153 u14 14) u78 78),Z276,Z276⟩,⟨(R u29 Z1468 29),Z6382,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),(R Z7514 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u108 Z3086 108)⟩,⟨⟨Z618,Z5360,Z618,Z618⟩,⟨Z1754,Z6582,Z1754,Z1754⟩,⟨(R u49 Z2587 49),Z7757,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3430⟩,⟨⟨Z1009,Z5696,Z1009,Z1009⟩,⟨Z1964,(R (R (R Z6818 u24 24) u68 68) u92 92),Z1964,Z1964⟩,Z2762,Z3764⟩,⟨⟨Z1233,(R Z6060 u92 92),Z1233,Z1233⟩,⟨Z2170,(R Z7060 u75 75),Z2170,Z2170⟩,Z2893,Z4864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4898,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1242,Z6078,Z1242,Z1242⟩,⟨(R Z2187 u74 74),(R Z7066 u75 75),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u113 Z2933 113)⟩,⟨⟨Z289,(R (R Z5159 u14 14) u78 78),Z289,Z289⟩,⟨(R u93 Z1486 93),(R Z6406 u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z7531,Z2382,Z2382⟩,(R Z3100 u92 92)⟩,⟨⟨Z724,Z5373,Z724,Z724⟩,⟨(R Z1760 u97 97),(R Z6600 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2602 113),(R Z7768 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3491⟩,⟨⟨Z1028,Z5713,Z1028,Z1028⟩,⟨Z1971,(R (R Z6826 u24 24) u68 68),Z1971,Z1971⟩,Z2770,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5076 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1299 93),Z6138,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z7240 u74 74) u92 92),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z2983⟩,⟨⟨(R u103 Z330 103),(R (R (R (R Z5189 u14 14) u63 63) u78 78) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1502 29),(R Z6454 u24 24),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z7611 u64 64),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3209⟩,⟨⟨(R Z907 u17 17),Z5412,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1819,(R Z6670 u64 64),Z1819,Z1819⟩,⟨Z2645,Z7815,Z2645,Z2645⟩,Z3575⟩,⟨⟨Z1102,Z5811,Z1102,Z1102⟩,⟨(R u103 Z2019 103),(R Z6854 u68 68),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2786,Z3855⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z5101 u14 14) u63 63) u78 78) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1368,(R Z6214 u74 74),Z1368,Z1368⟩,⟨(R u45 Z2300 45),(R (R Z7337 u24 24) u75 75),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3015⟩,⟨⟨Z366,Z5255,Z366,Z366⟩,⟨(R u29 Z1565 29),(R (R Z6490 u24 24) u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7662 u24 24),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3325⟩,⟨⟨(R Z959 u17 17),Z5526,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u108 Z1852 108),(R Z6712 u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2667,Z3632⟩,⟨⟨Z1145,(R Z5980 u68 68),Z1145,Z1145⟩,⟨Z2047,Z6898,Z2047,Z2047⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5135 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1420,(R Z6284 u75 75),Z1420,Z1420⟩,⟨(R u109 Z2324 109),(R (R Z7387 u64 64) u75 75),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3061⟩,⟨⟨Z469,Z5340,Z469,Z469⟩,⟨(R u80 Z1642 80),Z6548,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2554 113),(R (R Z7732 u64 64) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3395⟩,⟨⟨(R Z988 u81 81),(R (R Z5637 u63 63) u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1940,(R Z6793 u68 68),Z1940,Z1940⟩,(R u113 Z2720 113),Z3691⟩,⟨⟨Z1195,(R Z6024 u68 68),Z1195,Z1195⟩,⟨(R u45 Z2084 45),Z7013,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2882,Z4788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5062 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1248,Z6092,Z1248,Z1248⟩,⟨Z2209,(R (R Z7117 u24 24) u64 64),Z2209,Z2209⟩,Z2946⟩,⟨⟨Z296,(R (R (R (R Z5164 u14 14) u63 63) u78 78) u127 127),Z296,Z296⟩,⟨(R u93 Z1490 93),Z6420,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7543,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z776 u75 75),Z5379,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1765,Z6616,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z7775 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3498⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5735,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1975,(R (R Z6831 u68 68) u92 92),Z1975,Z1975⟩,Z2774,Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5086 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,Z6152,Z1322,Z1322⟩,⟨(R u108 Z2280 108),(R (R Z7271 u64 64) u74 74),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z2988⟩,⟨⟨Z340,Z5193,Z340,Z340⟩,⟨(R u29 Z1509 29),(R Z6462 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z7635 u24 24) u92 92),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3305⟩,⟨⟨Z923,(R (R Z5430 u63 63) u127 127),Z923,Z923⟩,⟨Z1825,Z6680,Z1825,Z1825⟩,⟨Z2649,(R Z7841 u64 64),Z2649,Z2649⟩,Z3586⟩,⟨⟨Z1122,(R (R Z5861 u63 63) u127 127),Z1122,Z1122⟩,⟨(R u103 Z2024 103),(R Z6860 u68 68),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2817,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5116 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,(R Z6228 u74 74),Z1383,Z1383⟩,⟨(R u45 Z2312 45),(R (R (R Z7352 u64 64) u75 75) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3034⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5279,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1582 93),(R Z6504 u92 92),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),(R Z7676 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3335⟩,⟨⟨Z968,Z5589,Z968,Z968⟩,⟨(R u108 Z1861 108),(R (R Z6730 u64 64) u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2672,Z3639⟩,⟨⟨Z1167,(R (R Z5988 u68 68) u92 92),Z1167,Z1167⟩,⟨(R Z2053 u39 39),Z6956,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2870,(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5139 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1428,Z6352,Z1428,Z1428⟩,⟨Z2329,Z7491,Z2329,Z2329⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨Z525,Z5350,Z525,Z525⟩,⟨Z1723,Z6560,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z7739,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3417⟩,⟨⟨Z993,Z5661,Z993,Z993⟩,⟨Z1948,(R Z6800 u68 68),Z1948,Z1948⟩,Z2743,Z3756⟩,⟨⟨Z1199,Z6032,Z1199,Z1199⟩,⟨(R u109 Z2122 109),(R Z7035 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2886,(R (R Z4825 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5067 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1253,(R Z6100 u64 64),Z1253,Z1253⟩,⟨(R u108 Z2220 108),Z7150,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z2962⟩,⟨⟨Z300,(R (R (R (R Z5177 u14 14) u63 63) u78 78) u127 127),Z300,Z300⟩,⟨(R u93 Z1494 93),Z6432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z7559,Z2435,Z2435⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5386,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6628 u64 64),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2616 113),Z7789,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3505⟩,⟨⟨(R u29 Z1044 29),(R (R Z5749 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2007 103),(R Z6840 u68 68),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2778,Z3825⟩⟩,⟨⟨⟨Z88,(R (R Z5090 u14 14) u78 78),Z88,Z88⟩,⟨Z1342,(R Z6180 u74 74),Z1342,Z1342⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7312 u75 75),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z2992⟩,⟨⟨(R u103 Z344 103),Z5204,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1531 93),(R Z6474 u24 24),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),(R (R Z7641 u24 24) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3313 u127 127)⟩,⟨⟨Z929,Z5443,Z929,Z929⟩,⟨Z1834,(R Z6688 u64 64),Z1834,Z1834⟩,⟨Z2653,(R Z7848 u64 64),Z2653,Z2653⟩,Z3595⟩,⟨⟨Z1133,(R Z5956 u68 68),Z1133,Z1133⟩,⟨(R u103 Z2028 103),(R Z6872 u68 68),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u103 Z2829 103),Z3875⟩⟩,⟨⟨⟨Z148,(R (R Z5123 u14 14) u78 78),Z148,Z148⟩,⟨(R Z1408 u92 92),(R (R Z6248 u24 24) u75 75),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),(R Z7362 u75 75),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u80 Z388 80),(R (R Z5311 u63 63) u127 127),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1604 u127 127),(R Z6516 u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2530 49),(R (R Z7704 u64 64) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3352⟩,⟨⟨Z972,Z5601,Z972,Z972⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6745 u68 68),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2677,Z3645⟩,⟨⟨Z1179,(R Z6000 u68 68),Z1179,Z1179⟩,⟨(R u103 Z2060 103),(R (R Z6971 u24 24) u92 92),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z2874,(R (R Z4764 u14 14) u78 78)⟩⟩,⟨⟨⟨Z263,(R (R Z5146 u14 14) u78 78),Z263,Z263⟩,⟨(R Z1437 u12 12),(R Z6360 u92 92),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2335 45),(R (R Z7501 u24 24) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u108 Z3081 108)⟩,⟨⟨(R Z535 u12 12),Z5356,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1749,Z6572,Z1749,Z1749⟩,⟨(R u49 Z2578 49),Z7745,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3424⟩,⟨⟨Z1003,(R (R Z5671 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1961,(R Z6809 u68 68),Z1961,Z1961⟩,Z2750,Z3761⟩,⟨⟨Z1230,(R Z6054 u24 24),Z1230,Z1230⟩,⟨(R Z2157 u44 44),(R (R Z7057 u75 75) u92 92),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2890,Z4846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5072 u14 14) u63 63) u78 78) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1286 93),Z6120,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2269 108),(R (R Z7180 u74 74) u75 75),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z2976⟩,⟨⟨Z314,(R (R Z5183 u14 14) u78 78),Z314,Z314⟩,⟨(R u93 Z1498 93),(R Z6448 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7570 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3205⟩,⟨⟨Z883,Z5399,Z883,Z883⟩,⟨(R u103 Z1809 103),Z6660,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2639,Z7806,Z2639,Z2639⟩,Z3531⟩,⟨⟨(R u93 Z1082 93),Z5783,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2012 103),(R (R Z6847 u64 64) u68 68),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2782,Z3848⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5096 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z6196 u74 74),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2289 108),(R (R (R Z7332 u24 24) u75 75) u92 92),(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z2996⟩,⟨⟨Z353,Z5238,Z353,Z353⟩,⟨(R u29 Z1554 29),(R Z6482 u24 24),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R Z7646 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3318⟩,⟨⟨(R Z933 u81 81),(R (R Z5507 u63 63) u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u108 Z1846 108),Z6704,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2661,Z3617⟩,⟨⟨Z1140,(R (R Z5968 u68 68) u75 75),Z1140,Z1140⟩,⟨Z2042,(R (R Z6882 u64 64) u68 68),Z2042,Z2042⟩,Z2841,Z3881⟩⟩,⟨⟨⟨Z164,(R (R Z5127 u14 14) u78 78),Z164,Z164⟩,⟨(R Z1412 u75 75),(R Z6272 u75 75),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2320 109),(R Z7368 u75 75),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u80 Z399 80),Z5318,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6530 u64 64) u92 92),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7722 u64 64) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3373⟩,⟨⟨(R Z983 u81 81),Z5613,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6770 u68 68) u75 75),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u49 Z2682 49),Z3656⟩,⟨⟨Z1186,(R Z6012 u68 68),Z1186,Z1186⟩,⟨Z2068,(R (R Z6981 u24 24) u64 64),Z2068,Z2068⟩,Z2878,Z4771⟩⟩,⟨⟨⟨Z277,(R (R Z5154 u14 14) u78 78),Z277,Z277⟩,⟨(R u29 Z1474 29),Z6392,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),(R Z7516 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3089⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5361,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1755,Z6584,Z1755,Z1755⟩,⟨(R u49 Z2588 49),(R Z7758 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3460⟩,⟨⟨(R Z1015 u24 24),(R (R Z5697 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1965,(R (R Z6819 u24 24) u68 68),Z1965,Z1965⟩,Z2763,Z3765⟩,⟨⟨Z1234,Z6064,Z1234,Z1234⟩,⟨(R u108 Z2173 108),(R Z7062 u75 75),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u49 Z2895 49),Z4872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4902 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1243,Z6080,Z1243,Z1243⟩,⟨Z2189,Z7085,Z2189,Z2189⟩,(R u113 Z2934 113)⟩,⟨⟨Z292,(R (R Z5161 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1487 93),(R Z6408 u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z7540,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z747 u16 16),Z5375,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1761 u97 97),Z6608,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2603 113),Z7770,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3493⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z5714,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1972,(R (R Z6827 u24 24) u68 68),Z1972,Z1972⟩,Z2771,Z3797⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5078 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1304 u81 81),Z6146,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u108 Z2276 108),(R Z7249 u74 74),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z2984⟩,⟨⟨(R u103 Z333 103),(R (R Z5190 u14 14) u78 78),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1504 29),(R Z6456 u24 24),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2476 80),(R Z7622 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3301⟩,⟨⟨Z920,Z5415,Z920,Z920⟩,⟨Z1821,(R Z6672 u64 64),Z1821,Z1821⟩,⟨Z2646,(R Z7816 u64 64),Z2646,Z2646⟩,Z3581⟩,⟨⟨Z1114,(R (R Z5815 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u103 Z2021 103),(R (R Z6855 u64 64) u68 68),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2787,Z3857⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5105 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1369,(R Z6216 u74 74),Z1369,Z1369⟩,⟨(R u45 Z2304 45),(R (R (R Z7342 u24 24) u64 64) u75 75),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3023⟩,⟨⟨(R Z375 u16 16),Z5265,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z6492 u24 24) u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R Z7664 u24 24),Z2522,Z2522⟩,Z3326⟩,⟨⟨(R Z960 u17 17),(R (R Z5550 u63 63) u127 127),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u108 Z1855 108),(R (R Z6719 u24 24) u68 68),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2669,Z3633⟩,⟨⟨Z1146,(R (R Z5982 u24 24) u68 68),Z1146,Z1146⟩,⟨Z2048,(R Z6909 u74 74),Z2048,Z2048⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5136 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1422,(R Z6288 u75 75),Z1422,Z1422⟩,⟨(R u109 Z2325 109),(R Z7390 u75 75),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3067⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z5342,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u80 Z1652 80),Z6550,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2555 113),Z7733,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3399⟩,⟨⟨Z989,(R (R Z5651 u63 63) u127 127),Z989,Z989⟩,⟨Z1943,(R (R Z6794 u24 24) u68 68),Z1943,Z1943⟩,Z2731,Z3708⟩,⟨⟨Z1196,(R (R Z6026 u64 64) u68 68),Z1196,Z1196⟩,⟨(R u109 Z2110 109),Z7014,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2883,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5063 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1250,(R Z6097 u64 64),Z1250,Z1250⟩,⟨(R Z2212 u44 44),(R Z7120 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2953⟩,⟨⟨(R Z297 u78 78),(R (R Z5174 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1491 93),Z6426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7544,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3158⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5380,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6620,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2613 113),Z7784,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3500⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z5736,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1976,(R (R Z6833 u68 68) u92 92),Z1976,Z1976⟩,Z2775,Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5087 u14 14) u63 63) u78 78) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,(R Z6166 u64 64),Z1323,Z1323⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7285 u74 74),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z2989⟩,⟨⟨(R u103 Z341 103),Z5194,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1527 93),(R Z6464 u24 24),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2481 80),(R (R Z7637 u24 24) u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3308⟩,⟨⟨Z924,Z5432,Z924,Z924⟩,⟨Z1828,Z6682,Z1828,Z1828⟩,⟨Z2650,(R Z7842 u64 64),Z2650,Z2650⟩,Z3589⟩,⟨⟨Z1124,(R (R Z5872 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u103 Z2025 103),(R Z6861 u68 68),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u103 Z2819 103),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5117 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1401,(R (R Z6232 u64 64) u74 74),Z1401,Z1401⟩,⟨(R u109 Z2313 109),(R Z7353 u75 75),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3041⟩,⟨⟨(R u80 Z381 80),Z5296,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1590 93),(R Z6510 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R Z7680 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3339⟩,⟨⟨Z969,Z5592,Z969,Z969⟩,⟨(R Z1867 u68 68),(R Z6734 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2673,Z3641⟩,⟨⟨(R Z1169 u24 24),(R Z5992 u68 68),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2057 103),(R Z6958 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2871,(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5142 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1431,(R Z6354 u24 24),Z1431,Z1431⟩,⟨(R u45 Z2330 45),Z7493,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨Z531,(R (R Z5351 u63 63) u127 127),Z531,Z531⟩,⟨Z1730,Z6564,Z1730,Z1730⟩,⟨Z2575,(R Z7740 u64 64),Z2575,Z2575⟩,Z3418⟩,⟨⟨Z997,Z5666,Z997,Z997⟩,⟨Z1950,(R (R Z6805 u64 64) u68 68),Z1950,Z1950⟩,Z2746,Z3758⟩,⟨⟨Z1200,(R Z6036 u74 74),Z1200,Z1200⟩,⟨(R Z2133 u97 97),(R Z7054 u75 75),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2887,Z4827⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5069 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1254,(R Z6106 u75 75),Z1254,Z1254⟩,⟨(R u108 Z2223 108),(R Z7151 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z2965⟩,⟨⟨Z302,(R (R Z5179 u14 14) u78 78),Z302,Z302⟩,⟨(R u93 Z1495 93),Z6436,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7565 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3195⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5387,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u103 Z1796 103),Z6654,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),(R Z7790 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3506⟩,⟨⟨(R u93 Z1070 93),Z5750,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2008 103),(R Z6842 u68 68),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2779,Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5091 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z6184 u74 74),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z7323 u75 75),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z2993⟩,⟨⟨(R u103 Z345 103),Z5206,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1533 93),(R Z6476 u24 24),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R (R Z7642 u24 24) u64 64) u92 92),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R Z3314 u127 127)⟩,⟨⟨(R Z930 u81 81),(R (R Z5453 u63 63) u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1837,Z6692,Z1837,Z1837⟩,⟨Z2654,(R Z7852 u64 64),Z2654,Z2654⟩,Z3613⟩,⟨⟨Z1134,(R Z5958 u68 68),Z1134,Z1134⟩,⟨(R u103 Z2029 103),(R (R Z6873 u64 64) u68 68),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2832 103),Z3876⟩⟩,⟨⟨⟨Z160,(R (R Z5124 u14 14) u78 78),Z160,Z160⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z6252 u75 75) u92 92),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2317 109),(R Z7364 u75 75),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3048 u127 127)⟩,⟨⟨Z389,Z5313,Z389,Z389⟩,⟨Z1606,(R Z6520 u92 92),Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z7706 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3355⟩,⟨⟨Z979,Z5605,Z979,Z979⟩,⟨(R u109 Z1905 109),(R (R Z6766 u68 68) u75 75),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2678,Z3647⟩,⟨⟨Z1180,(R Z6006 u68 68),Z1180,Z1180⟩,⟨(R u103 Z2062 103),(R Z6974 u24 24),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2875,(R (R Z4765 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R (R (R Z5147 u14 14) u63 63) u78 78) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1438 u12 12),Z6378,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2337 45),(R Z7504 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3083⟩,⟨⟨(R Z536 u12 12),Z5357,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1750,Z6578,Z1750,Z1750⟩,⟨(R u49 Z2579 49),Z7746,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3427⟩,⟨⟨Z1004,Z5677,Z1004,Z1004⟩,⟨Z1962,(R Z6812 u68 68),Z1962,Z1962⟩,Z2754,Z3762⟩,⟨⟨Z1231,(R Z6056 u24 24),Z1231,Z1231⟩,⟨(R u108 Z2164 108),(R Z7058 u75 75),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z2891,(R (R Z4848 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5073 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1287 93),(R Z6122 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2270 108),(R Z7207 u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z2978⟩,⟨⟨(R Z322 u39 39),(R (R (R (R Z5186 u14 14) u63 63) u78 78) u127 127),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1499 93),(R (R Z6450 u24 24) u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7572 u24 24),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3206⟩,⟨⟨Z894,Z5400,Z894,Z894⟩,⟨(R u103 Z1810 103),Z6664,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2640,(R Z7807 u64 64),Z2640,Z2640⟩,Z3536⟩,⟨⟨(R u93 Z1083 93),Z5784,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2013 103),(R Z6848 u68 68),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2783,Z3849⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5098 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1358 u74 74),(R Z6200 u74 74),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2297 45),(R (R Z7333 u24 24) u75 75),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2998⟩,⟨⟨Z354,Z5240,Z354,Z354⟩,⟨(R u29 Z1555 29),(R Z6484 u24 24),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z7652 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3319⟩,⟨⟨(R Z934 u81 81),Z5512,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1847,(R Z6706 u64 64),Z1847,Z1847⟩,Z2662,Z3618⟩,⟨⟨Z1142,(R Z5974 u68 68),Z1142,Z1142⟩,⟨Z2043,(R (R Z6883 u64 64) u68 68),Z2043,Z2043⟩,Z2843,(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5129 u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1414,(R Z6274 u75 75),Z1414,Z1414⟩,⟨(R u109 Z2321 109),(R (R Z7369 u64 64) u75 75),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3052⟩,⟨⟨(R Z402 u68 68),(R (R Z5326 u63 63) u127 127),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6532 u64 64) u92 92),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7725 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3375⟩,⟨⟨(R Z984 u81 81),Z5614,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1924,(R (R Z6771 u68 68) u75 75),Z1924,Z1924⟩,(R u113 Z2708 113),Z3672⟩,⟨⟨Z1190,(R Z6016 u68 68),Z1190,Z1190⟩,⟨Z2070,(R Z6984 u92 92),Z2070,Z2070⟩,Z2879,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨Z283,(R (R Z5155 u14 14) u78 78),Z283,Z283⟩,⟨(R u29 Z1483 29),(R Z6400 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),(R (R Z7521 u64 64) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5362 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1756,Z6588,Z1756,Z1756⟩,⟨(R u49 Z2589 49),Z7761,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3463⟩,⟨⟨Z1016,Z5702,Z1016,Z1016⟩,⟨Z1966,(R (R Z6820 u24 24) u68 68),Z1966,Z1966⟩,Z2764,Z3767⟩,⟨⟨Z1236,Z6068,Z1236,Z1236⟩,⟨(R u108 Z2174 108),(R Z7063 u75 75),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u113 Z2921 113),Z4873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26613 ok26613)
