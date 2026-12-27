import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s20919 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885450816) (lf 57349) (lf 57349)) (node (lf 61027123585063) (lf 7822338307344378200092) (lf 61027123585063) (lf 61027123585063)) (node (lf 12544308438262711230484) (lf 738668409583337486) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 139104933028083)) (node (node (lf 42334217707533) (lf 1008905283517022260) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796967) (lf 7822338327135587500096) (lf 31339772796967) (lf 31339772796967)) (lf 104576584825608356753915930) (lf 1007731)) (node (node (lf 117108525670547) (lf 9298059812248247402512) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980123837) (lf 1130533258238197772) (lf 16980123837) (lf 16980123837)) (lf 1925351) (lf 3375389)) (node (node (lf 1008911880251736208) (lf 123157382692916) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15638012103) (lf 1098979474550980664) (lf 15638012103) (lf 15638012103)) (lf 15772246187) (lf 3539287))) (node (node (node (lf 872488965) (lf 1335422) (lf 872488965) (lf 872488965)) (node (lf 12953444525) (lf 1116979577463177246) (lf 12953444525) (lf 12953444525)) (node (lf 65426915254295) (lf 7305658333195195957270) (lf 65426915254295) (lf 65426915254295)) (lf 9298262528114529304756)) (node (node (lf 7527046286980976582788) (lf 1117002666804314179) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1515577) (lf 8855355999663247949896) (lf 1515577) (lf 1515577)) (lf 1810525) (lf 8523849841)) (node (node (lf 100615985488007) (lf 117658213859356) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341871) (lf 1130494775867523092) (lf 8523341871) (lf 8523341871)) (lf 16443613413) (lf 3309863)) (node (node (lf 125906229502117) (lf 116561118134336) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124504285802504266) (lf 138004682096720) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 132507057823917) (lf 3228009))) (node (node (node (lf 4764803079) (lf 1134992876326379548) (lf 4764803079) (lf 4764803079)) (node (lf 1974417) (lf 1135001672554086444) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571270) (lf 891813886658396216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1117028513516142806)) (node (node (lf 9346855575561) (lf 1135043453861691459) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622837) (lf 1117015861346893920) (lf 16711622837) (lf 16711622837)) (lf 16980353237) (lf 8121098305)) (node (node (lf 33537050976269) (lf 138549069316126) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369609417) (lf 828747553654112278) (lf 15369609417) (lf 15369609417)) (lf 16040927463) (lf 3391803)) (node (node (lf 1351817) (lf 123158993305676) (lf 1351817) (lf 1351817)) (node (lf 14966907023) (lf 1071986464089030764) (lf 14966907023) (lf 14966907023)) (lf 16175194347) (lf 3391869))) (node (node (node (lf 9740205138888510980100) (lf 86869874860062) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864341) (lf 8855446060660679245876) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441764553) (lf 9076843038133824847960) (lf 119311441764553) (lf 119311441764553)) (lf 8121032761)) (node (node (lf 82814444134824463330082835) (lf 136349106503696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466523) (lf 1130522262853320712) (lf 1466523) (lf 1466523)) (lf 1826975) (lf 3293449)) (node (node (lf 12819095703) (lf 105564793733166) (lf 12819095703) (lf 12819095703)) (node (lf 13490512007) (lf 91269867634726) (lf 13490512007) (lf 13490512007)) (lf 13282196226605860028488) (lf 3457353)) (node (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 1107960283043332104) (lf 53331750363153) (lf 53331750363153)) (lf 16175194345) (lf 1116971880478695440)))) (node (node (node (node (lf 1106053) (lf 14227767363) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852366) (lf 8265096193911231774748) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134705007239381) (lf 891790796914212878) (lf 134705007239381) (lf 134705007239381)) (lf 139104664576181)) (node (node (lf 81000834017446539126980612) (lf 900825483422752832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633258023) (lf 8855401031261475225664) (lf 65424633258023) (lf 65424633258023)) (lf 2056413) (lf 2072701)) (node (node (lf 954848892909928580) (lf 9150666003643397701648) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 1130494775464869902) (lf 12684992669) (lf 12684992669)) (lf 1925283) (lf 3490077)) (node (node (lf 319523) (lf 12080627764) (lf 319523) (lf 319523)) (node (lf 15638143177) (lf 108862053679174) (lf 15638143177) (lf 15638143177)) (lf 68727060930637) (lf 3440987))) (node (node (node (lf 9463472261) (lf 774708756574732316) (lf 9463472261) (lf 9463472261)) (node (lf 1433745) (lf 8855301941074556616748) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215151126) (lf 1044917583902015510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 66528440148023)) (node (node (lf 25840603766799) (lf 1080976071694614604) (lf 25840603766799) (lf 25840603766799)) (node (lf 66524816023605) (lf 1135017065716875336) (lf 66524816023605) (lf 66524816023605)) (lf 6510321693) (lf 8523817057)) (node (node (lf 963857191810515078) (lf 138548935098396) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575583) (lf 137998642053140) (lf 12953575583) (lf 12953575583)) (lf 16443547813) (lf 3457325)) (node (node (lf 10846928735012479320070) (lf 136352327729216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124504285601153036) (lf 1130531064315183192) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104127590605) (lf 3195245))) (node (node (node (lf 4765048839) (lf 783715955963707422) (lf 4765048839) (lf 4765048839)) (node (lf 3691421747) (lf 8264961095818015064110) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 9076861034940148318264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929)) (node (node (lf 1225023080250851340) (lf 85771570872336) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 516147) (lf 1135039055949430896) (lf 516147) (lf 516147)) (lf 16980353181) (lf 3195139)) (node (node (lf 10478164998020038606860) (lf 100067101294636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14295867525) (lf 1130533258909286422) (lf 14295867525) (lf 14295867525)) (lf 16040911047) (lf 3522875)) (node (node (lf 1515657) (lf 13691240524) (lf 1515657) (lf 1515657)) (node (lf 122059348295822) (lf 1108015258624950299) (lf 122059348295822) (lf 122059348295822)) (lf 16040943791) (lf 3359103))) (node (node (node (lf 13490004103) (lf 1008900885470511148) (lf 13490004103) (lf 13490004103)) (node (lf 99517816152213) (lf 8855301946572114755638) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043081) (lf 9076897092324469669996) (lf 136903762043081) (lf 136903762043081)) (lf 136905775456473)) (node (node (lf 12013723795) (lf 702640715162943504) (lf 12013723795) (lf 12013723795)) (node (lf 2056347) (lf 1130534357481406472) (lf 2056347) (lf 2056347)) (lf 15101321433) (lf 3211535)) (node (node (lf 12953313437) (lf 117659421818926) (lf 12953313437) (lf 12953313437)) (node (lf 1646665) (lf 1062940781927301158) (lf 1646665) (lf 1646665)) (lf 16712016101) (lf 3457357)) (node (node (lf 11068316684945203691532) (lf 136355548954736) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 9076861008551869251592) (lf 1728595) (lf 1728595)) (lf 111830139851395719213236274) (lf 10469531676)))) (node (node (node (node (lf 1138823) (lf 15033172035) (lf 1138823) (lf 1138823)) (node (lf 16040452263) (lf 8264952079822667284510) (lf 16040452263) (lf 16040452263)) (node (lf 16443482325) (lf 1071934784022380558) (lf 16443482325) (lf 16443482325)) (lf 136905641205941)) (node (node (lf 112711552868493) (lf 963875879145463872) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642742935) (lf 9298167925027583557696) (lf 105015642742935) (lf 105015642742935)) (lf 2056415) (lf 1139548161054703836)) (node (node (lf 954862087519248516) (lf 94568469331996) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362592311) (lf 137998239399950) (lf 4362592311) (lf 4362592311)) (lf 7315726437) (lf 3440927)) (node (node (lf 1466531) (lf 116560447045686) (lf 1466531) (lf 1466531)) (node (lf 1679563) (lf 1062958374113345606) (lf 1679563) (lf 1679563)) (lf 110016824881924623630630988) (lf 3375457))) (node (node (node (lf 1155205) (lf 900805692213452828) (lf 1155205) (lf 1155205)) (node (lf 16174669969) (lf 9150548925446248644652) (lf 16174669969) (lf 16174669969)) (node (lf 122610110881991) (lf 9076861016248450646038) (lf 122610110881991) (lf 122610110881991)) (lf 113039213253971786519593014)) (node (node (lf 9961448981879698046982) (lf 112161125810252) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106115288719541) (lf 963882478899740748) (lf 106115288719541) (lf 106115288719541)) (lf 8389369933) (lf 8523620417)) (node (node (lf 1269787) (lf 98966650126366) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1062934734143586324) (lf 1581121) (lf 1581121)) (lf 7986815079) (lf 3457327)) (node (node (lf 12282290311) (lf 116561655005256) (lf 12282290311) (lf 12282290311)) (node (lf 15906611405) (lf 1130537661385048152) (lf 15906611405) (lf 15906611405)) (lf 8855504637150434525356) (lf 3482023))) (node (node (node (lf 10134610055) (lf 918821190502998046) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 7896161322331974303790) (lf 16308936883) (lf 16308936883)) (node (lf 66526426882133) (lf 9003056051943247773766) (lf 66526426882133) (lf 66526426882133)) (lf 8121147481)) (node (node (lf 9731956873) (lf 98965710602256) (lf 9731956873) (lf 9731956873)) (node (lf 1548467) (lf 698136016694919176) (lf 1548467) (lf 1548467)) (lf 8523604055) (lf 3449251)) (node (node (lf 14832345237) (lf 116559775957036) (lf 14832345237) (lf 14832345237)) (node (lf 125358017413252) (lf 747687708499165220) (lf 125358017413252) (lf 125358017413252)) (lf 15503777959) (lf 3473729)) (node (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (node (lf 1071978770662473870) (lf 1130537662861443182) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 62129856946281) (lf 9664225296))) (node (node (node (lf 9597722763) (lf 94568939765804) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 8855446061760190873654) (lf 134702322458773) (lf 134702322458773)) (lf 136904298930377) (lf 136904835801273)) (node (node (lf 1220629) (lf 7084360451406527102992) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 698136016963354636) (lf 4362575901) (lf 4362575901)) (lf 942181) (lf 3457297)) (node (node (lf 15101075615) (lf 138550143057966) (lf 15101075615) (lf 15101075615)) (node (lf 48933166964745) (lf 1130538757541249062) (lf 48933166964745) (lf 48933166964745)) (lf 9150666052579048063176) (lf 3375445)) (node (node (lf 11068532865973856010252) (lf 16644030584) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16309215443) (lf 9002677717688710758412) (lf 16309215443) (lf 16309215443)) (lf 9224480056519836713138) (lf 11543273516)))) (node (node (node (node (lf 1335435) (lf 16644333688) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 1008893186406088734) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 675621313334919188) (lf 1761367) (lf 1761367)) (lf 139104664330421)) (node (node (lf 6346382602072256233604) (lf 1116998268757762112) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651925142) (lf 1080969472141819968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1728667) (lf 9335178535360133824700)) (node (node (lf 10256632915856606773254) (lf 105563585773596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309039) (lf 698140415546802196) (lf 4228309039) (lf 4228309039)) (lf 15906709733) (lf 3195173)) (node (node (lf 10773348923200854310916) (lf 138550679928886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663115) (lf 1130538759688732742) (lf 1663115) (lf 1663115)) (lf 139104127639757) (lf 3195235))) (node (node (node (lf 1105927) (lf 1080953531236483100) (lf 1105927) (lf 1105927)) (node (lf 16174817453) (lf 9150666019036560490540) (lf 16174817453) (lf 16174817453)) (node (lf 135804250415255) (lf 972868784883367974) (lf 135804250415255) (lf 135804250415255)) (lf 136905775440087)) (node (node (lf 10671480967) (lf 123156242088032) (lf 10671480967) (lf 10671480967)) (node (lf 136902151184567) (lf 1135024762298269782) (lf 136902151184567) (lf 136902151184567)) (lf 15101305037) (lf 8389533793)) (node (node (lf 1302683) (lf 117658348077086) (lf 1302683) (lf 1302683)) (node (lf 1581241) (lf 1130537656821645332) (lf 1581241) (lf 1581241)) (lf 7449927719) (lf 3178809)) (node (node (lf 1515687) (lf 136352864600136) (lf 1515687) (lf 1515687)) (node (lf 16040681671) (lf 1130534363923857512) (lf 16040681671) (lf 16040681671)) (lf 1957999) (lf 3277175))) (node (node (node (lf 13356032135) (lf 1116982328389730334) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 1008901982499110958) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769429) (lf 1108004263508508752) (lf 66526963769429) (lf 66526963769429)) (lf 66528440164409)) (node (node (lf 1187977) (lf 112159850332176) (lf 1187977) (lf 1187977)) (node (lf 1564851) (lf 1130504670667014152) (lf 1564851) (lf 1564851)) (lf 1843423) (lf 3178761)) (node (node (lf 1302559) (lf 136350985551916) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 1130537657895387172) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13282196226605860044900) (lf 3162439)) (node (node (lf 11611234443) (lf 131955757547606) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192781) (lf 7305586267904576503816) (lf 62128917192781) (lf 62128917192781)) (lf 7584161873) (lf 954842291477438480))) (node (node (node (lf 1155085) (lf 1135002774548742190) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 1116992771602710582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 761931) (lf 1121531562716496056)) (node (node (lf 46732801122309) (lf 9150449830861283524624) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094009373) (lf 1130512367516958732) (lf 4094009373) (lf 4094009373)) (lf 1892581) (lf 3195157)) (node (node (lf 15101075601) (lf 109963242962996) (lf 15101075601) (lf 15101075601)) (node (lf 57729796874249) (lf 1130531062167699512) (lf 57729796874249) (lf 57729796874249)) (lf 15906726091) (lf 3539285)) (node (node (lf 1433647) (lf 7895990175650529263644) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711230546) (lf 9076861010750892507148) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 68727597867061) (lf 12215148598))))) (node (node (node (node (node (lf 90117) (lf 13422362691) (lf 90117) (lf 90117)) (node (lf 61026049777679) (lf 7896125283639350624284) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564368595) (lf 6789149494732342476814) (lf 14564368595) (lf 14564368595)) (lf 136905641320661)) (node (node (lf 42334217805837) (lf 1116991674574110772) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 8855355995265201438784) (lf 31339772698647) (lf 31339772698647)) (lf 1827037) (lf 2072827)) (node (node (lf 117108525670533) (lf 8855355968876922372112) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058221) (lf 1130534357749841932) (lf 12685058221) (lf 12685058221)) (lf 1990887) (lf 3391773)) (node (node (lf 123158188507280) (lf 131953475846196) (lf 123158188507280) (lf 123158188507280)) (node (lf 13490512009) (lf 1130537659237564472) (lf 13490512009) (lf 13490512009)) (lf 9224444023324234301610) (lf 3277145))) (node (node (node (lf 1409359877) (lf 1032259) (lf 1409359877) (lf 1409359877)) (node (lf 11745468561) (lf 1134993975972691998) (lf 11745468561) (lf 11745468561)) (node (lf 65426780905495) (lf 747680006884605974) (lf 65426780905495) (lf 65426780905495)) (lf 9298276040562678857908)) (node (node (lf 1171471) (lf 1135017065582231619) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 1080973870188331080) (lf 35737953558581) (lf 35737953558581)) (lf 6510321749) (lf 8523849825)) (node (node (lf 118208171532423) (lf 123155772080156) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341855) (lf 828747553519894548) (lf 8523341855) (lf 8523341855)) (lf 1941733) (lf 3326247)) (node (node (lf 8412526040113556504708) (lf 117660629778496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249052440094493458444) (lf 138005084799056) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 139104396091597) (lf 3260777))) (node (node (node (lf 4764852231) (lf 89620667678748) (lf 4764852231) (lf 4764852231)) (node (lf 16174817425) (lf 8264952088618760306734) (lf 16174817425) (lf 16174817425)) (node (lf 8191327264458147414166) (lf 972878680488017976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1117028513516011702)) (node (node (lf 44531361898509) (lf 136350381621368) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711688377) (lf 1135030259856408672) (lf 16711688377) (lf 16711688377)) (lf 14832803997) (lf 8120967233)) (node (node (lf 10478020865789331144716) (lf 10604232734) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13758963845) (lf 1130504671606538262) (lf 13758963845) (lf 13758963845)) (lf 16577798375) (lf 3440955)) (node (node (lf 1908901) (lf 131955086458956) (lf 1908901) (lf 1908901)) (node (lf 16040648847) (lf 1130534364192292972) (lf 16040648847) (lf 16040648847)) (lf 16175194343) (lf 3416479))) (node (node (node (lf 1188989884648439812) (lf 810742501865848876) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987297813) (lf 1008905281033994292) (lf 64324987297813) (lf 64324987297813)) (node (lf 136903762043093) (lf 9076861052532334362712) (lf 136903762043093) (lf 136903762043093)) (lf 66527500640313)) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 1130531058946473992) (lf 2056371) (lf 2056371)) (lf 1843297) (lf 3326217)) (node (node (lf 12819095695) (lf 109962840309806) (lf 12819095695) (lf 12819095695)) (node (lf 15503909063) (lf 137999850012710) (lf 15503909063) (lf 15503909063)) (lf 136905372803303) (lf 3375437)) (node (node (lf 24741897609229) (lf 136354475212896) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 9076770936559321677832) (lf 62127843385361) (lf 62127843385361)) (lf 16175177961) (lf 1134996725959720976)))) (node (node (node (node (lf 1138821) (lf 14362632278) (lf 1138821) (lf 1138821)) (node (lf 11745452199) (lf 9150548916650155622428) (lf 11745452199) (lf 11745452199)) (node (lf 16443449557) (lf 972855590743834638) (lf 16443449557) (lf 16443449557)) (lf 139104933028069)) (node (node (lf 112710479093899) (lf 918839888039215168) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 963875881829974080) (lf 65424633159703) (lf 65424633159703)) (lf 1810587) (lf 8389566573)) (node (node (lf 954862087519248530) (lf 1080943083862753296) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091053) (lf 1130504671069667342) (lf 16980091053) (lf 16980091053)) (lf 1990819) (lf 3522845)) (node (node (lf 1351843) (lf 105565330604086) (lf 1351843) (lf 1351843)) (node (lf 14564270217) (lf 138001997496390) (lf 14564270217) (lf 14564270217)) (lf 68727060930605) (lf 3473755))) (node (node (node (lf 10000343173) (lf 783715955829489692) (lf 10000343173) (lf 10000343173)) (node (lf 1974447) (lf 864785694911365164) (lf 1974447) (lf 1974447)) (node (lf 103367511432038389123694614) (lf 1062931982679932950) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 69826975260759)) (node (node (lf 25840603750411) (lf 1117004868713644108) (lf 25840603750411) (lf 25840603750411)) (node (lf 1405189058262908980) (lf 8265096220299510841420) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 6241820749) (lf 8523817025)) (node (node (lf 963870385950048390) (lf 10470015004) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 1130522263658627092) (lf 12819292335) (lf 12819292335)) (lf 1876133) (lf 3506477)) (node (node (lf 10847144907794593103878) (lf 138551351017536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124504285802504204) (lf 1062968269717995608) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 139104127590573) (lf 3162479))) (node (node (node (lf 9597689991) (lf 864780749256523806) (lf 9597689991) (lf 9597689991)) (node (lf 3691405331) (lf 819750798149206062) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 1044943972181082182) (lf 1777753) (lf 1777753)) (lf 66528440393833)) (node (node (lf 1225023080250834952) (lf 86871082516496) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 417835) (lf 1135043453995942008) (lf 417835) (lf 417835)) (lf 6510338135) (lf 3219847)) (node (node (lf 85837127663780156267462668) (lf 105564659515436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369609349) (lf 1130534358420930582) (lf 15369609349) (lf 15369609349)) (lf 16040911015) (lf 3350935)) (node (node (lf 1908921) (lf 117661971955796) (lf 1908921) (lf 1908921)) (node (lf 130855441318030) (lf 1108015261108060268) (lf 130855441318030) (lf 130855441318030)) (lf 16040911023) (lf 3383707))) (node (node (node (lf 13490004101) (lf 1080958479508570156) (lf 13490004101) (lf 13490004101)) (node (lf 101716973625493) (lf 9150449851752004452406) (lf 101716973625493) (lf 101716973625493)) (lf 123709622493385) (lf 136905775325369)) (node (node (lf 14161207443) (lf 7379472327789397770256) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 1130537656016338952) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15101305049) (lf 3244303)) (node (node (lf 15100797085) (lf 123156980039726) (lf 15100797085) (lf 15100797085)) (node (lf 57729796874311) (lf 1130533259983028262) (lf 57729796874311) (lf 57729796874311)) (lf 136905372803273) (lf 3490125)) (node (node (lf 11068532865973856059428) (lf 138554572243056) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839167571) (lf 6789068428839538032652) (lf 5839167571) (lf 5839167571)) (lf 16577896691) (lf 10940039198)))) (node (node (node (node (lf 1204359) (lf 16107044899) (lf 1204359) (lf 1204359)) (node (lf 12819226767) (lf 8265060166213724373022) (lf 12819226767) (lf 12819226767)) (node (lf 14832803989) (lf 1098956382189256718) (lf 14832803989) (lf 14832803989)) (lf 136905641074869)) (node (node (lf 112710479093893) (lf 1008911880586788928) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968320663) (lf 1008911878103760960) (lf 135801968320663) (lf 135801968320663)) (lf 1826971) (lf 1139548161054703804)) (node (node (lf 1237015) (lf 95667980976156) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 1130531059349127182) (lf 4362592303) (lf 4362592303)) (lf 7852597349) (lf 3473695)) (node (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 1130533262130511942) (lf 15772262603) (lf 15772262603)) (lf 139104396091627) (lf 3408225))) (node (node (node (lf 11074183301) (lf 918823944650850332) (lf 11074183301) (lf 11074183301)) (node (lf 1581229) (lf 963864886713696300) (lf 1581229) (lf 1581229)) (node (lf 122610110881943) (lf 891802891542118436) (lf 122610110881943) (lf 122610110881943)) (lf 113038991888536552793096246)) (node (node (lf 10671497359) (lf 117656200593475) (lf 10671497359) (lf 10671497359)) (node (lf 12416639157) (lf 1008918475173527628) (lf 12416639157) (lf 12416639157)) (lf 6241755165) (lf 8389599345)) (node (node (lf 237595) (lf 105563719991326) (lf 237595) (lf 237595)) (node (lf 1441187619047702584) (lf 1130533258775068692) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274567) (lf 3506479)) (node (node (lf 15503646887) (lf 117661166649416) (lf 15503646887) (lf 15503646887)) (node (lf 14832738445) (lf 1130538760896692312) (lf 14832738445) (lf 14832738445)) (lf 9298240007368015970476) (lf 3424627))) (node (node (node (lf 11208351879) (lf 954849988058832926) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 8265096203806836424750) (lf 16308953267) (lf 16308953267)) (node (lf 66526963769431) (lf 9076843028238220197958) (lf 66526963769431) (lf 66526963769431)) (lf 8121147449)) (node (node (lf 1187983) (lf 100065222246416) (lf 1187983) (lf 1187983)) (node (lf 1548459) (lf 1130484879457419272) (lf 1548459) (lf 1548459)) (lf 6376054815) (lf 3482023)) (node (node (lf 12684861581) (lf 117659287601196) (lf 12684861581) (lf 12684861581)) (node (lf 125358554284164) (lf 828752501791981604) (lf 125358554284164) (lf 125358554284164)) (lf 9076870068535266164902) (lf 3506497)) (node (node (lf 3154485291) (lf 138552693194836) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395977) (lf 1130538762373087342) (lf 53331750395977) (lf 53331750395977)) (lf 7584211049) (lf 702640711203520528))) (node (node (node (lf 11476770955) (lf 864786796906020910) (lf 11476770955) (lf 11476770955)) (node (lf 6936804533563976614036) (lf 1008906380545622070) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1008925627905638600) (lf 1121531563521933528)) (node (node (lf 46731190509587) (lf 7379562399781945344016) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 1130484879725854732) (lf 4094074925) (lf 4094074925)) (lf 827459) (lf 3490065)) (node (node (lf 12953297041) (lf 11677974574) (lf 12953297041) (lf 12953297041)) (node (lf 57729259986953) (lf 1130512370469748792) (lf 57729259986953) (lf 57729259986953)) (lf 1925227) (lf 3391829)) (node (node (lf 11611185293) (lf 16912466044) (lf 11611185293) (lf 11611185293)) (node (lf 14430134419) (lf 8707691942095406694412) (lf 14430134419) (lf 14430134419)) (lf 2007157) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 16643981379) (lf 1335443) (lf 1335443)) (node (lf 131404458745999) (lf 9150666011339979096094) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106587207) (lf 891794095449096212) (lf 48934106587207) (lf 48934106587207)) (lf 9298276040563618513108)) (node (node (lf 7526974222789667537028) (lf 1135012670153392192) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076626847213796245654) (lf 9298276011418640646208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056395) (lf 8523800687)) (node (node (lf 10256777044238822162438) (lf 109961632350236) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309023) (lf 1130485979774369812) (lf 4228309023) (lf 4228309023)) (lf 16443580645) (lf 3162407)) (node (node (lf 10773348927598900822020) (lf 12214845494) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1679437) (lf 138004279394384) (lf 1679437) (lf 1679437)) (lf 139104127639725) (lf 3309923))) (node (node (node (lf 1006706695) (lf 1116982328255512604) (lf 1006706695) (lf 1006706695)) (node (lf 16174653585) (lf 1080958477025542188) (lf 16174653585) (lf 16174653585)) (node (lf 118211661586583) (lf 1071947978161913894) (lf 118211661586583) (lf 118211661586583)) (lf 136905775440055)) (node (node (lf 11745353871) (lf 1135039058432458864) (lf 11745353871) (lf 11745353871)) (node (lf 16711622839) (lf 9150666047623862812768) (lf 16711622839) (lf 16711622839)) (lf 16980386013) (lf 8389533761)) (node (node (lf 1269907) (lf 123155906297886) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 1130538756333289492) (lf 581699) (lf 581699)) (lf 7986798663) (lf 3211577)) (node (node (lf 1368201) (lf 138551887888456) (lf 1368201) (lf 1368201)) (node (lf 13624729743) (lf 1130537662458789992) (lf 13624729743) (lf 13624729743)) (lf 69826572574823) (lf 3449251))) (node (node (node (lf 1122313) (lf 1116979577060089886) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 7896026217641687826484) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210438565960) (lf 1099005860212703312) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 66528306077785)) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (node (lf 1564843) (lf 1130512367248523272) (lf 1564843) (lf 1564843)) (lf 15101321375) (lf 3211529)) (node (node (lf 10551960982613777399830) (lf 138550008840236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 98531217821732469624815622) (lf 828753601303609382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13282160193960349040712) (lf 3227975)) (node (node (lf 15772000427) (lf 136353804124246) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395921) (lf 7305658325498614562824) (lf 53331750395921) (lf 53331750395921)) (lf 13577312605488510992464) (lf 963849490866397200))) (node (node (node (lf 24740152582149) (lf 95668451393582) (lf 24740152582149) (lf 24740152582149)) (node (lf 9002857884217955877012) (lf 8855337980866691924032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1007709) (lf 1121530463204868280)) (node (node (lf 10182836931262867980292) (lf 864770301748576272) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8389107757) (lf 85221547048972) (lf 8389107757) (lf 8389107757)) (lf 1925349) (lf 3277077)) (node (node (lf 105563720745104) (lf 112162266251316) (lf 105563720745104) (lf 105563720745104)) (node (lf 57730333745161) (lf 1062950677531951160) (lf 57730333745161) (lf 57730333745161)) (lf 15906726059) (lf 3408215)) (node (node (lf 25841409253391) (lf 783712105525526556) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544200349672429731860) (lf 666610815545278478) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 66528305913909) (lf 12214362166))))) (node (node (node (node (node (lf 286727) (lf 13690830915) (lf 286727) (lf 286727)) (node (lf 11142112669538808283150) (lf 918820094346887196) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134704738771155) (lf 747675608838094862) (lf 134704738771155) (lf 134704738771155)) (lf 136905641320629)) (node (node (lf 80999653353768227677749252) (lf 1116992774085738550) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65424767508519) (lf 9298077853035035983936) (lf 65424767508519) (lf 65424767508519)) (lf 1810643) (lf 2056435)) (node (node (lf 117110136348821) (lf 9150593946049359642640) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 1130537656284774412) (lf 12685058205) (lf 12685058205)) (lf 1892515) (lf 3440925)) (node (node (lf 123158188490896) (lf 136351522422836) (lf 123158188490896) (lf 123158188490896)) (node (lf 128107668906183) (lf 1107986673805738040) (lf 128107668906183) (lf 128107668906183)) (lf 1941613) (lf 3359067))) (node (node (node (lf 2483101701) (lf 734173611149213724) (lf 2483101701) (lf 2483101701)) (node (lf 16174669997) (lf 8264925065921484406828) (lf 16174669997) (lf 16174669997)) (node (lf 103367511432038939215151174) (lf 828744800177422358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2023543)) (node (node (lf 17043571204107) (lf 109959619084355) (lf 17043571204107) (lf 17043571204107)) (node (lf 66524279136309) (lf 9298276015816687157320) (lf 66524279136309) (lf 66524279136309)) (lf 6510321741) (lf 8523849793)) (node (node (lf 118209782210711) (lf 131951865233436) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575607) (lf 1130504671472320532) (lf 12953575607) (lf 12953575607)) (lf 15906676901) (lf 3375405)) (node (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386380) (lf 135250333057104) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 139104396091565) (lf 3309929))) (node (node (node (lf 2617434119) (lf 85770363232284) (lf 2617434119) (lf 2617434119)) (node (lf 1080969475363537040) (lf 810743598894448686) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 9076770979996205891734) (lf 1044936275599687736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1117028512710705334)) (node (node (lf 44531361898505) (lf 138549404876924) (lf 44531361898505) (lf 44531361898505)) (node (lf 1116998273120780468) (lf 9298276037806919712880) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 16980353229) (lf 7584096321)) (node (node (lf 10478164980977407000588) (lf 95669054717996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15369674953) (lf 1130512368188047382) (lf 15369674953) (lf 15369674953)) (lf 15638257863) (lf 3473723)) (node (node (lf 15637880997) (lf 136353133035596) (lf 15637880997) (lf 15637880997)) (node (lf 16040845455) (lf 1099008061853302892) (lf 16040845455) (lf 16040845455)) (lf 132507192058031) (lf 3473789))) (node (node (node (lf 1188989885118226438) (lf 864785697394393132) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 93089501971846011145191444) (lf 9150666023434607001652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709622509769) (lf 9076861061328427384936) (lf 123709622509769) (lf 123709622509769)) (lf 136905775554793)) (node (node (lf 12013707411) (lf 9664708624) (lf 12013707411) (lf 12013707411)) (node (lf 1400987) (lf 1062934733338279944) (lf 1400987) (lf 1400987)) (lf 6510288977) (lf 3195149)) (node (node (lf 8191210140077751713934) (lf 112161863598126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14430036103) (lf 1130522264866586662) (lf 14430036103) (lf 14430036103)) (lf 16712016103) (lf 3391821)) (node (node (lf 33538124849165) (lf 138553498501216) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192721) (lf 9003056017858387312648) (lf 62128917192721) (lf 62128917192721)) (lf 132507124990184) (lf 89619862372368)))) (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (node (lf 11745452175) (lf 963856090620674076) (lf 11745452175) (lf 11745452175)) (node (lf 14564368533) (lf 1044913185855504398) (lf 14564368533) (lf 14564368533)) (lf 139104933028053)) (node (node (lf 112711552835723) (lf 954868685058244672) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107859607) (lf 8855446067257749012544) (lf 101717107859607) (lf 101717107859607)) (lf 1827027) (lf 114852565098911132447113276)) (node (node (lf 954862087049461892) (lf 1116971880881782800) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091037) (lf 1130512367651176462) (lf 16980091037) (lf 16980091037)) (lf 1089999768121016482) (lf 3359007)) (node (node (lf 1368227) (lf 109963377180726) (lf 1368227) (lf 1368227)) (node (lf 1044953874296258696) (lf 1130522267014070342) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 62129722466349) (lf 3539291))) (node (node (node (lf 1122437) (lf 810737553593761820) (lf 1122437) (lf 1122437)) (node (lf 12953444497) (lf 7896125292435443646508) (lf 12953444497) (lf 12953444497)) (node (lf 119311441748167) (lf 1071939182068891670) (lf 119311441748167) (lf 119311441748167)) (lf 69826975162455)) (node (node (lf 9961376916589078724614) (lf 1117004865827602499) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1405189058732695606) (lf 954875279644983372) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 8389369941) (lf 8523751521)) (node (node (lf 963870386419851398) (lf 94568603549726) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292319) (lf 1044920335634071572) (lf 12819292319) (lf 12819292319)) (lf 1892455) (lf 3522861)) (node (node (lf 10847144912192639614982) (lf 12885934144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906480331) (lf 1130533263338471512) (lf 15906480331) (lf 15906480331)) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 10134560903) (lf 864777994370547742) (lf 10134560903) (lf 10134560903)) (node (lf 12282405043) (lf 8265060175009817395246) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 1071965570347958342) (lf 53332287348821) (lf 53332287348821)) (lf 66528440393785)) (node (node (lf 9731956877) (lf 94567664025616) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558540946620442) (lf 129752774959212) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8523620447) (lf 3285391)) (node (node (lf 10537312397) (lf 109962706092076) (lf 10537312397) (lf 10537312397)) (node (lf 125358554317000) (lf 1130537656955863062) (lf 125358554317000) (lf 125358554317000)) (lf 16577781959) (lf 3375425)) (node (node (lf 1908873) (lf 123159530176596) (lf 1908873) (lf 1908873)) (node (lf 130856783528078) (lf 1108015258960576620) (lf 130856783528078) (lf 130856783528078)) (lf 1080995317913796782) (lf 3506559))) (node (node (node (lf 900799099506311300) (lf 1116987276527599660) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702591025301) (lf 864791192469504054) (lf 134702591025301) (lf 134702591025301)) (lf 136904298930389) (lf 136905641238745)) (node (node (lf 14161436819) (lf 774698309201002512) (lf 14161436819) (lf 14161436819)) (node (lf 4362575925) (lf 1107970729612066824) (lf 4362575925) (lf 4362575925)) (lf 123709958095064) (lf 3375377)) (node (node (lf 12953313425) (lf 131953073193006) (lf 12953313425) (lf 12953313425)) (node (lf 44535120453641) (lf 1130534359494672422) (lf 44535120453641) (lf 44535120453641)) (lf 16712081641) (lf 3539277)) (node (node (lf 11068532857727317475340) (lf 16107159664) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430150867) (lf 666609716033650700) (lf 14430150867) (lf 14430150867)) (lf 16443662547) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (node (lf 16040452239) (lf 8265096195010743402526) (lf 16040452239) (lf 16040452239)) (node (lf 16443416725) (lf 1107963581578215438) (lf 16443416725) (lf 16443416725)) (lf 139104664461525)) (node (node (lf 112711552835717) (lf 1080969474624847936) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 9150666030031676768320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1728715) (lf 1139548161054572732)) (node (node (lf 47832446984211) (lf 98966515908636) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592287) (lf 1062934733740933134) (lf 4362592287) (lf 4362592287)) (lf 7047258149) (lf 3490079)) (node (node (lf 55528894341157) (lf 123157516910646) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980235) (lf 1130534361642156102) (lf 13758980235) (lf 13758980235)) (lf 132507057873101) (lf 3473761))) (node (node (node (lf 1220741) (lf 918820090991370268) (lf 1220741) (lf 1220741)) (node (lf 1974445) (lf 8855446056262632734764) (lf 1974445) (lf 1974445)) (node (lf 135804250415303) (lf 9076861023945032040484) (lf 135804250415303) (lf 135804250415303)) (lf 136905775538391)) (node (node (lf 11745239183) (lf 1080987066810892384) (lf 11745239183) (lf 11745239183)) (node (lf 136901614297269) (lf 1008922873220038740) (lf 136901614297269) (lf 136901614297269)) (lf 8389369885) (lf 8389599329)) (node (node (lf 253979) (lf 109961766567966) (lf 253979) (lf 253979)) (node (lf 1581247) (lf 1071941933398343700) (lf 1581247) (lf 1581247)) (lf 7047274535) (lf 3391797)) (node (node (lf 8486322024707295297670) (lf 123158724870216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906480269) (lf 1062977065811017832) (lf 15906480269) (lf 15906480269)) (lf 9298226494919463764140) (lf 3342709))) (node (node (node (lf 13355835527) (lf 963857187447791646) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 963865986225324078) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 9076861042636729712710) (lf 66526426882121) (lf 66526426882121)) (lf 66528440295513)) (node (node (lf 9731940489) (lf 105562780467216) (lf 9731940489) (lf 9731940489)) (node (lf 1548443) (lf 1130485978969063432) (lf 1548443) (lf 1548443)) (lf 8523603999) (lf 3514795)) (node (node (lf 121506572181645) (lf 123156845821996) (lf 121506572181645) (lf 121506572181645)) (node (lf 125358554316932) (lf 1130504672546062372) (lf 125358554316932) (lf 125358554316932)) (lf 1908841) (lf 3522881)) (node (node (lf 3020251147) (lf 14228111444) (lf 3020251147) (lf 3020251147)) (node (lf 62127843418185) (lf 1130538762775740532) (lf 62127843418185) (lf 62127843418185)) (lf 62129856913489) (lf 711647910458277904))) (node (node (node (lf 11476787339) (lf 1008901984982138926) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 9150666024534118629430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1117012018962530504) (lf 1121531563521933496)) (node (node (lf 46732801122323) (lf 8265006115321614434320) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094074909) (lf 1130494775330652172) (lf 4094074909) (lf 4094074909)) (lf 843843) (lf 3522833)) (node (node (lf 15100780689) (lf 100067638165556) (lf 15100780689) (lf 15100780689)) (node (lf 57730333810761) (lf 138001057972280) (lf 57730333810761) (lf 57730333810761)) (lf 7449976939) (lf 3424597)) (node (node (lf 15906218149) (lf 7895981168451274506268) (lf 15906218149) (lf 15906218149)) (node (lf 1089988771796639890) (lf 1062926485121794060) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 68727329415221) (lf 12080930868)))) (node (node (node (node (lf 729663413244969092) (lf 16912769148) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8781505959233624260750) (lf 1080950780444147742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 9076861015148939018260) (lf 65426915254343) (lf 65426915254343)) (lf 9298276040563618513076)) (node (node (lf 7527046280383705464964) (lf 105564056043584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651826838) (lf 1116998269160849472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1663131) (lf 115457101795695841518534718)) (node (node (lf 100615985488019) (lf 112160655638556) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341879) (lf 1130493676355878932) (lf 8523341879) (lf 8523341879)) (lf 1908965) (lf 3227943)) (node (node (lf 12148121765) (lf 109964048269376) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921869) (lf 129752774836304) (lf 44535388921869) (lf 44535388921869)) (lf 139104396091621) (lf 3178857))) (node (node (node (lf 1543577607) (lf 1116978477548462108) (lf 1543577607) (lf 1543577607)) (node (lf 1581201) (lf 9298276000423524368428) (lf 1581201) (lf 1581201)) (node (lf 122609976533143) (lf 1107976775717748774) (lf 122609976533143) (lf 122609976533143)) (lf 136905775308983)) (node (node (lf 6420178585566483398790) (lf 131952335110256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953526453) (lf 1080987064327864416) (lf 12953526453) (lf 12953526453)) (lf 15101304989) (lf 8389402689)) (node (node (lf 1269899) (lf 131951999451166) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 738675561106538518) (lf 614467) (lf 614467)) (lf 7986798631) (lf 3277113)) (node (node (lf 1908903) (lf 13422805064) (lf 1908903) (lf 1908903)) (node (lf 16040681615) (lf 1108013062084804712) (lf 16040681615) (lf 16040681615)) (lf 69826572574767) (lf 3187075))) (node (node (node (lf 40133315338247) (lf 1134996726899245086) (lf 40133315338247) (lf 40133315338247)) (node (lf 31339638464533) (lf 8264961099116549947444) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900407449987498056) (lf 1108013059601662032) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 66528306077753)) (node (node (lf 1543675923) (lf 123154966773776) (lf 1543675923) (lf 1543675923)) (node (lf 1564827) (lf 85221278613512) (lf 1564827) (lf 1564827)) (lf 1827031) (lf 3227913)) (node (node (lf 10551960982613777399822) (lf 11543756844) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14430052551) (lf 1130504672680280102) (lf 14430052551) (lf 14430052551)) (lf 13282196222757368004680) (lf 3293511)) (node (node (lf 11745452171) (lf 138552827412566) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418129) (lf 9002902895471056437256) (lf 62127843418129) (lf 62127843418129)) (lf 132507192107241) (lf 1008895936393117712))) (node (node (node (lf 24740957921293) (lf 819754099167117364) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424645268) (lf 9298059838636526469184) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 778315) (lf 1024123)) (node (node (lf 10182981059645083369476) (lf 7527172381168909221904) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107741) (lf 1130531059214909452) (lf 8389107741) (lf 8389107741)) (lf 1990885) (lf 3162391)) (node (node (lf 123155906789520) (lf 116560312827956) (lf 123155906789520) (lf 123155906789520)) (node (lf 12101532535098593321030) (lf 1130533261190987832) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 16040943819) (lf 3424599)) (node (node (lf 61026049810471) (lf 8855301932278463594524) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 6789077437138304417806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329169461) (lf 12885426211))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14228414548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852390) (lf 7896161312436369653788) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14295916693) (lf 828740402130911246) (lf 14295916693) (lf 14295916693)) (lf 139104664576213)) (node (node (lf 81000833945388945089052676) (lf 900825489529700416) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65424767508503) (lf 918839885556187200) (lf 65424767508503) (lf 65424767508503)) (lf 1810635) (lf 2056427)) (node (node (lf 810733704834072708) (lf 1008885489824694288) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091061) (lf 1130538755796418572) (lf 16980091061) (lf 16980091061)) (lf 1990891) (lf 3473693)) (node (node (lf 303139) (lf 138550545711156) (lf 303139) (lf 303139)) (node (lf 119310502125705) (lf 1130538758749208632) (lf 119310502125705) (lf 119310502125705)) (lf 62129722662957) (lf 3391835))) (node (node (node (lf 2483200005) (lf 711654507528044572) (lf 2483200005) (lf 2483200005)) (node (lf 1581231) (lf 8264952087519248678956) (lf 1581231) (lf 1581231)) (node (lf 103366625961301253300994070) (lf 891795194960723990) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 69827109511255)) (node (node (lf 17043571204103) (lf 1008918477656555596) (lf 17043571204103) (lf 17043571204103)) (node (lf 66524816023607) (lf 1117002667207360584) (lf 66524816023607) (lf 66524816023607)) (lf 8389402717) (lf 8523817073)) (node (node (lf 819742003734659206) (lf 136349911810076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575599) (lf 1130512368053829652) (lf 12953575599) (lf 12953575599)) (lf 2007269) (lf 3391789)) (node (node (lf 56628540203047) (lf 131954281152576) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947084) (lf 138005219033168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057627309) (lf 3342697))) (node (node (node (lf 4764917767) (lf 774706001822973982) (lf 4764917767) (lf 4764917767)) (node (lf 1466419) (lf 7084369475098456277038) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1107986671322398776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1112522164304265398)) (node (node (lf 44531361882121) (lf 138546921832515) (lf 44531361882121) (lf 44531361882121)) (node (lf 499755) (lf 1117024657439916144) (lf 499755) (lf 499755)) (lf 14832738461) (lf 3162371)) (node (node (lf 10478164998020038606868) (lf 98967589650476) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15369674957) (lf 1062934734277804054) (lf 15369674957) (lf 15369674957)) (lf 16577847527) (lf 3506491)) (node (node (lf 15637717129) (lf 138552156323916) (lf 15637717129) (lf 15637717129)) (node (lf 130856783528134) (lf 1130537662727225452) (lf 130856783528134) (lf 130856783528134)) (lf 16175194287) (lf 3539325))) (node (node (node (lf 1188989885118226436) (lf 918828892922937388) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 93091568025198314593337364) (lf 9298239976024551850036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136904298930391) (lf 9076870070726705397868) (lf 136904298930391) (lf 136904298930391)) (lf 136905775554777)) (node (node (lf 14161191059) (lf 7379400270195359711248) (lf 14161191059) (lf 14161191059)) (node (lf 2056363) (lf 1130533257969762312) (lf 2056363) (lf 2056363)) (lf 12986944728738600517712) (lf 3162383)) (node (node (lf 10671595665) (lf 116559910174766) (lf 10671595665) (lf 10671595665)) (node (lf 1035945575462789254) (lf 1130531060959739942) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 136905372803301) (lf 3440973)) (node (node (lf 59926403915789) (lf 15033417824) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716465226405969936) (lf 9076842994153359736840) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7986913395) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 15033720928) (lf 1335429) (lf 1335429)) (node (lf 11745419407) (lf 8264916051025648255006) (lf 11745419407) (lf 11745419407)) (node (lf 134704738771093) (lf 1062927584633421838) (lf 134704738771093) (lf 134704738771093)) (lf 139104933028021)) (node (node (lf 112709673787525) (lf 963875884313002048) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 9150593972437638709312) (lf 100617327796375) (lf 100617327796375)) (lf 1827019) (lf 139104664527037)) (node (node (lf 7822230220957683957892) (lf 86871887822876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 85221681266702) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 3408159)) (node (node (lf 1400995) (lf 112162400469046) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1130531063107223622) (lf 1663051) (lf 1663051)) (lf 68726792233005) (lf 3318163))) (node (node (node (lf 11074117765) (lf 864780749122306076) (lf 11074117765) (lf 11074117765)) (node (lf 16174817455) (lf 8265060173910305767468) (lf 16174817455) (lf 16174817455)) (node (lf 119311441748119) (lf 1098960780235767830) (lf 119311441748119) (lf 119311441748119)) (lf 69826975031351)) (node (node (lf 9961448974183116652550) (lf 1135019264605519939) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1405189058732695604) (lf 9150548943038434689100) (lf 1405189058732695604) (lf 1405189058732695604)) (lf 6241820701) (lf 8523751489)) (node (node (lf 7896026205551422750854) (lf 95668115193886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 1130531059751780372) (lf 12819226783) (lf 12819226783)) (lf 7449944167) (lf 3359023)) (node (node (lf 12282355879) (lf 112163608428616) (lf 12282355879) (lf 12282355879)) (node (lf 13758980237) (lf 1130534362850115672) (lf 13758980237) (lf 13758980237)) (lf 9298240007368016167084) (lf 3408241))) (node (node (node (lf 13355786375) (lf 900806791725080606) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 918829989951537198) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 1107994367903793222) (lf 48934106603593) (lf 48934106603593)) (lf 8121147497)) (node (node (lf 9731956877) (lf 95667175669776) (lf 9731956877) (lf 9731956877)) (node (lf 1564861) (lf 698134917183275016) (lf 1564861) (lf 1564861)) (lf 6510338079) (lf 3293443)) (node (node (lf 12684861589) (lf 112161729380396) (lf 12684861589) (lf 12684861589)) (node (lf 116561924391044) (lf 1130538756467507222) (lf 116561924391044) (lf 116561924391044)) (lf 16577781927) (lf 3408193)) (node (node (lf 1044936279761125512) (lf 131955623329876) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130856783495310) (lf 1130538762238869612) (lf 130856783495310) (lf 130856783495310)) (lf 1974385) (lf 10939924496))) (node (node (node (lf 1006739467) (lf 1135001675037114412) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 9298122883533751631926) (lf 103915996881045) (lf 103915996881045)) (lf 136903762026697) (lf 136905641107641)) (node (node (lf 7748434236364146507923) (lf 8264925050528321617936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 1130538755527983112) (lf 4362575917) (lf 4362575917)) (lf 843877) (lf 3408145)) (node (node (lf 15100797073) (lf 136351119769646) (lf 15100797073) (lf 15100797073)) (node (lf 57730333745223) (lf 1130537658029604902) (lf 57730333745223) (lf 57730333745223)) (lf 16712016073) (lf 3244369)) (node (node (lf 11068532865973856059404) (lf 138555109113976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16309199059) (lf 8781316788803793485836) (lf 16309199059) (lf 16309199059)) (lf 16577880275) (lf 11544059948)))) (node (node (node (node (lf 1204363) (lf 16107044931) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 8855446048566051340318) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834406036) (lf 9076861011850404134926) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664461493)) (node (node (lf 112711552966797) (lf 1116998271643877440) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 9298239982621621616704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2056403) (lf 1139548160517701820)) (node (node (lf 47832447049751) (lf 100066027552796) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523358271) (lf 1130538755930636302) (lf 8523358271) (lf 8523358271)) (lf 7852564517) (lf 3522847)) (node (node (lf 10773132750418740527108) (lf 131953610063926) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1925323) (lf 1130537660177088582) (lf 1925323) (lf 1925323)) (lf 132507057873069) (lf 3514795))) (node (node (node (lf 1351813) (lf 1008895937198424092) (lf 1351813) (lf 1351813)) (node (lf 12953428113) (lf 1008900882987483180) (lf 12953428113) (lf 12953428113)) (node (lf 119311441649815) (lf 891803991053746214) (lf 119311441649815) (lf 119311441649815)) (lf 136905775538359)) (node (node (lf 10671480971) (lf 1135030262339436640) (lf 10671480971) (lf 10671480971)) (node (lf 12953526455) (lf 1080981566769725526) (lf 12953526455) (lf 12953526455)) (lf 15101305045) (lf 8389599297)) (node (node (lf 1286299) (lf 112160789856286) (lf 1286299) (lf 1286299)) (node (lf 1581245) (lf 1130534358286712852) (lf 1581245) (lf 1581245)) (lf 7449927751) (lf 3424565)) (node (node (lf 1368229) (lf 131954818023496) (lf 1368229) (lf 1368229)) (node (lf 1062970472097464460) (lf 1130533264412213352) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9298240007367613317292) (lf 3252619))) (node (node (node (lf 13355901063) (lf 1080950779504255006) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579237) (lf 8855446057362144362542) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287332425) (lf 1044953867785797712) (lf 53332287332425) (lf 53332287332425)) (lf 66528440295481)) (node (node (lf 1187981) (lf 109960827043856) (lf 1187981) (lf 1187981)) (node (lf 2056381) (lf 1130494775062216712) (lf 2056381) (lf 2056381)) (lf 15101321431) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 131952938975276) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 1062939682415673380) (lf 1630279) (lf 1630279)) (lf 66528037642313) (lf 3547567)) (node (node (lf 7181017131) (lf 123159664394326) (lf 7181017131) (lf 7181017131)) (node (lf 44535388905489) (lf 6124994647185017716744) (lf 44535388905489) (lf 44535388905489)) (lf 7584194665) (lf 864780748316999696))) (node (node (node (lf 7453250302387237781643) (lf 1116988376039227438) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759956) (lf 9298276005921082507318) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 778333) (lf 1121531563521802424)) (node (node (lf 46732801187861) (lf 8855301925681393827856) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 1130504670935449612) (lf 8389107765) (lf 8389107765)) (lf 106994141370981130044981282) (lf 3424531)) (node (node (lf 15101075613) (lf 105565196386356) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852041) (lf 1130522266074546232) (lf 48933703852041) (lf 48933703852041)) (lf 16040960235) (lf 3473749)) (node (node (lf 8707709974640019669132) (lf 774704906270769180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 1107962482066587660) (lf 1744981) (lf 1744981)) (lf 68727597867093) (lf 12080144436)))) (node (node (node (node (lf 1089541) (lf 16912449603) (lf 1089541) (lf 1089541)) (node (lf 1433773) (lf 9298275992726942973982) (lf 1433773) (lf 1433773)) (node (lf 48934106488855) (lf 738672807629848598) (lf 48934106488855) (lf 48934106488855)) (lf 9150688575524852891828)) (node (node (lf 7527046286980976582794) (lf 963880277192015939) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653868811560468630) (lf 1135012667670364224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9224371956932425629850) (lf 8523849849)) (node (node (lf 118208171532435) (lf 116558702215196) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 747682760227078164) (lf 4228243487) (lf 4228243487)) (lf 15638241445) (lf 3260711)) (node (node (lf 12148056197) (lf 112163071557696) (lf 12148056197) (lf 12148056197)) (node (lf 51132727140365) (lf 138004547862608) (lf 51132727140365) (lf 51132727140365)) (lf 132507057823949) (lf 3211625))) (node (node (node (lf 2617319431) (lf 1134996726765027356) (lf 2617319431) (lf 2617319431)) (node (lf 1974465) (lf 1116987274044571692) (lf 1974465) (lf 1974465)) (node (lf 135804116066455) (lf 9076861025044543668262) (lf 135804116066455) (lf 135804116066455)) (lf 135805189939383)) (node (node (lf 1187857) (lf 1135043456478969976) (lf 1187857) (lf 1187857)) (node (lf 136902151184565) (lf 9298276029010826690656) (lf 136902151184565) (lf 136902151184565)) (lf 14832804045) (lf 8121098337)) (node (node (lf 1286173) (lf 136350046027806) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 1130494776001740822) (lf 680003) (lf 680003)) (lf 6912794663) (lf 3359035)) (node (node (lf 1515685) (lf 116561923440716) (lf 1515685) (lf 1515685)) (node (lf 16040845511) (lf 1130538761970434152) (lf 16040845511) (lf 16040845511)) (lf 13503521126143666995246) (lf 3219847))) (node (node (node (lf 1188959098322862084) (lf 1134993975838007326) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325255864357) (lf 8265060178308352278580) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622509781) (lf 1108015258624950352) (lf 123709622509781) (lf 123709622509781)) (lf 8121032793)) (node (node (lf 5570207763) (lf 131951059927056) (lf 5570207763) (lf 5570207763)) (node (lf 2056383) (lf 137997836746760) (lf 2056383) (lf 2056383)) (lf 14967038111) (lf 3260681)) (node (node (lf 10671546511) (lf 98967723868206) (lf 10671546511) (lf 10671546511)) (node (lf 15503794375) (lf 1130512369261789222) (lf 15503794375) (lf 15503794375)) (lf 13282196226605860044872) (lf 3342663)) (node (node (lf 8633859947400709554314) (lf 14362329174) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192777) (lf 9076689871766028861448) (lf 62128917192777) (lf 62128917192777)) (lf 16175194349) (lf 1116982327450206224))) (node (node (node (lf 42333143965709) (lf 864790095440904244) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 900825487046672448) (lf 1499191) (lf 1499191)) (lf 614427) (lf 1040507)) (node (node (lf 99516339626131) (lf 8855337954478412857360) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559221) (lf 1062934733606715404) (lf 12953559221) (lf 12953559221)) (lf 1876131) (lf 3277079)) (node (node (lf 123158188507292) (lf 117659824472116) (lf 123158188507292) (lf 123158188507292)) (node (lf 14564270279) (lf 1130534360702631992) (lf 14564270279) (lf 14564270279)) (lf 16040943787) (lf 3490135)) (node (node (lf 34637770711055) (lf 864776898818342940) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308438262509879316) (lf 675618014800035854) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 112434528969722038816768052) (lf 12886237248))))))
set_option maxRecDepth 524288 in
private def p20919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6b21c4c38906a51c660c482830e3201923afc75d186e06aa29dc74b0ebe1ce220ec33b0a7610741ad411981ba0462621c65f0ab91e9e3d3872298830a0c32e8261075609f261ec0090a4e102c1a94c3b888e018a61cc7590f7a1b640314c378f1e1c82619c5070b9910ce288855c885f10cc217849e985f0d64616c4790f39111e371874b0ebe0d62222c445091a111a615c5270a1930a6293840b0c0d309e145827c8f4f1d2c3d38558984b0ce40bd4c238a76108c1ad4c1f982a0104370c7a500c60a763c786e085370a6c16c829c804f061c013427d831209f238ec189050a06b4365855e8dd71c743db86ea983710dc1b346ff831206ac388806284fb14d402281ac8237062406e8283035a046c38f87ad0dfd09e613e82d104f1306626e835d088116de1c883c88b6716dc27d85b28f8b1f14394c7b10e511cb63ab872c982b14cc2ae4c1383a60822608c52b0345101e203849e981f15dc2e6410580e2026207fc52b034603fc082801d01160d52606c32b0529302e27c84fb0b9930263568942980b1d2c3d34bff8a4631fa5c4c0e30219191603880bc8c8701c404e454f8c86140c32241b5831a153c0da4b61896e12e41aa4749859a1d5c3a449af80e2026a4c6c3ef0be11dd60c781d900391cf602086c88e770a140d647398a7e0d6619d83588e3306b4388c7550db11b36075842f07e91b2e3aa879c8d930cec1ac869780c219463ac87bd0db1188e5c1825d167118563dd87748c0f0e2c01683528bdf143434285ef093d11e63de87588333061c0cc44298d0a17b424f402784ba1454013819a87570aac38d87bd0e71028630c8694813f027c00580a0874b0f6c06442ad8c2a181c2864293874a11e41d5429188521b44388428f93c2279435089e6851b27844f286bb1349085e262869682231a0c34a86970bd61484286410b82160034088420d806a0d3a0f3c0070d961b2203bc51d0699017628a8198800b031c01e804100ee309c03b89af018e017401e803f007600e45ff8c23192232340de8c29036e06e460f8c250cc200141e18c2c800b30a42978515184a02fc00280010aba1e7c3d186cb0d9a1c6439e819b03320ab412a825d04be07840f38331183230bc6158245006a1054293835506a6168c1bf86230c4218dc33c412d886a0d9a03bc0c700ba02fc01f8041007600e4002800100ee30245c48b8b186e057c107818d025a02f40de800b002e0e64625820d189a152c0da828d05260a4414781b71882313c1758c330a62195c28a855d0f3e1b2c38c819b04aa097460d814f020d083601c85b9078e1374094412d80ea085c05e4077935e031c02e80bf007e00ec01c807716c230145b1812d086e10fc4c68c390ca230f2096c15f0e7604b4094832b041a03a407582eb07760f0419b8c07093d26360af8b6316c210f421d898d06ba0eec1e189b9093e30ec2b68c07136e089c6508962931b10fc21b835d131a26e415d8678980f060c25e817a9803094c1754bfb849a0a5a03bc0390aa201dc21b837f06cd1cee0af8cad017901de01c8c0f036e06f403b8293051a031c02e80bf00760014000873b1822301c60a8c0d180214c428a855d0f3e1b2c38c819b04aa097c12e8c1317f6038c6054c1182be02f400b812906ba19e44dc4c0f835e01da605c03512931054086473b8e76310c6228655188d1cee39d8c570cb2317239dc6630cae3162105cc9f0e7501de0c689af018e017403c803b007232341078211041606f40db81b90456087c5878c0718223034600898d132e25242e88081181e263c1bf83ad0686302c03b8c97003a038c5fd4cad802e04a2654c7bd0f39326609b8c98994f1eb439e49af818e00f402089af184e09fc01e803f007600e46118c91191926be13f80c7017e00fc020803b007226bc6048c37041e328a64ec18b006e007264bc25d000a000429786630a2a329a4d7c27f018e02fc01f803b007226bc6468ca3180926be13f80c700ba02fc03c803f007600e44d78c0502be04b464b83bb078232741108ca8995712fc24f49af84fe031c02e803b0072001400085510422083c10f81bd036e06e46088c07181a30042978515135e04ac1b380e306fe2fec605825d0cc6329a4d7c4dd06ba0f344a68391010226ba654c07908760d744a6807d0102246c4d78137098e326237cc7bf0df11eae3de87aa994f15740cd8c9f0f3d3296295803706a1328e0af8127002e02f2650c5bd1379327e3df8718993b2d84602815f07820eec0c1817b025a325c25e843b1931039607282ea993704f403b47838f5a1e0a64cc49f05ae055a648cc9917fd1c36648870c9933083c6114c9781c6049a64ac93302d62462649c391079932463e58790991f040c080801c921f05c40bb890e991b06342a881b49907320c4a146fb8f5a1bea645c30719131a0c34b4c878de61e4a642c7930e4f1f0c393477f8f2e1dfa368c6d10ef9320e0b4892a99031cdc3dd870498ff15dc2d74c7d831e064417546d38da61bc406447038e9e1bce3e187028dab1b5437947358f861cd263dc133096a051a63cc52706a51d563de871a8daf1b5c3aa47318f621cc2397c7cb0e5d067e0cf81ce8f831f0c3e04c778e9a31d63e5870c8e2b1e5c38a47c98f961f22639c6d50e1131c6099807d029231be06487030f861bba636c58305ca127a635c397078d) (ReplayFast.packedGroup 6 0x9429c86ff06d20db41bb8c5518c600c428e838906a60e1460e83f71862037412e81bb01fa1bec38f46ff98ce06f461f853900862fa401f81c3186a00940e58c4918be325460b80cf00e21bfc03186d90eaa06ec61880510e351bfe0218be903f21bfa64ac539007e031410180610e2206aa4c9c38518c51b261c083508a6f14dc1c5c0410042031c364438780862fa41b68c5e839b138c0c241bb808a0a0c66b40d987da3282021c0431a3101360cd8c3480870724624804d008630740e681c118ca30d429a80270a2a346a026cc5f06d20734632836b18aa013c64a404380863154027899318c60e1c06c8cb48087036468a8c17008606ec61f838b196a072402681cd038231246188c65186a1454675836b18bd33ae1418cea8717264c1c58c62932700ac68a8c17132630c402680e31a3e315402180d900da0da40e681bb039207046328c3f189230d433185150255347e02680d91a3d264e01580d9132631540278d1f870601b24c9c1bb0392112c0898357088a107c61f8c4905360a0c4c94d1d823630c268ac1cd18ca34740dd8c3f1a3e0da41c5838318c631546798d149a3f00b4068c0d1009601b268ec5351a31346e64f879f0cc2157268cc1bb187d345e2e98c669a2b07240e08c49186a198c28a855c9a2700fc6674c718a660dac1ac875b08f21dbc3ce8c709a23007408e80bc9a1f0cb414c4d0d84aa042a666c0471999342e300850c9a131ca437b4d0786ae0f2a682c48d092a0f32681c493093a0f22680c41506a933fe270816480e701cc0ef4cfd89c605fa67dc4bb0d2133e63d88cba99ef04fc0c24cad808a32b267accf30ac130b61ac85d5185933ce3ce8ced88f21ce2675c661035933a6289865d0ab933463308560998310341a94cb38bb2156a638c3e70ab60e6c6384cb18bb21582651c4e1065a059264ac02d19d90a7e167829e98e3143c1a847c385061f0a2a1c5430cca32ca2b0c56109de157a636c52319e130de20a8c788e3b195c38e4c23872a326a60fc53503551f2e2a483668f871ce461b8c448f7f17c428647bd891a12541e447bb84061ee605786eb03551ec624187b08f6f13642db47b38a8a0d9a055c0ab03cd1ec624383c88e3b14d438e46ff807e1bfa3d6c373183d03fe0c580fe8f530be4638479b8a6a33aa3afc5370ebd0eae01f83aa8f2f0144651478f8d0e31b23c6c36f19a11e2e01f87a88f13012465841878676308a02ec18700b9028634180a08eaf243c64a41478266051a0aec13502b91a3633e868c832f061c0cb419b830e066a0a4c1330291052e099814a828704cc0a14145826605120adc13502b506a60c481a886b70cec1ad41ab831206aa34ec67f0d391c5e3ab87168e171d5c38546f58eae1bd23b5c7970ed51b3e3c786ce8ebb1e3c3ae47698f621da23b0c7b10ec11bc63d886f08bd31eec2f440e18f76038239bc7bb0e6d1d0e3e187428d8f1f0c36347658f861d923a2c7cb0e891e1e3d687b88edf1edc3b746e58f7e1b92003c7bd000d17a63d985e889ef1e6c27b44818f1a12023c2c78909011d1e3c584808e8b1e1424047438f0e1202166c74705991d063a182cc8def1d1416646c78e820b32070c6f701c1001e36380068d9f1b3c0034c458092311262bc37118ad30460c58c10931b1a144c6473980921ce210bc683042d03be09d80ee8be31a142f841df831e077a0abc13702ad068e0c581a28b071a1c2c146958d061a52349c6830d251a46341869082cb04e40b246998d061a62654c54d1981323602c8c8c835b14d40c48ce90359306e24383cc982b034405e412b8a6604ac6548c148eb3148c60d47098e120b343cb87468e37057c05e412b83120cec38d8759035a04ac1ad4cf187220eda365c6cb0ab533be2bb8c6a99db03640364ceb8cae019c674c6cb0ab930b6616855a99cf1384672c391078d10de21b8cca8ee71f0c3b94ce38a9a0d9a670c0d30179337e0c681ce99bb1c0c1994ccd867633321d9c3b306a9336e214849f01d60fd2203c413080d33662e9855a8aa315441b34cd7831206b2656c1890a6a32b2648c30705d51d7e0c48c9104061d7a66ac0c100c1334e299835899a3144c32d8c14999f008c0314ccd883e0d6a665c05706cd1df621284810efa1eec3c44c058a6630ba371c6e3180a156a664cc050dc5331e35689a6870b015c1c24cc587660d42661c3c1093d330602b843f06cd046e022811a879f00d41a9835108260f3a3dac33102f51ea6130864d07551d2e3df87a8879f0e4424f43cb8796123c1e743ab850a0eac03346e78f7a1b9a391c40b08e90e2628e83888bff1c8c2ff874b0f6932fe0af8128871310341c4473f8f961cfc1664cbd86a20d4c25f8406989b15146264cbb89b213b265cc023187132de1838272996b00ac0364cb38bd6190220ec049083914ee024853b00cd035606a806c8dfb1ef437e4cad850606b260dc031195916fe0fc85be883b107461b80678312019a1c2c545070a306a658c33b0516308c6228c37986e1d72657c03f00c532b61da8350989b14746264ca189ba127a29dc53b0e45325e01f8c3998721ce2096c543070a04b2648c53706b1315e020841c8f331efc3cc84f68e77062401f80678a7a1cea032c0650002019a626c3810ae104ae20c827f0255312e379870e871300d41c44c478816187a622c1890a7e)) (q (ReplayFast.packedGroup 6 0x6240dd828301ba13d40d480ab023107860a08c6500862fa460e802301ce30fc60b803b18be031402f86d908f21ce462a838111ad05060218be9183a008c0738c3f01f6312460b803b18be031402f86df194e1b6423c86db193e0504026833106f2009c39c8c3518aa14ac01b8c1104aa0abc0ccc65d0cc631a4631840b0db90506119804d983a010c5f480fb1892039c61f8023182e00ec02684ef09e6317c062805f0db61b6414e8c9f0eaa1e940d58cd703f207ec0ff828101e609140f08085032e30d2079c00100862fa42e785e118ca0de4668408580862fa460e802301ce30fc60b803b018a017c36f87830db21b9c23c86db0dca06245e48bcd03c207cc5fc806f011202140f3839b073a0e7c0a080df01e61d24652848106d21ce40568c5509a6133c1bf845b18c5065e12e8196809b317c60e804317d2039c61f8023182e00ec00080c500be0a743d2804d0b9e1784632853506f2156a026c2a518ca010c5f48c1d0046039c61f80fb1892305c01d80c500be1b643aa86db193e06640fc81ab03520a0c618804d0a7e0ddc4c98c54809b03ec62480e7187e010c5f48c1d0046305c01d80c500be1b643aa86db193e0a94632819903f206a423c873918aa0e0447981c3054601320ccc245038607840cc8c34854b010c5f48c1d0046039c61f80fb1892305c01d80c500be0a743d286d90eaa1b6c64f8535004e0de460f8cd7186a15740fc8245054a0a9c0ce88f081f730740218be9182e03ec371c0c518bd03ee0e58c6501ce30fc29a804317d2008c60b803b01f6018414e87a518be32cc321c515037e30d22e9c52b0c8515fe39c8c548863010c5f4803b07020da4218452f8ef6109227dc37f19810ece021806517d10e2e295803706a9079628a83b282ab15fc0ef40e781ce06f463240e7982e010c5f480e701b6010c5f4803b036e30d4012806281cf039c0db8c3481cf010c5f480db0372312414e87a501ce173c66840e7800208440218be9182e00ec2a58515004a1b6c64f819b04aa06e4624820118d2009c60e815518aa173427d850700020ee41df8bcf1796079401a840706aa1884262849f01ce0fd20f2c35d0879055636c847900862fa41b98cd2800307946328c6702aa0e2c61a85150a5e33640aa800117f2010c5f487a5053a1b8a2afc021007633521c5cc6703ca31942e9855f18c61bac14e87a502aa00045fc8c6703ca3194297804317d2156c287851318be00dc634838b0816315436ec37f06a5157e375829d0f4a055463381e518ca14bc3dd86dd0abd1bae0aa800117f2010c5f486e38dc6001600280648dc705540218be900022fe40108061018e317a36ec663037e3122321c03706a510c61ac8c548783008429780c70baa0ece371806082ab079463280fb8086036c5f440eb886210b424f400183ca31940218be90002036e1bc8c5e8003010c5f480010076305c038803f187e063401e8c3100721bfc62a80cf041e32340188d108003079463280db186a14540008c670a5e010c5f48063053a1e9466c40db8002010c5f480db182e00ec03180db0766305a06dc0cd005e1bfc62a818b00aa01c400e80db02aa3074000804317d22f3c5e581f30c86041409f84c7070e30440758255186200f403180fb0df61b7a0aac02f0316000437f8c5518ce0794632852f00862fa41e08c1700e2015400e80e3186200f43758061053a1e940aa8c5f0baa156c289873d18d105560218be9005e1bfc62a818b0782305c02a8071003a038c618803d00021bac03086dd0ede039c37f8c5503ca31946338bcf17960e1c62f81550baa0f9c1cd89ae8dd700bc05f871b18bd0f060218be90076000403183b380862fa401d81e518ca319c36c8755036e30fc001c203183d000637f8c5503ca3194633804317d22f3c5e58001003e000c0128023186a307462f8c2d0e360ecc60b81b7187e080c05786eb183d0ece295807100aa327407383bb07820e1c20383b281ff03fc04c471b80862fa4062871b182d30b662f81e518ca007c0218be9004a30d40118c1d0e7a31a428980bf18ce14bc2ea855b0f4a0a74032490184d6041a39ec52b082a09c41aa809103451bfe63381e518ca14bc0218be906ae010437f80bf06b21cf43ad801f004a008c3b78c35183a14ac62f85d50a2e0f9c638851307360e34634840f06a91bfe01886fe8f77079468b8c648dff1bfc6834747882a318c3c68c688dff010c5f486ff004a008c61a8c1d0e3705340f981048dff010c5f4804118ce0794632852f1875145e2978c2c887b00d461b44118ed21d1a1e7c04317d20ddc1c48c62870f0eec661420184be34620f2cc6700862fa438d86ff17f2072c0de8c49187e14e40f28201182e01bc06087ba84030da40218be9070e315402a87b30832317c1bb8c6307120e1468e8c1c83cb317c63381bd187e14e40e58c49038630d40218be90dfe2fe4010871b17922f3c5e58bcd018e345464a838b00c21c6460b8c550db61b646188055193e1d543d981ab19ae10f421d83bb03fa0804140849f0a3a12841e78c1d04ba065c0cd81e50a2e1d2463487c708221a3403b84c501a6240268cc517033534561b4804317d21bfc5fc8c67070214dc62a45838726160a675c24d0531082e10582aa8e37010c5f4803f037a30fa37fcc6700862fa462f81c3039606f461a8c49187e) (q (ReplayFast.packedGroup 6 0x16542cf850c8afb0c3426484f31912180432841238d0e15f424f411f823e048c00e465b84e21172328c59d0b261432321c6090c2e14322d0c4cb099a2a2a163c4a90b2d07c6293843d06a6024c0ab41ed83e20b1c0f6459785f201f40a4457f89861834279451f81d60f22279c30d0d290d66264835889df0bbc1cf445d8a52068a22dc1af0535111e25d8c8888631aa435a8aa888570c04644441b9952154414b44138732326a1e7c07903d10f162818c32877f03ac23a43b3874a08221d7c67f0cfa2aa21d2c7150e650e7e0e981ee873b163c258868c86b30c3464442af8b8e02d41e642a581e20fea135c60f0d29092e2d085970a1906a618581a88417093413b41ff891e0eda0fdc52306a506c60d8829483c30c2c0ddc4bb0d2906a625d8196834f1c2c3bc419986c614320cbc5a51911050623e83a6825f18541fc40fb810603ea08cc405093d03ee07380e181c20a4a079c0e10745039e17984ab010603dc0a540e18ed21c1a057c77f0f99022604080a902ba0e943788712810f021c0448049008e2f5a044c08717b601145ec4087807a00fc0208c20808700fc1b8853f00c619441ad40078402097c1054001815e021c003800100862fa45e78bcb078a0ef4044801f004a008c61a8c1d0a3e32f2044c001000e0f0c62a804317d2317c1b68088815f0da4044808700862fa401281c3186902b630f861b049a3242044c087000e06f461f80890002010c5f483c318723152044c001000e010c0448be8810f001c000804317d2021c044c0410159021e0038001015a3194299804317d20dcc057801f004630740108bf906b2038461a852b00862fa463283730a661d743d2808904d6021c20687468113038461a852b18ca31246748088815f010c5f48c6506e614cc223804300c62fa202ec515004a1b6c36c8c9f0eaa01740cd8c1f05e6074c05740e180862fa463280e118aa0dcc2998041004a30ea070c00707860002002c00500c502be29a803f183e335c124831904121cc437b40ad87863152042c15f025d01364f489ef0d4227c2003c00701ce30fc0218be9182e00ec5e48bcd009a0214631838918ca02bc61a802501be02b402186e317d1037e28a80250a6a00ec36d86d9193e1d5402e819b183e335c12482f303f607fc06dc73f0e4a07ba057c0e7187e001c01a808518c60e24632840d00862fa460b852b071613ec1a9839b18aa0da462f8739018a1d6c3b785d907cd02160038c1700862fa40578c6518be03141e78084815f010c5f48c1706f61b8c042c085076502266348271082a021e0d18355012e042a042c0e7187e010c5f48c1700761b6414e87550f4a021c632853506f6021466b864301123122043c6d908f201345fc8007006a039c61f8001179e2f2c28e8c5f079e1ce462a83810d920d4c1d783bf080d021614e87a501ce30fc0218be90a6a0dec621404d800e00d40738c3f182e010c5f4804d18ca14d40428c3718d2144c0438c6306f6196c2af8cc90ab9021e0268c65000e00d40428c3718d2144c0218be9182e03040378021007610341a9834f0a560e6c61a80870db602b606d8060810f010c5f480210dca327c043819b027e3432042c0e7187e010c5f48c1706d2157c36c8479010a318c1bf857e810b039c61f804317d201346328535182e0da42af86d90eaa00ec66b829d0f4a02240428c488113039c61f8535000e00d414186631862157407185150a2630d46348271129102160738c3f00862fa460b804d18ca14d42af829d0f4a190c621404d982e010c5f480c10042001c0738c3f00760e24631804d18aa14fc1b880850d2e10c2042c0070712318c0218be9009a31541b880e7187e14fc19d851d182e03040378021006a03c40c4803b17922f341a8839b0abe1b6c36c86e503ce1d5423c8089010e06ac6228ccd06b60be40fd81ff0496106c0708740809b147400380350d920e44003851d006a0e041a984130d9201e41db400781ce30fc0218be9182e00ec0008bcf1796307401180fb1892013405f805f0db21b7c05586e7194e30c4003853f0a6a315463280570a3a0e043e583bf077210ec24f808517f201bc2f080af189a069c32481c30556097461a408580623312003cc5f183a039c61f818900862fa40118c1701f63124026803b017e017c36c875519ae021463281c3186a1b6c64f825d033613cc00085e101e6065c17781ab03f62f341408bc903fe1bdc39481ef00de001c06f87410da20a9c1008c690a3a150436f87830dce11e405584310ae219b463184e506ee117439c842b09a602b2079c25d0a3a00042a086df194e1b6423c81a9055d02160738c3f01f631240218be9182e00ec60e8023009a02fc02f86d90eaa335c14081ab03fe07ec14e87a50dbe329c23c86db193e009c61a80370a56317c1bc873918aa03cc0cc82af0aba09542798085034503ce60b8c1d01f631240738c3f00862fa4026803b004602fc02f86d90eaa335c62f829d0f4a0de41538cb0809b307407d8c49182e01341988c5f023203cc0a08c6481e7010c5f480230076031402f829d0f4a03cc36f8ca70db211e436d8c9f000215040e18c3504ba066c157850f0353192421885708233305c0218be90076039c61f8c1d004603ec6248c5f018a017c0558c310a7e14d462a8c65070a318c1bb81e081571b6437e87550db6) (ReplayFast.packedGroup 6 0x1de618f815c8ebf02a418f86ea8ebb13bc3a4c7290e0d0e4e1c9870e8e8f186c13b47398152285a2f8c0b70039094612885f08e3322d4286424f849e007224ec4ad0f821a321cac4c702ad0e4e37986ca83bf0e4c1ca81de80bb122c24e805d076d1c46054815c8dff28240cd8aaa8df731dc19946f980620d5237bc07503bd1a5e2c786968dd7134c0ae46e3865a0baa36dc6b715811b4608b84d302b51b2e25a85968d9318dc31d850c8d2f02040f7468183d61b1c0c9824704e917e62e085c30a1917a61268d0e81130c7c04440ff806e03fa0f3c4d903cd03561b580d48bc314d43a3451786d6145a172c52705c9037628980dc8abf0dec689455180a232fa001c03f000514f634085e88a730be4203451589b2324a27dc4d90429072e18381ca838f0bf40e344f5897233c21cec2fb0739061e01a84fa808f011c0c3428189c20a0207ec52701f9111e180844689e71324279405980b2154220fc0371821101e2598696878312cc66e8696876306bc60643ad8c6e18ec2ca438185de0cca172c34d098e07c2148c4af0b2d066e259819a85030cbc05d816484fb04946514215897213b2100c29102b5079e1e6848709d90796051815c8397183c34941c7896a05220e2c0c90dda1bbc63a8765028205720dac053036906260c483cc837b00d420381fa837316b410b419b80fe05220c4c64500aa0f1a098c31103a60ccc166812d8502081208ac3ad0762127a07ec0351a01037e25f839101b10376298864b0ab903560248516819f06fc13b40ab8d9606aa03bc0490ebd01be2ee85cc809730bc6744039826e04e461240278bc614642d84025973a1274249804b0792009c57f8031004a0e0c02780d4804b009c57f803100962c5401c8b57159a04c45728025018a00ec037807716d2033c5bd80ab00c2325436d86d901be2f0464f8755176a17841008067189a2f143328bca8157033c5bd802715fe00c4037807716d22b940258b150076031401c8b57004a0de41bb8779176a2eac5a3851d09f62cc4055805e819f2b9406e8379019d03760138aff006201bc03b8b6915ca012c58a803b018a00e45ab8025159a04c403080df019f072c5da4077827604f40c68059003901be681804b80de009c57f80cf00ee014c5b48b91004e2bfc067807700962b941b68051168e04dc09c87c3184a2dea03bc49d092604f409c80bd042a0f1a037c02715fe033c02e813d0272015410f80bc80bb04dc09e8031013100e609d813d193a00e424e84930792009c57f802f026e04f406781f3013100e602b8055009e2b9401c8b15018a2d1c037805d16d2070c5da85350e3206fc5bd406f80ba2da4368803900de2b941b6837906ee1de45c88bb517562d1c02a8389162a2cc40628023038a1b8c0558b7a80df1b440278b9106d6071c5da405d893a124c02e805300dd01760138aff005e062c375402780ba01dc01381b716d101de02e849d091601e41db83691949009e02e802703862ed2013c0dd15ca031c010803f00c21b6423c87550db61be40d2805d004e2c5424e848b00f20edc09d82d5027a04e42aa853519ae3274652838b00aa01441fb8b91071a2d1c20f835b0df6102c2378117022a2cc45e28699128224fc2fc80fc80bb03745728021018e009c566813116ae01dc5da83790a2a04b45b4803f07820174030412d804e2c5409e813900a6083c670407780ee06f45b4407780ee0b9403c82d503ee066a03bc51d01ba2b9424e848b00f20edc24982e109320da41b6837703120d4403b8b9117561e3c004800f0a8a04b420587be83370374572803f0042031c0138b15093a122c03c83b7026e018436c84790336034c37f419b87021ce45c840dd804e2c5424e848b00f20edc2498749042a03741e34027804e2b94051849d091601e41db849307920376027802d0dee0e0c27f835080df01641e440278146127424983cd01ba2dec037802100f204ec09b8189036e06f42af8b57176a1b6c28a8c9f033608040138255178a2cc401a8415021d03760dc806f96d200ec061806f00f214e45e081890abe1c4406e4189893a122c1db836906da0de41bb8b91176a2eac28e86c900ee00243e585e108c6313206ec06f018600ec5b4853d168e0624010855f0db61b6423c87391722079466b827d09ea2ed40f380dd166212742458079076e147401a86c883cb00841418b7b03962ed40df8b570bb2079229ecb6900761de42af86d908f21ce45c8853d0eaa335c13f875c8a7b14d429e8bb517960e04654477986da0de41bb8b91176a0e145d5475d8db211e409d81390e722e4402b81268a73080c29c87b883cb0de429a81e48eb713540ae4749827a04e40258c148e8f14442ad47418e8223d448286ab120d1d063a088fb0d8624323a0c6b10d5223e239ec0d302f51c6e3a783328a7f1ca43a840c18a7e1c6c06080c315b91c6e56780c515f514fe5688af1018e2c3a0c0c1370272060229bc36d0a6d107e5b48b4717222dec5ce853f06da1c62021c41f00851bfe47e88e7010623aa37ec6010d291bee09d81370066240232dc0330cb5001601080048def00b4375c13b027a0072373c60d0d291b9628085b48dc700f402f451b8a3619b42b846df99920182368c13b027a3272144c1d30cfe07bc06d87250f921cbc34e8289040d0286260830701411a5e04181488b2b)))) (q (q (ReplayFast.packedGroup 6 0x51a539cc4b0ebd298e00c80150179094e129829694bf120c60d4a0989a228220dcc30b03711c0e381814681b7036c4d74a5d949a22da373c4c10dcd036e11980da949303dc54649e38b461a42203c4c5080d08461c882110799036e4d7822701b51cbe1808694880f16a43058690873b131410b86950b3216a468542cb863e0e7206dc0db161d0ade26285a319e10a2626285a317690966306869081b7036c4d7421984ba096468481e8840f0bcc56741a5873e1d2420340db92aa08fc491821901b606945398a49063a29620d2c20706720692103c30103e229845318a4314ba16f452f81d300fa0be409981ef05121cac23b8c730b2d06964b582cb13cd036e10c80db13ce0c844b540db856e01f417c813306020ca40f889e314c2298c52185bd0cfe074c52f81ef01b61c9439582470f921cbc63982070b2e069423b8abe94bf16142c6821714bd278e4f382b712d60b2e33f807d05f204cc18081f1017e074c16582910b2e128434a89e1139a1a9c30689e285970c0438087070e7e1ca416581ef03d2161412d82170856027c260810b17d52b7612d81e884332f2c4d74075843201d2567c7010e0e1cfc39482cb8596095c0f447378be619d2301c2530c0626320a3c2f5095e03dc0a346d186361b42132c7050e6e0992561c1d312a92a36640826689c312d417e8add038d026e00c800f013510ee6258538851b1abc4f3427b85de07aa067c0cf04f507c654681f1051a2b0c56780bf030608ac09b83070d060cbc63e84f306b2132405086090c2e02ec27088fb087616c42bc83cc95cb0bbc0f74acf935e2b0e11381f0958309dc019827488770a04270839107a2127c21d8cda95271354191815a8c330c1c30c84c10d31294e0518b308eb70c8c3ad428d94a607c4115828c95230c441994a5383e208bc1474a4d91261a9445c4397872e0362292c5250b5d2826317869c91f717242e5850c8db714042d741218242047400e4155860e09aa03ac07502a90af636d88fa83e30af40f887c5934a278c35589e6857b282447a87c483e30af40f84a2582d2269247dcac311f62a4236dc6db0d4a2b3a504c9e50f8a28940b48a09134928964f281f1017e2bec0c147c583e202fc15e818488c30fb420b84610eb102be05784248dff0fcc24f41c58b1a02040e24199879a0f2c1cb81988dc709cc294827683e3279c37f86e303e213cc30786ab13c51b8e4f381f10d4a27920f8c1f113491b6e36d8a928d030e441e685c11581127617d81ef0f8a1a320d8c32d03610f3e12686e287670b3438841f1847e07c437f84f30c1e2e721cec0a907661c420f8c1f1051d0b3638a82cc83e31bfc0b4893b073a16145e086ff03e205a409a86ff060a27944b589e70cfa0bec0e98acd0e221c3c3938680873b2f0437f81f102d21bfc18289e512d6279c49d867d05f6074c5668711026a1c3c39386c70d2e091c4e08275098e064c1e78cf083e307c42c286ff12d605a45e08acd0be627944f3893b144a0bec38886130e1e12744e641f1944a2a3437f896b0be60e742f981f0873b131c4f289551382074c1ce4a2595ca27920f8ca8d13ca203c4aa81d3073a27043098305179217942b581f08dff1bfc491447f83de036c395847f0ed60e9a37fca2517b60c1c5e680a10d261a542c284c50dfd28965468a251822295c03e8bdb060e2f3405086930d2a294c2c284c50522293460ac70707ba1da41494c1197b60c1c5e680a10d2623ac2c2896b0dff2f0417c807d03a61bfc5fcc74903dd2fd60d2829697d3149463f4bdb924602fc0c2896b05fe2f345ed824d04ea09dc0c980f117820be403e81d31756050a5edc2ff12d62f344f281330cfa0bf45e0807d03a61b2c38087070e5207a40c98275048e29cc39f4bb599e20416018810491e323c45da4bcd979a26ba5ecc645001204125ebc56d0bc92f3e2c68bf4979b2f2c307823f17392f2e11f828e9793184430285f8873b0bec1ce87c50d2d2f06546895494e70c641908a728dff0be414886fe97571d240f4412d8e1e1c4c363873102592b763858adc959b0c7c1908a1895830f342e18c2a951f1c1c39481ec951b2b345e084f3159a2a343078bc911e32a3c48088f0951f24045604a8d84662f245468acd0c1e2eac5474bc9959a23cc5e04bc58b0a0d625e0c233135d18a631483eb0403134c1004bb5951e2a345d5c6a715252e764f389e10d4e278a5c8c60f09e605f22a5c54b0b992dee03f814496d30bf40cd4b5785fa31ea5a3c56b0cf52cc61af83ca84a30fc431a860504a12c5605d821c961f02fc0be4aff849a0a5257dc2bf15cb278c34f89e695bb1f1c3464ad189ba0f1a134c26905d52b3e34f8a8e95532aa44d24acd846608d41464abf852e2aee312869c836304840d84aab817e060a554c9e514131a944f34097812e131c67849af817e06124c9c4ef0e521c4a1d9c5bd0765252618388ea920f1cac3c1c3d70f0524162d281ca92031aac3578aba91f71aac55f48f98ad60e3247ac60f09e507161ee84ab038914fe1c0853f09dd23ce2d2835891e31b0455e48eb8b46085a473c2f103351f0e1ae83ca8f7f0f5c14947bb89c2171c05d8c928f73120c0ff41db8d0e076c17541a18606068430882748f071dac149471189aa1c4239cc73914ad0e5604b83948da71b4c38945f1817217c23bfc2470e7d) (ReplayFast.packedGroup 6 0x1e74312853514b6156c5bd85d116fd007e0438045003e070c5b3873b0e420a7434286830a56011c20f825507561924326865917762ea4205861a808f070c5b3803f007b07cc57e802100be031c5cd401f810e0b8c16f8295003e00f40318047167e2dac14385d1132d011e01e86570a62011439d87210eaa0a743ce8b3907560954031841f03e62c040028379173d00f632b8531008a173c11a803d0ac215641bc84f116c60a1439d871f0f0e1a6c318403d8cae1e743d18755194e1cec59f82870556095420f401f810e14c4022862503860b8c16f8295008e007c11a823f08422cfc5b6803d050e177c5b18b6b06f229ac288855b0cea1e9432d829d199e2c82210c6570833107c12a83aa803f011c03184190a222d2400f8b6a8833195c29885590f3a1d5420c873b08462db220cc419007e1e6a20ccb3f050e265a023c6570a62173c031841916d62cfc5b68511084615743ce8479008e1082211c37308432dec5af44198b9e018c32b8531007e019c3aa879d003e2d2c5a4843306e62dec5a240638d0e1a0c20c401f807e019c3aa879d0e420a7432b853107560954210879b00c60014219850f003e068c0fa81f31601108632b83ab04aa0da41bd8373023610845bd85d3176a102c59b8c4117a110863128491092e11242e983f7081a102c299411b971a2dec5d74045838607045718ad715aa14d457d80450a4a2ba42a48adb0f12108c08d836f15c1011661387550f3a1c7c3c38045050a195c29a81c10e3a15641b484f10a2618cc57584210ba6102c57045258d0e1a0c2e785d115ce10660fa8524810f070c0e0808708322c3c577441988322c3c5b84419807e2bec296854d177e2d3c65687210eaa0a743ce8b4d06d20dec2e98bb3081a102c2fa435b886a191a043cafb0382021c0e182e305be0a542968bc116ce2b5c59f8b5f16e20dcc2a38b6d17961b6414e84790f4a0d6c6668ce908322d945b786670a9d2f2e1b9800500c62bd401181f31642196c5e4cb6f0a26145e28b8b62978314b40e08087038629242a38bbf15de2d3c5cc8373195a1c843aa829d0f3a2d36002806319d22c1c0118bd503e6196c59d411b86d2070456a811b15a610342e94b398a2217442ac4a6f850a29ae341865314d629dc3528a7894b72d745a18b730f122e1a2facb3b18822f52299c5330bea2cfc5af8b2116de0a1c211826114b517d632b82850bea2d3458d8b450a2609842f385ff188917d632b8cad0e3e1e1c2fa8423172e310459345f5850a1a0c08d8a6f14b618cc2fa8b38976b14ac0c34b9d8cc2193c5c346558caa198c5c34b7b8a922bea587c54d15f71a1c342818b0a561432299c5330a6a2d7a550c5350ab902ae29a80aa84d70c1c25d826a92070e4465542e185c20b7414a47038e060cca246c48d09d923fe55088ff07a6240a550c3e107b62a82567c9c312ae020c49248fd939e278422b89b687bf0f7c1f288fc959b321c2734ac386021a4a55fc60f14b1291e18088ea920312cc5bd47338d622402103c30b040d04c6399813082570124095451f89ba147a1e0c2f90781106e02b841a863b0c745234a4b862e0c4c1888a4a957b09d421e8272956b0be40a44a358a3a28d2559ca6106a52a3e29383549503102c13b477981521de2538c4dd08850f4624683d08023004400480988df30ed437c4a6189f20d9a52cc3070d31295e264869888df11bc1c64a498922126c1e34a4386be154a1e7c139079d28de25487a8946b00c41a94a2f894a128c5404a27994a0d34106852704f1289628e83529433268422689a2942f274c22689dc940312a425284a31401121e24184868dcb062c66f440989f21b9205ec00b001202f208cc40902312856291834c8df3148c37c4a138e1a056a4e5ca1308a611644e54a1393b611344e8430586ce140c1fa424f860a04dc63e824f05d51d1e28184f90c35025e2d38096890f121c1e343d1892a0f42371c2770bd61b8c3a34a1198961b421f7c3cd093e0fbc47d425989820962507c0830b1a2a3c29c41a5810616340d24a098a4216c2132c0f704ca051a30ec5fb149114a6034823d11b9146628c8c7e872b14a430e421994c61432103c5ab0c161a4a0a5c133040e08640a5430986120e5239cc31d14111c4619087108bdf18f409444738492292222ec3010dcd10be05d818280d301a44f340df826e037a034c0690d5e2782173c2e7093d0bde31a83f1088103be1f980ef05c6127a166c54d0bdd01a6034823f134903a60e982f30d8d036e17b868c80d30a3c5128aab01b608cc5ce822700d2279c074896b08e624ea0e2c00b002e0432074c1f114c229c412482cc80d30c3437382c3044e0d642798521099204dc0f8832501d228dc55e8a5914322ad456680a9038a01a455940e9861a0c94341813709e61b9c161822706b2161429084c901d216c42bd82eb048e0b3421781f1144e28445678a42885f25ac33f8acd08ba0f74217847395860b2a217ca0f085e285222eca2f159e284a217c2f303a612ac040847e859b19fc0f88a3514ae1ce45308a1705e6074c566875b026a0b32074c52103e201a62cc868318fa1b9c364839d0aca06cc33c829b157e03a40348391085d01a60948473001201a422e81ce944b289406d4acf83a60b2a37ec30b0df92afe15d8296951b149c30f405380a61912524c2f51492)) (q (ReplayFast.packedGroup 6 0x1b2401f802300ee2c4c02880e30109008e65c8b2e800b2bec002854d0a8e2922010cafd0a6e2e6a002c00103862d9c02182df05c60a5c5df8285000a08fc53740058ca61a0c53a8a790d4229da001c0010382070c5714001808600040018005008a0084331865d17610086021800100060014022802306e600dc0208021008e14442898bc7009232ba023c0210f5901160118415008901060208afb0d0614442898b05178e07cc1da84088083010c0008003000a008c01b837319e62a8201bc04115f62d9401b802115ea07cc32d8b6f0a261e343ce847918ae2dc42a3851716d900de01b87ad03ea144c32d8b6e80470dcc020804716ca2c843318023199e00dc024c29d00c61e942e78560808f0dcc020835715f615540e0838d18720dcc011804716562ca43ac841d16662cec288854701aa2cda022c3570aaa07041c685d2806f2dac28887ac800b0004001837300822bec29580430d0a1a0c00280370a8e2dc432b804916de102c310827116c60114590404995f614b4025403780820d5c57d852b0aaa154c5b68bc90d0a1a0c02440058006000457d852b0086007c3428683000a151c01b80498816199c30d403785ae0b8c01b80cf083e07cc0238373192d011e010802315e500de1b98afb0a5a14ac01b80e3081a0d540238ba1174601dc289865d16220144095404786e633b43ce8ce917a2175429b85e1160a0ed45e340058002000c1b9804115f614b40218005008e2f546798ce8808f14ac34286830816186c310864904e22e9c59d80458bb2008c3708560800b0dcc29d4003800214ac0e080430d0a1a0c56b80490006001420585d30c360da43338adf15de176438e400580922bec0e082d705c62bac289865d000a174c1fb840d15a6033c130841f046a07d4573804515de019c2f385fe808b1a0c2a38ae90a4a1a2c533400580920da43cd8adf15de03542a38ae88007070457d8ae106de198c20e8aef0a8e2ba42928cf4800314ac0e0855500861a1c24d82e909220b7c24482e30316000456b8adb059a0a5c5778657050a2bec2a48ae9092214ac0c584890d0e126c17482cd15de1a6c53c86750cf2102c1bf85d280032bec0218683008e000c0008b5f172600fc0fa8409076a2e2c57c8379018e198401086df0ac1000600180430aaa011c57d852b0d0e126c174849109121a0c0c582cd000a00040fa8063083e102411f824104aa0ed45ce867909da01141d58bb3174e139415e404596c62bd4063874080032dac0008bad007e0dec38e4005892214ac0c584890d0e126c17482cd05ae0b8c5da837f0ba6102c067841f03ea2dac02280008007010c2aa80470a56007c343849b05d20b5c24882df09120b8c0c58003059a0a5c0028bb506fe174c20580cf083e08d41198b9d0cea299454a82a314e9001657d8549092214ac0c584890d0e126c17482cd00ae144429680610cae017c2ac8b6d16ca1e743d2857506f61eac14e800500ca2bd405f8b63018a2c240af85bf0c8901862888afb0a5a2dc45e98bb3007e0dec32a843301561e94101829d162e157c0028065167601c458340038a22010c0e08555008e2bec296801f16be00fc02f8b990a8e2e54030879f0f3a1e943a58755053a335c001827f161a01440438b8d06f6157c0028065164e2be4038c0bf03e601c407f408795f6151c5ca85750872153c3338b970d1616441cd8ca508de0e2a030cafb0a5a144402f8b990a8e2e542f08b3906d20dec32e85d3171a102c5cb405f8cae1e9c39d404795f6173c031804716be2e4c01f85110ba22e542a38b990f360da41bd85d3023610342058b270f162e5a023cafb0a561a1c24d82e9092212240c582cd0a92011c5e985d10001011e57d8549008e2f0c5b68511007e1e6c1b4837b0ba6046c5da840b166e1e2c5e840478ba217545cf404596661e2c5e34043803e070416f82e303162b645ae803f15f6017c5b980430a8a152414b8b7916fe011c57d854916fe15145bc80570a5a00dc01f818b010e1e743d087a50eaa1dbc14e81ab000607e458580dd16ee0dec2af8b2501c600740388af70042011403040dd95f615145bc852b006e0b5c1718bb506fe174c1a8840b07362dd413b837907ce107c06381f315ed021e57d854516f2021c1bc8b7480bf017c0e18b7880bf070456c8b5d007e0dcc02f8c05010f2bec29686830ab61584289864917061d1c205865f16ed017e2e780630bae2df2023c5cf0ba2018c5be4045817e1e5a021c68709361a141748491091232a421f854d059a0da432386410a1e15a413f8649035a2de200fc01f16ba2d0c0228b8703822b640e18b79008e00fc343849b05d21244244818b0a560b345b98c0515f6151c5bf849103161224343849b05d214ac1668b7303822b640e18b79008e14d4342868300be2e0c021819d03ea0e545be86490865017e28980d516e9010e20f849103161224343849b05d214ac1668b7305ae1a0c171865b164a008c0218b770cce102c371404786e62c3c5b940458382007c56c8b5d007e2d0c0e18b7905ae0b8c61387210eaa0a743ce8045008e0da41bd837316ee2dcc5da841f1502174a023c0dd1706196c6678b24808b070c00f8b7916ba2d0c61387550f3a14d40e08ad903ea2df4022836906f60dcc2e98b7716e6102c5bd8b8316fe192c59c40458a222d745a18c270eaa) (q (ReplayFast.packedGroup 6 0x26ba0d5c3e7113a1ab444a4027804e0d620a2c10900b606ac0788395101e042405f84a507b60aac06586ef0de21bcc3a88145050a06140ff8828850b042405f84c9050e0c3c19a8183065a0eac3ff83810866055414242ab855602041438335075721943588870872b042445383ab05560a1c19a839487570424453805b0a1213fc20685b11152116c06586ef0de60eac35f84c9061a22ac34c8abf018d103608488a7047e0e5644586b1116106ae0e4805b021202fc0d5805105560e540658421114e103422d4421817e0f6c1ee88b5081b08fc0c243958556042437786f307560e544408863058e20b21d5c8a71066219c2548ab4872b1bbc3798109033620a44d7883703ff0ca4113882510560226267808883370bd40cd41ab8322062c65b4109872a0422087c35d0355042608481770ffd04261ca8109021e0c4444b83ab1129043e0c786830602064405f809b066a0bac249803702e212ec276822714c630a40604109847e06a405f809b021207fc1558395062213fc007801b0a1620bc44b887f081a187c087888d01ee17ec5f8440d872a02fc04d810903fe222c0d48311055612ec44b85050a160e0c206889d0c82221c447862707ae2fda084c3950322062c18380a1021209cc19c87fe8213003c00d81088557108415541ff862212ec27f850b0b4607fc62386908847108c44282a3110511ce46188770e2221621cac311072911be41c86c110750ca609c86830651116e1ed83e5115110fe05486d28867206415387f888470aa4153887c884301f403f8866883f29cc365441d87d6015a13bc2b304ed078e099874d0e9e1cfc37981e31569106620c88c50d6e230a20cc6ab0d4a22fa103c117040d105e3808538882b13144f1440d89ae117c276404588be0112204c6a311350f9e36286b111790f7e35e86b111890ece03e814287571a9c44e4051899201421cac8190d562082142c2850ff1031e007801b018d0e2e350871881cf1c24073438388d632ea1b8c86f10d21ae443543698d722052194c329060231f2131c37107162312093c83f10721a84421411b91362254350889c820f12f465d4047820e0d6c023410786222072023c04705861ffa023c04706d2003c00d8177020d011e1b4817102ee1fd418884ff002a006c2858337066a098c63e811b0c420e0c0948047024e1fe21c5c6af1175011e0c68191008d0e0e236804486e31aec40a4045896e01121b7c4b708da13b21b4c311103a1ffc1adc6a510410c460db8471001e11b427f835285af123420b42ab90520204419409b801e006404c81b901350a2e28484ff0dce096418585b083ff12ec10a85a303fd049e14e81270fe90a0e363871a83fb2084352881c824f208409387ff06221f9c17a82830d4a20743738703100d049e3f382f504920a0c00d801505560c3c1948327024e208411e87eb09aa1fcc0c687cf14c603543bc80a90e2a300c5fe87cd03fa0a2c34e42ab84c631f4341881d1042003c3f380190d42205411c824301321fbc3e7807d15ed0a0e00d829d04c600541418127050a0ca463e82850d060aaa142c7f505461ffa141c01b001e0a740838263031a063c0c8828505060bac3fa82a3066a1ffa141cb2105062c6a142c28505461f9c3ff80f7100e1174155c23f104220743508814850b0a743fa4263801e006c09b829d020e0aac3fa801b002a04e41428127026e124c24c818d001e062c16b8b5b16a62d04591828b04c62e145c086650cce1b943f587e7022e03dc4058807088618344108383103a01b4352823d0ffd0b5e0c6818b05ae097459e828316a10b5e58f828316310aae3fc828585ba04e40c6801500360644142429d801e006c0c8818b04ea09cc3098108850f04dc341830d18f90a1614a85ef052d09fe151847284ef06bc5fd4271810201fc4fb426189ba0d742db420788a218a2101c67d095a1d0a0f9c4cf0ef1070e03e8bf9058d07061ae8a70837f13241ac84f3034e28220dbc4bb197506b6183869480af12bc07b805683571ef460c41a786161bf41038c890b361432088c547191215dc08841a58aee1524286419d8b7214520cbc2e30d060b5c00082730c41055e2678a1309cd04ae01886f906aa149c34c411b8002046c5aa8b5904c22c7208dc62304be098c59240ff81d21d3a079ca191349038e30a876681bb18f404340d5826a19fc19183b2819f1dfc17540c7899218340868156818b0be40d240ab8da60572043c2bb08b50216566814680ef23fc1ec83de80e31da43ca40678e1a139a032cc750ef1018e2d1835880c30c2c2d2869280bf0c2c0cb4057828e069c1fe4051861a055a024c2ff0091012e2628154809309341588276808f0c9414a404589ae13b2021cb69008301fc079403f89f214042d8403d99120d6425d817e806f12ec39740238c721102010caa70d462a9200fc6a11375001614a86850a9a0d6a000c1b70001000e5d08b8b07862c42000c1bf03860004001801f00862d9c0028021177e1cec390829d007e00f45df864908310086343849b05d212442448683031614ac57d82cd0a8e2e3c5dc8023176e07d42da83b50041008e248852b03161224343849b05d20b345c782d70d060b8c011836906e2174c5d4840b081a2eec59780cf04c21a2c4c3402395f6151c5dc84910a56062c244868709360ba41668b8f0c72) (ReplayFast.packedGroup 6 0xe8407183f8865305d441341b78d5e208a097c329103e04bc0db435b897613b2107c20f09d904be097847110361aac41143518bf6015a188c3110fa90cbe3f6816b0fd10ca614e812e863705ac41e431182d61f4a097c12f1001080e25a833f07f217dc40d412f82e204bc3f64041867a239c2598040825f04bc25d8202861f23ac186817a859b0cfc19e82bd102e12cc0d48745082e1fc215ec7e902ea1f42156c4110745052609a833f067a120438b815a818704d419f833d09021c5c385815d0186052214ac4b5096220d2097c81f104604bc65d84d50cfa04d419f833d094212e425e8481100a1fa43858b690fa205e414a429d8d4a208a14ac6a51001080e0978cba822f045c21387810e2e1b42097c135089611c4232846b101a206c40484d30406207c256812e8407134c09a833f06760a54212877b040612ac25788050fd20c3441186a711d6205a14ac62710450a2e2fb84ad07f104be19f833d0cfa17dc097878484070cf419f8203103e12ec3b983f90be617ec0d687f685070af414186bd0d861ac45654283857a0a0c54d86a9153d0a0e35186b5153909b618b867f03a60bbc141426380fe10fc3bc424f867a0cfc3a1424b8b32006211bc0550f65086625987a884271364672421192f2246c07b89b0841314842bc8018801f003c13641a5801e0692088c00f0221069e00781a6837f003c0df41fd801e0fba0f3c00f0599048600781208357003c1ce419d801e23ea0c8c00f0d01054e0078152831f003c2fc418b801e17c2094c00f0759049e007824a823f003c3644109801e047a04dc00f0af9011e0078650807b003c2ca4027801e190a00ec00f191d006e00782ac8033003c2864015803a003e00c850909fe00540c8800f0b5e08dc084400f8322006434180d3001e009c023801b0079011e19a833718f900f6284850509fe142c0d580471125009e00780190322034c28485050926324c11485cc801f064400a80190a1213fc00785b106a20d541458237030200f200ac0270032035c00a8cf1098a07f400a801901ae33c426280270135005600c802709fe003c1aa8015098207f404dc24303390056013819103fa10ac00a4027803213fc0078b6101ae33c40948350802b006406b809b002a009a04dc18f0316026a013c35903ce22544458865004e049c5e741e78a12141427f850b0356011e45c86af0e3100f60d588f0802b00641ac816f09b20c4425d803d09da0b3c183830b041208a40f38015008d082644588a90d8222aa023c1e7008e11bc1e0886b0d8221b20fec2110a12141427f850b11720e2c45b4191848200620c6c0830eba14e2094c18106a9006e262839109b213ec18883c9093e0dfc075840308e900560c68015003606441508423052e0a5421c812883cf22544178865018a21ca093c89511260f64445404786260c54424402790ca20bc041888a8033086409385c7053a08bc0138505002a0674104801907960c6c0f34019804e049c10c822f053a08240ce804703fa227411288650fae171c187884b0a0a003c0c780150032028c109875b0e1e1bcc365882f049e098c524831b88e2119c1b341fd804e07f2187c18d031e0cbc58a42c589ae119c10a429d804e207210cc0270212089c093c1270432009c08441278466049a10cc235024d06761628a5c824f009c18d819d024e05dc11f806904230da446286ad1175049e013819d06720cdc187833506361424282800f0032026419481270b9a084463e821910de231445d807d0b7a2c0a10cc32906360a741b480688423009c27f8509065216bc007801901320c6c282850b0272009410c8211053a0dc4034858b0d4622f2194c23f03390a760ce8339066e0c6c0b8829d065221b4239839310750ca634f8820861f21e443d86a30d3e21d41878876842321e4437883f10ba01f40548af0833b009c0ce81fd11350676122831b004e0b14104819d1499082620c88970d3e22720cec329031a003c00a818b0ada011c16081cf06b6219444e81d3033a05ac417806d0d9611c438382110e52046c445419d8642074c284850509fe142c10c884b01521c4438787130e4e1cc408d8209033a222a194c8730d4a21ea0ffc4b703fd0c6e01387e306361f5c35287e48637009c3f18339066e1f94351869f0fba1f7c187c177053b0a740234027804e1f3a162c3df08122272155c3ed08c613741b18022850f12dc65d4285895e03dc1fe426d8982183412c859d0b261a5433982d10ac626342864263980e32ea108c215041f136c0bd4207861a295a0ffc46b09d907de35886a313550276247809c832f1a140cb41998636081a0c0c4b7070505f62ee851882970be40a5412d863204b2098c7530261054e26e8198828b083c108411b85f61a5a06fc68301bd0426131811a818f17cc13f409b861607da013c109017e1a0c013830b013631f4119818081370cd4013830b021202fc0c7818b028a16940fb83590135027624a83b90881009e05f800f0032009c04c8287066a02fc0078019004e027404c815311d604240a240278212009c06382b7028b06ac03440c7821202fc1948335050e05f2013c0bf0d06142427f8145004e0c04194833518fa122c21585b1045e298c0604027804e04245554027828a14240c6818b03fe0a1c1868051065a009c0e784f304da031c16241ff8212))))) (q (q (q (ReplayFast.packedGroup 6 0xb944d1822f06350b964d182e5063625a446d8171127202a40bb892113be1d6c38786f30d9608e44a9431b8636277a1c1c40312050df60fd84f486e311c45a340db895a17f406d4341868213d21b4c3d717d9046e0e9811a86ab1814308818e869f31bc0e343438da61d6a1a0c0bd03f50cfe2388cba828302a406486ed0dde31d43b281410ef10cf61898a5486771ac455c432f95161ab4544432993ba1a8c4ef42e585ca277a096c2fb02590c6e35089d885cb0b944eb412d83a604b2172c6a313b9099e2c2818c81c717cc2c2826701c613ba15bc4c50b5a33c2145c00d07e90a1e236821484c311b41434203861606e41a68a150a4e1a4a020c0410406208c354881a8083010410188230d46207a020c2610e16208c0208203095204cc19f833d0cfe1334240426185161174404882304061ab440b8041040612a419e833f099a04cc33f87450ec6051c1458a4704c2139440283a10b0a072c3fb4261948e010410184a9067a0cfc26681330cfe1d143b883f90be6018440280410a721fc2007c25908c6003c2ce8593049f18e431a801883bb077409042078b561a620a4c35d07222b42071c07901e20142021c4df026e0e44130849f06860fcc0c540418082010c40840df89be04240b240438fd2010c07180df1046207c18684c902921fb40b482068293202422b880309460adc266867f089604d41918149049e044c387875b09ba0d74051844305ca0f4215bc2b710110bf6031806c85cb044422242cd8116024c00a412b86ca29c206fc0df01c615fc40f40df81c6208c06f86a91181037e02182cd10460b94266867f067e0cf406f88ad094a1ac42728359113216140b483a110b604ac3b142e58d52208a166c81b08a6203215bc44d10190ab61af803c852b0bdc1a0818e8087208c10186a30085030e52381828087208c10187e90516207c0b482950086214c22e86a910b5010e19884cd067e128c27985f307f21dcc3c984e701860f6c0214295852a291c3568816852b201409a84cd0cfe0cfc19e84a50e8a1aa43b8879109e6139c2f983db07f205cc3ec845d0fc10a2e4118203040f1ac4400401b8c7e006a101c041102106de1c38448825f01442648461040d04ae09a874481fb149c36e40e38d46208a061c851109a05cc52387d507ca215a036c30d099204ac028803501fa0d542918206809319bc34a404382d205cc3ea4041855a05dc02080490fd1010602083f7008604bc03688028093208c02084af0266038c1568043067e0cf433f84810e8a1c2c3b8814707f60fe407885f3101a1fdc02480c281c7010c07184d509a622ca071c2ad02e2010c42a84d110c1030e33f8133018618bc3fd40418082208a061c33f06760c6a020c04110020bf415680e31036202422e846d027e05c40bc80c309f60a52061c1b7026619fc19f833d01861344240870b103e2da43e840e3855a038c402869f0d4e207c523881681c704cc259828b01c6080c09984b302e20a2a071c12f01c61154401428b80860104097888911221154071420382f2030a071c67f067e0cec19e84d10c4e1df2061c67f008604bc44f885501861f6a021c0430fa205e41564043856e2014021845f10120b94156804308ce112c07184ab06521ddc0bb828b04060b32145c841051620f2194c2e5055a0cf43b483a300fe0bf60bb87e881c712ac156804308960cfc19e8447006e16142f980e285cb04bc40182b707ae201215bc04308be0adc40442bd8b4e13d215bc04308ce0adc40d869f10450ade021846710360af4166881f0eee1d841568043089604bc523833b1006205c1f182b6859b12bc156804308960cfc1fc85f3006e207a15ec2bd0fd10a2e19f828a857b05dc15642b78aae0df2156c0411001010e02080431001030e1eb84d509660ab2021c1b709ae04bc0bb804309da05e425084bb02e20adc3e883d7109e228c45283af09aa0c8c17e80c2856f0ca44184043808605e43e84043836e135c0b88042855b0cfc19e813300fe0ab2021c39b06b60a5415b88450086231a15bc39b052a0cfc19e867f0fd204cc03f83a30ec61db43a2870b09aa071c42f4043867a010a14ec339039d0a5614a8841096622ba0dbc4fb1009010602081b71009083e279830d05c906de1078817072212e426c81b70c9204bc35b8215056e117c40f868305390ade09782b7103d0a7623a881f11d6168c16a81190d21083e36081b6822f134c08b41b78082201410781b7103611b414e812f056d0a7614e881e856f12e42d182b70d2200c463c420f89f6010440241b7836e205a083c4d9050202ec28a85b70b9610dc27d406d9012113c4064041820e01b4198812f02d605bc02088a5041e12ec35288a280831f4402087e8820f208c15e806d020d0af63da80bf0fda135415e81330cfe06dc16686a5103d0ca61eb87d280db01b4411431b849e14ba020c3d700810c461a7834d00122982036c06d0d4a1aac18d832f06d2119c1b8831102de0ca21b8c67f067e0cf409984b30a721f44380816f0e8a134442a4369836e207c3e88817035205bc423432f80da0cbc09783d710050cbe020832e863704bc42d88a102de1f841eb8041063501b633f84d50d561a94036880908da206a036c135089606dc19f833d09561d14380877107f217cc40b881f035213cc3f885390fd1013e027806c81c7) (ReplayFast.packedGroup 6 0x2b40e4845a805f0c8c017401b80360f9c18c401b803633f2017c35d09ba31d43e4815d02b6028c08987c30f7a16e455d84488037267c007801b07a60f6c0174027860e009c34a402f92c226b446a899d0cfe0c84059816704fa117c48c898b0266017c4a581d30a720be4380873f0d5209244d4815512ed006e007801b09c610dc1f3817e8047072c0aa8023181e121a00dc421005e137c1e983d914f62a6447b80b306ba048c3e183c90a8e027423486a91529003e01986b112e6006c01986b10d7a27cc35889430d62068c36289ed001e0fdc18989d5008e112c22b89bd0ad60d7417e845b071a0a8403080b8808f003c4ea84cf09ce1e443c98c750de6057405180e71312051c023892a8067006c01940ad87da13741ae8c1905ee0d14127818f18d5011e279809b0b86054a019c44109c60c644d686ad134e33f4279809b0306170c06981528037006c21f84410037006c01986b112e500ce00d84e30d6202b405b8459006606141ac84f30a421804122818f008e0d8c2b181b308dd00ce01988e4816f1b1435880b302ce09f405b89ed01ce106405cc313125627241e0895c816f08d44f640ad8346006e4b0868309be04e40978397074e0c341ac84f30a420f2c2c9847d065a049413e80b701721bdc00d838b015a063c023824f06c6158c0d9855288fb00cc46a43cb825e0e5c12243a7839a0e5e09780b302ce09f418c8397001e039c4cf89ad129624644c589a112ee19fc19081d3009d0e5e017847f074e03144d3431988fa26b2097c3cb061602cc13e812f046a00bc2468319135904be1e5823b086d006e264868307da00741cb81b7003604ba246ca690d5a29b2245c9450a72244a0f7c1ef09133214273447f93fa1ab44ff43a794521ab45154319816619fc18c86ad03ee269c0b386e7046a24644d0894b03a6013c4bb80e7839609440aa859d031e297a027c2f9026609240734033809e00cc1d3847d8d5226a21d3c04f13590c7625286ef0de21d943ca83a708fa139a019c04f08fe26b433f86a3063a138c4d58cf7006511fe22c894a8067267c4c589611232129404081d311ea0d644bb85850065013e02781a38d861ac44f8404f88b21ac435e89f309c627244ae8081149625cc0c288f506b210642c2853e80670924179847e805f2a0c3568a86805300a4027402b834600cc0178050805300a40154483981606920a9c6010c16054a240c8e308f31a8c472447388e61afc356890c88e7242c3548908872f1a1c1cb412386ba340c091446f8c72154a091c35d09ba1f0c22f87bd024510c646f86ad11c90086218802088c3286c3568a20814f029c23044098d5a1aa44f443fb943a1afc510406f8aee150403741d98812029e35183fa814b029c05281d888d711ac35f86a913d9036634184c101b111ae4f886ad13d111864f986b513e1117e1ae87b088b70e3433d4023890a120c011438d871a00b454740e58276039222cc2330795115625384a5138d019e267806703e5114e4b986a312e1113e4de86a31375048e09185cc888b138c14140858952115c0424443950a1a8c543444183ee26b21e5c235079510fe35e84398d6227ca219c43908650f2e1e581b908660f2c0dc84398d8a10ae35886bd15910f2e21c8437087210ac1e5843288731b0c36286b1158e1af435886c508560f2c564443388661a8c3568a9688672a6435c8a9e885710ac21981cc886f10dc35486ad152910de54c86bf153910ce6638a990d7201b454f442b8d621b144f64427831e0d8c672432f865e072a212c5a504b10a5623484dd06ba0a540a443b9877203aa211c13b0dfd081e185860b040d10361ed83e513850236206808d0029010e263804288430f941ed8a82881b103400a41bd837a0eda134c00104d10c76190831c8833266c1518988882f062c1f9838714e110461b18639088910363ba8c22805700ac028440993e211644ea43f789460fda1fdc6a913dd0fde2528aac87df0fbc51086b514450fbe35186a9143d0f461e389ed0d7227ca1e3c6a30d5a27aa1d7c9db0d52277a009c013001204321d5c33d047e0cf446d817700d20ea64ec86ad13bd0cf617283ab09760ebc0d4833d0b46018c348805d09b233c40828190867b0fbc19e817a872b03dc1b4433d87560ebc17281a907de268c204839504560fdc1e8833d12a60f0450586ab14190e561d583af07de236c17281a91346102426c84bb09da0e5418380a10d2a322423a86170c121614023818f06be2cc41e380bb071e0ea41fbcab10d562aba1d4c3f707f612ac1d4876d0e161cb447384ef13f1102617284d9097613b41308471142a33ec1fec60b0c0219b40c785e487f7281c0c68a5087df268c1f789df0d56276a1fbca330d5628c21f7c2e507cf15fc03643df8b32047a164c2a90522187437982c90e350f464ed82a912fd0f2e18586e6875f27644d186af13bd0eb6009836687570e8c4eb4191872210a40c843a393461ac44ef4071894a115c2738071052503a639382ed0626074c56e80e8832b161c0ca81ec865f16ac2cd8018856f0cbc36286b1156d025604a82b6873b0f740a0433d862e0cf21cac395010201fc4fa4395945a01f4501409981320df2172c9dd05ca1a944ef43938ada19d21c5c68518010a2e14583528083010427b431b80821e620ecc0410d9d04860ec812085cb)) (q (ReplayFast.packedGroup 6 0x1f2463a84b304d6260c18b867f097608a446f83810542052c15181d103aa075c4cb81af010e24f406e89d909a224f419581f9062e204c19f80bb136e08741eb85b90432032c34e803b0c4a18ac31680b104a61ba40ce850f0635021e0d7832b15261d6c08980a3010e0ec410e82d1022100fe135898312ae270c25d8683026e15fc2798359139e17cc3008585007e0824070817511bd0386255831705de020426c833f093e26dc1f483d705261d9c3b686150dae1cb41ff8207066502962048041808202944a5899f12c2031448c81d3135a05ac49982cb02ea2352052c3fb014a1abc4ae40a5814a01043578973018a24aa052c39b008212ec0b5857f02ea0cfc2c683a70d5e0e741e3897311ca12ac04081408083087c4cf894b0b1a097446a83dd0102010448c80e10a71010610f894b04ba23544cf808107ba16343fe84bb0d0604dc0b58933135a0d0c26c839b04d615fc279833f12ee0d644d085f30c1618044ce803f095616c410482930ae6127c3b3876d0eca0fa430a86f50e5a1ebc1fc83ff019607b40ca80f901ea096c1bd80a50bb616ec34d853d0081097610f899f1296163425d839b04d625dc0ba891909b20cfc4ce84ed07aa03ec23689a0843f0fec10f82290d5e25742c686af071624ac4728c150a71087e1cd826b09761a0c09b816b0afe13cc1ac85f30c02161401f820902ea1abc1e3839d12ba23944c4831509560f7404084d9093e0fa414987670eda185436b872d07fe0e04103c25d03d9069e10f828f061612ec341834d1386269c4b68313081209ac10381e10c1a260c64481a70be6273c17685850b361594255827f124a04dc0ba816b11be24f44f687110e1e31d43b2874d06660a8415184d9067e265c4db811f03660f5c33c829b0742119c1c78cda84ff051c13f8705132e185408f82bb0cf2112c233828507d62762204c3d913d90fee35789c887b3269c1e5c6ab13d10f1e49986af12850e9e1ea83dd11ad0d36147830b0976322434a852107361b9c1a6439d93421abc4ea434d867e0d321cdc39b13521a9c4d6439b8d5e0e5e36089f0865f12ac0a0428f851e0cbc17e438b8716020403f8910871b0314493438b9192020c466432f865e0e2c4e186a113910e2e0bb838b071a05e41c588df065e24945b4870118ea27b43888393844e25b21c6c17112790e2e19781790d4205dc2c488e512560f745b4807f01c10d164b9839d11c90cbe4f989eb138e05e4471817112820cbc1138970865f0f7426a826302ee24a2181c16b126d0bf615289ad13da0bde35d89f2854b0a9435086af13550a964d386a513d509de1aa85e484e3090c5c8420b85de0c4c19941db8166297a0d0c60f03960ad42ce8593023e0e4a097c11f0ce904861818139065a0ad4126820b158209d40ed81a1025e047c09041e58e2a1f3439c41dd83ba0f3a090c1210bd1014603c8050801f0794007826f84de1b1435689ac84df27b435889a6801f089c007424f92ae1ab44ae41e58456003a0e1c31903861b0c4f841c38d521ac44d4412583ee10fc4d640dd824a03720b9c9330d62250a0aec9590a72249a0adc9570a72249202fc05f07f5021604286a90d5a28e20abc1570d461aa451e4051854a0142044c4e3086e1ccc36186c5158d017e3548460809f321c04e400f801e09bc017c9730d5a25b2011c96f0d5225ca007c02309461294007802f009e11744df404f8046129402786a91391013e25289c4805f1154011c02f1392008c017800f04de017c027808913da0314641408594761afc51f405f805e008c472404f88b22572011c271005e003c011816d1285008e00781c304ee013c017805f11ea008c49588f5099e056422e808502b6139a042c251089627b412780c50c720cbc4ae402382ba11a41ae802280bf09dc02781c3005e003c0b9831f099e11744f689d513120f640428147137a1c042348c7503ca017a13bc04f08d509c601789c88387013c1e841bf8a72020c5fc417382e624aa0abca3f0d6a2902017c6ad005e09bc4e1407782661c242cb404f8486003a017c3210d5a19fc007826f005e11641e3815702d2102422e82c300ee237c4e78957124a074c51b80ad0146161413e81cb132e013c4c1407780ee0d74234856f08b5055e137802f08b21ab446f893d0112255a017c26f099a1ab4007827104ee11740ab846902da05cc1ae8023139e24f44928983005e1c040a34157801e09c413b845d04de0c8426686ad038613740b68173139e26dc49e892507a6055c273808502261e4c4c186f304a2055429c848512ae06fc197427784de0f1a138c40904df08fc007426980ea31ac37b424f8c1e0afc33b41e3937a115c4ea41c389c623f20adc4dd0f261bcc3c88c751286275449584cf063e14e40a3815b12ba2624089825102aa0cbc24281bf86c618e4224415d87a60f64551415384e223a404188ec80370f641ed88de801f006c00786b1139103be09d80ee801f0e6c0074131878a120a097c26f04d1048e1958276821f0be40f140e785de04c205bc09b037d02b617c81c2813b12a4273400f801e0f4c00d86b1137a0274023801b001e1ac41ec89ec813b068c00d405f8f86048c2a3810e80670c4c18b8a4e8037006c221800f0066006c1e98a7d0d4629fa019c05f08d200cc00d843280bf006c222404788d200ce1ae856b11f2) (q (ReplayFast.packedGroup 6 0xc8435181f7138e0bfc11c82bf07b601fc4ad8ab505f2074c03b86f30106091c3c98193013a09d43098a1682b727244d689f3047225742c780ac810b021435486ad02b60c1c26281b9042e23ac0aa8a390b0a02b4239415b810a1a8c471808507a2029c35183210cfe12a40b382f903a60b1c03e80770e0e091c39481e90326056c4d5417587c2139a0adc2ff057e09d4139815b0879059e35181f70472256a0adc56b0c0a0d5467382ad0bc902160ad8307098a06e410b88eb02aa161423980ad0109056e4d6823f07a1052e17182748287113435689ce828311344ea411b92ce11344b440ff8542082a07cc0f9034502b60e980ac81f718dc30140f98d7a0cc413786b10872262407ac8f5120a012c0e5897312ba24ac13389c881d3062c0748c930b6e167c0d240e9898e137c1c8818b19e20f241b282cc81c70b4414f403f848200fa028c051003100fe294803e81c31bcc55a814308f603a206ec3a51825033e5088538818f0fac2288350818b1a8435389ee81730e6c1ec40b1933218bc4ee409b98961de2014c09b005102964af85fd12cd021e0b8892e80db25bc313896880af03744d54051865606bc15d811f04a501060f286d0807717f402b4029807608d4014403382d624aa014c03b045600a2015c02b0d561a944f7402b93e21adc4f94029808200ec0638029133e27240288029129e23644cf8965139200cc015891d00fa04cc04f867f03a61aac4e2826b04c225ec4df810b010e12bc07b898f02960aec5f5402b8056014635289c6805723641ac8585060619fc4a782ef03a604d4054871101aa1c3c63a87150e4e1d3407386ab04f6082c4c789c504ae06844bd4029805225844a28973119e02043528971097600ac04f86ab12de09ac4af891304c20cfc4b3810b072a258a015c02b07ce25ba015c9610d5625ca014c029129626b446a81d3005626ac17d858f023606fc392891918ea05ac3888932805723544a584d901020c8433f81d3097613b4225802b013e2464259853905f206fc04180770e0a161430a8c890d220c1c2f9897704b601440ff840f06d22672028c919096610044d0402b92961364040813f0eae02a41a183d7133a07fc0364029805200ac07180e0805712f407080cf0b1e1a94472808102361cac19f876b0f7e26f2014c029013e0e2c015895d12b6233448884bb0d5625641358261067e251c4a8810b072a2532015c02907160c4c0e9802b00a227cc494867f031a0f0405886ab0b0a0a844c389ef04c2289c1b8856b04ed014625d838b1976014419f80a50b0a0ff434840a5831a13bc483891a80a312ec0e9831300a219fc3558927031a02c42c28c8b1309014649589f101720634154858519162622015c1d30626238c46488e5097612cc0c683c10cfe16140a58c89060e2342014c16b097a00a44ae895b125a233438883590e1e16143b287731976112c35589590afe0cfc2338951129a0eac25587bf07d60142014c4bd0052020401580a512820d642c284ef067e1cac3c18934814b02a404084bd062632ec19f846707561d7c269870f01561c9c1eb84ef178a26ea015c4bd014a32ec040802b13de27c41ac87110b0a264a015c02b0b0a0d64062402b8152020427786ab0e4a1cac63a86d50ebe032419e83d708ca26f2014c4bd11c62394465835909e604d42ce859309b213b435588e104d602dc19f866f0cce19b4468802b0b86021c46981b3039e00a42a940e38b1e0634352892a81c31a944ae40dd93521a7c4d640cf8d6e1a944f840c7848200ea062c6ab13e5029649f86ab12850106020809b847e00ea041c083175614e2020c041045600ea020c96b00822aa2030c3130546092407f820a80831f144d289c10076010404d899500c2279c33f80a503a60bbc18982a3049202c410589230e9e0d6427987270e6a038a04dc9a5013623cc11d81848137279c33f8313034225544c081d30162248c04d835902ce140c27c85630c76161446e808115ca1cac0c7876b0f7e26d40d98a42816312cc041814b078101864aa890511e6109403089811246031c4e640a5930223d40e582671245021e151824904d9010601d8241030500ee01d8529007600fe4f0828d134900ee147803b008208840bb803f138624944b689ed0966111c01b85f30b0a12ec0b88179127a237c388807f0e1e1bcc3b287730336260c05089cf0f7e26dc65d8465089627641f583f8807f00fc25d833f088e00fc22e8a14807f00fc0bc817700820884223858502e2021c49588e5128612cc03f8344810f0104110817702f205c404383dd014a1a9c49f40a589aa1a9c493826312dd021e35388e08083111c2c280411386255c113896d03a605dc49282f9037d010622380370a4216c42bd857706021a0c020826b08ba089c0bb810b010e253c4b289c9123a25ec4df81d30b7a0c8433f813305f2051c07b8701166a0cd4067408784d611740858179013e0e2c043894512ba24444a389510b7a03dc5f740878716117413584470b0a12ec19f83a7010e03144af80fb12cd021e22e84470b0a244c48f890f065e2322020c03f044e05dc02086a712e624ac062895c808325641c6896e807f272435389c480770a3c0d3804112ae269c4e189ed0cfe0c5c052826b130600fc492815b159e12cc38087070de61bc43a7803b12da074c0a5820a8077) (ReplayFast.packedGroup 6 0x1bec3af404b801e01a44774023801e01a2010c3911941006e024829a801f012c00786b100362622007c01b12ee013c03b800f003602ba007c04b004601c4523801b00ce117402f8931001e25ec010897d032625fc1ed822502d211344a3809d1229019e00d80b28047012c0388a470036017c007898912f625fc35483db094a261422e897d089a019c117802280e3012c00d808480bf006c02788d0803701c400d826e805f0aec097401b80be02b406a811f02b605b40dc816900360884017405f823e02b40ad8169044e00bc02f801b894601c4027800f0036050c0c283a880bf047c05b80d5044e00bc05681690586056c251835909e6148422e80710b3202041f286ad1286059c03385b903c6052402f408193da24f438883a5010102b606a8301044e08cc08f8071024a056c0b6802f015a161456182170be6003c0ab83a8805f01c4017416d80e2093a0adc0b701aa1174038815a824b01c449286ad1255047e038804f0861035603883d0816f01c4235408181520c8417981d301aa091c1248997040a0c9408f8bf480e305cc0c68071044a05fa038c18d024a05cc027818300c60d6400785850b2605b40e18193016e15fc2e281950d6227244ea805f07b60204038831d137a294c06441958b8a138c4cf89a1010201c44ce842f1661060e0c681828327132c26689de824b04940c6c22f02e7013c22c8172830b11340334173830a1ac40b9897282bb0a8c0ae418582e608fc4b04173847e05cc0bfc94b0d6225720b9c18502fe08fc0b9804f03a6064c358818d0afe018c1ac83f7001e27242c2833d00be0f6c04084cb09122b920c9c1d302e60bcc0c2817f047e06342bf806306b228bc007899f0b0a168450c83db010207ba0c6c23f0249061611f8183809e07320bfc23f038505d6144819082e708fc0b6c04f11aa1ac4472416783e602a418f80dc82bb0bb4548415b939e1ab44ea40c793d2031c4e7404f847a013a0abc44d083900ee1f5803a8287302449e404f848209ba010c021009e24c20a0c2f504c9011e14a80468037006c014402184aa008208dc139082d03d626e81b681e70bc416440cf88460b32053cd0502621ef2044c4c50cce101c1ef869080970954025408387220aba025c0210096088c03bc459009703cc025800f011209540108083045e049447a81a102e60e8c03b86b1139225744cd80cf1255017e0a089de809703cc02f804b04aa029c01040f387a211ac04482550042138c137822d172103a617c8bf91569029e1178124813b03a404e408984aa0084044823102da09ba044c08304aa008404488f502d20492044c4e3044e0612041c255004211ac0d1822f0631017e2358949014d006e00d840d11b100860278021047e017c1e884e3047a2e4202fc23f08d5008602f80210d861af435889f101ea27ca010c05f0042013c04189a9088201de4a4890511ea06844cf894b123210ec03b40838d5226b202fc433009e138c02f817e80ef24cc368898a80bf13240aa80888043017c0108083009e0ca42718271075d017e1d480218106017c0108243028500860418143001e291c01180210236029a010c00f004211e452388e28043003c5238021094e128c4e94021899e1de463a87910e261cc422c800f00420a5422780f300ee078c35189d2804302a4007831f02ae076460980f30b720524010414387a2003c025846a81f3160c00c405f809e017c07c86a3128503e6007804b1281017e041804f00be003c523804f07dd020e011808302b605744d180f902ce24840a183070c1e2414349826712a5059e47a814281f303e40ad89a30d622ac20aec15b02ba1b0c4ed415d9346056e07c800e82871af419d40f98106252421f80f882370e4426e825107da12fc1558347007a00640c7878e81f303e435189ac81f325244d540f387c2019a041c08901062764007804b0856269a041c2b7001e012c362808280ef115c0ba407187a601c2011c95f009e138c011807701e625b4138845281e71ab44b940778046258436286b10d7a25b407a8970809f01dc027802e81d3321c163407781d205b403b40e9809e01dc4af80e9001e25944678973094a0f6c26681690d4625c4050811b09ce08e43c986f3091503a6523845280ef013c07c8960809f013c0b6807701f225da027c04f00ee02ce4c286a91311013e03b804f015f26243568982809f03e403b8977047203e403b8977015e1174523800f12f605a4500897f11a2251c48a897d07b6132c2cb844d009d02be03b8085930e1a8c4c440838d7226aa03bc077010605a449586ad047e2492041c0f900ee24644d681f711ea0c6203fc4df01d101de07c84e300ee01fc050816d06320554262800f04de16844d180f3135a26841f581a1131618bc05981db0f6216e41ab80af0e7101fe0b681f702da26b203bc0f9010a01dc47288d50d5a08fc46f407780ee01fc04184cd0d52050c48281cb0b0a08fc056894a8287028400784a9027e26a44e589c507b6139c3c986f304660572041c0a1001e12a44e489df135a0f6c265814109ce1e4c37985390466257203fc0a1001e12a4206846b04de183c0e582bf0b0a02b404184cd0d5a270c4ec8957028601fa041c00f095227244ef895d0996050403fc1f509ce09e43c980f10de6240203bc00f05ca132c24080a707a2003c254815b0cfe)))) (q (q (ReplayFast.packedGroup 6 0x24ac4f9834f028e007a032c11b11ca03540bb892b05f201f407489f3088e05c42c28943073e1d2403240e983a612d42c580e8823705e406a403d93be04fc4a184d301aa05dc4958029037208844f988e51286173c06a802912e61de438786f3038e00f403c84fb13e213d405280bd0235051e01480d5097200f419f89f0827f05c406a412f8052015c26284fb067e11b4096c20f02f5015e014844708ba05c40bb8179044e06e4262808b067e0414052402b8056015a095cbe518b6038c628412782f2003a08dc46d08e207ea086c09f06fe1eda084cc930bbe13d2039c1df00e60eda082cbd90681040e232835d19f1040623882148103169c04040f98a92332a07ac5850bc604a439b849c803f0f8c00f40ef86ee007a072c373003d038e1b6801e81bf0dac00f40d986f6007a067c379003d01761ba801e807f00fc0ae402780c6017200ec01d004d021e043815c815b09ac0ae403d8d4e00f2042c4eb0109029e2a280a1810a0d9a02fc0a7033a341200ec01d0976017a041c5230c0d01b626c8082803f037c00f899c80cb0be403e8597073e11dc0328724803f02844bc89bd019e235c072891b00da051c4d88029015a007c4db8a471376071c3658079129a1a7c2d389b90f720dba00fc01f08ba0362050c0cf014201b407180e5123600a44d888d703720a444a640e3814226ec4de80e5123601b44d888d7052225343508239136d0286072891b00da038c0788b57014226ea071c0ad096e0284077861308da0b5a036c9bd015a038c25d806d02aa26e43538029148e26da036c06d12f103be07a89ba81c71c0463a80ad02e224d406788d7137a1c444b1822f01dd01b603680e301df26dc4dd86a11379038e071870118ea02b40b88935137a1d6c05180ad060200a40d585150a921eda071c06d137a03644db406d80da03bc05689bd0d3e038a067c179015901b607780ad04aa1c1430a80cf00da039448d84b5136226cc2fe83eb07fd01b6056806d01de03d64dc869f137903be09f89ba81cb02b40bb899d01bf037c4de40e384c226e202ec1a90b46017420a84bb09b205d2070c09f19e2056c28a40df8d5e26dc06f808b0d5626e206fc6a51375036635389b8819f05dc108409388361eda045c0290116168c04985e48167291c187401b81c6006a049c5630ace022c20a88eb0c020b4c07c408b81161054014408b8c02182c0c7407f86b22b0c67d816c80d3174c55e40678cfa04b2023c0b7013a02bc014804700c602ca023c029148e04ba021c13305da01f4070403d8d6627ca00ec4bb001d006625c839100cd004e3418068800300a401a804302e6137c09c8391098e000424f801307e200f45eb400182e6131c1c880350002137c24b86851932022c049810901de01fa009c0350b8617040b984c70722137c09c8423093e0fc400c834b00fd0006023800105be057400e801302e600a426f81390722131c06781bc808f010c04e8047004500d6011809c800300d40ae801d038a004c0218173013a02fc26f81391712043408280df050205340a8814f01b211a465a8001093e03941c380f5077a09a431c86690c6a008c09385e48003000408084490c7a19ac33481b5039d04061b1809118da00a206cc15d020a00745c480430822070408d809118da083200ec04302e6137c09c83ed0986118c0818101029a062c00e80df07320b9c209401d820604040c5814d07da0b6c0b0841302560072021c02902e605a409c80d902fe010c341828281b30e4406c828282ff05cc0b4820f050505ce04e8023047e05b201ec59f084e00f20b6c9af0139059e08f86a501a90276007809c82bb003c02fc05f0139055e35388de82a716a4125414b935625dc2fe89a082930d941b08474828310d41bf8ce2826303ac182410f854609240a084af021e0572082c3ed07e60432043c4bb035901b61628028809711c41ad4025844e08fc11e804b044e021c113802512e2089c4b984bb088e00dc0ac823d046608fc113832309aa00a427d8177014a028c05e8bd90eb61c5420587cd06fa0cfc232837f042616e4036869c814b0e4426c87b702620f32012c233044e00944a2409f820a13d2012c177044e08f44678227047e08cc11e81530d661a842c58339004a027c489807d014a138204fc58b0d1225bc23684fb0b66027c4fd8a45149e05245f984e104be283a012c227047e08cc11e81530d6605c419c8337004a09844b7402589b21a2401285b309f6059c2d9839102ae303c0c440258b1600940b6809f17b2004425c84fb0a2a1edc1bf87cb006231e42e9814b077105b627a802882cf2ffc109851506fe0d020adc0110f961eda0abc4f90db5054e11f839281bb0c7c05480dd0ebd05260a9807d1409050e27d8028827f291c014412f827e26ba01fc683060e0f3c19684db027209ac25d824d0a0e14042bd85810c82296430c8cdb05660a62007c00f007d0496007893a823f003c4d240d5801e279a05bc00f13c102ce0078922815f003c4f240ad801e26d204ec00f11b901de17c83b280e302d40bd406980ee01c403440918d0a1a1c00c4029801e00a2042c3bb01d5020604884f480ef01dc04086bb0d4a2b1a040ca950d422a7203bcac515961abc54d40718d6e1acc34f8a9880d301a435386ab152d01a654f86c11591019e26c849e80bf003c0f8404f8626) (ReplayFast.packedGroup 6 0x255c27d801d134e001c18b867f0b72012c051804d12da152c0308c13132e1cc414b875101fd013605d8070809700a42d485990d0600744d38007062e19fc05b839109b212e43db80a503fa147c2a489cf13b2043c0638051132d006e01485a9016e0e4426c801d0972006c01f804b0f6e02940d28429027204dc114817a809700fc347802903721a0c05b84fb003a01d402580430031012e00e89a7000e02dc24c84050bda0bac07683f508ce0f2a01fc0290b521a0c05b84fb0722136400e84b91926084c0218019085202140a9835f007d010e09c81370e7900fe05b802909f61014145401b805216a40dc89570d0602dc27d844b000e0e4426c84b905ba0064214811907d21b340a9805f0146058c49e875b0e261cc401f821306ae10b41af805913b211d408b801b132d00fe051801d134e001c18b85b90436304c4b6401d816e00a427d80b709d2112c0038043127a0c8c00e89d909a202dc0bb8925005205e446f803b12ae00fc0c08101139e031c4f4819907d612bc4c18627132e080401e824d0562044c4b68145181900fe021893d016e00a40bc88df02ee00ec4ab8007064600744ec8925097203842c2803f13d6107c365803312da1c04385846d064e31d43e389cf0dd62a4c36880db0146044c4cb89830f6e0ae402c8afe807f02dc00e80570e4600da00ec007016e05dc492802902f2010c01f88df007624f4078895700ee1c0463a87110eb625b405187b70a2a13ec1b185c9008a119c085801d006500fe01f89cf000e02dc0bb8925095e00a425c817911be010c49e803b09aa0c8c4ab803d0b2e25b43808c750f921d6c05187b70a2a040c27d83630b9216e4233869d13d200cc3278683006e00741dc851b130603dc596404382e202da01fc045016d00ee0038029037208cc1524033800e0314026869f13d5009648b8991133200ec4ba4007808600cc01f80a300ce239406a80071286136c014802513e605ac02581b912560aec031895d0f5212bc4ea846d01f6096430686770c76054a012c0251312010c06a80071286136c01482c5042a0a1c0b589df0896275401d892a804b010c003894300660cb401f806701aa136c01289ad005205ac05682b513e61aec4f6821502be33ac09486670242027a021c02513e200ac01f80071286010c05d8972808700944d6806711ca001c4a180d502d624ac01486c1037227b44ae894901d2262410580430e9d018e03388e501aa00a400f802713d900ce01f8007128602ec4cd803f0146019c4728025135a25cc031803313da007c034892b00d6257401289ad00521aec0dc89f280d704cc03e87a9019211ec36a80e680d3001c4a1816b01a900ce003894301aa00cc03489f30cfa25cc4cd803f0146019c4728025135a04cc11a895d0d9631cc073406981aa00a4033802680c700944d6806711ca0354003894309b600a4034810113e201e40d4894900c625740ff8989125603cc4ea4069819a27b201fc025135a01a44f682f701aa00a403d806d0542001c4a184db004a26b4341804b13e20a9c154899b13120cb413e824d060e06c40b2811d00d600fc04a808c80d7093409181af03ba2b040358543033d00fe0038943004a26b4036807b0052035426d804b13e20a9c4cd832d0d060aa44c4824d02720c1c175827d00d212e401f80a500e501ee03489ed00ce03540038943004a26b40b5807b04fa1aec4f98029097206e408380a501c101ee01289ad00d227b4036899b08320a9c4f880ad05ed01a603682a101aa001c4a184db005203a44f9807b01020b1410a828702d6277c22589d5125600ec4c4809102ca0b64167806881230354003894309b600a4040821500f601b41508139097202441c28ca9032219d2048c0290f6e0352040c07b00da035401482a1000e250c26d8025135a27c415382a913362624196827d049a024c0b2407b80da03a406a8029000e250c26d810100f30094015406d81aa001c4a1816b125601b44f68025135a0bc403388e5000e250c06a8029004e1eec4f9897306260ccc3a786f30d96071c4ae8079057901b601480d50972001c4a1806d004a26b404d810680db173c003894301aa136c09c8029097213b464985b7014a13d4605854906fe00c4048838306a5019e003894302de0352003c029000e25740dc89f3005203540128159000e257403389ed0d7626b2033c081012e05ea027c4d901ae034c0844007804a26b403689f3000e1aec4f64007800e01b4012802b04c20352003c007045625ca003c025048200a406a806d13e626b447289d50d6e27c4162833d0ada12b4177813503a602a406e804f0ebe019c2dc82a10e1e266c2f287270f82161407a81eb0d1a01ec00340e9804a26b4014808b129227c4154898880db03a44b980d5005203f44f6806d004d03f6074897301fa08a447240fd804a26b406a8159017e03f2074c025135a056406a802901d2009c4f680fd825e0e5a074c0d5005203a42d1808e81d300a406a81f900c9033601480d5004a26b425c809b867e0e5a047c4fb0722136434184b909ea3224348808f019a0b5408c80fd0b6d019606980d7014a13d201ec09b0b2d009601e81f9004900f601e823f13d900f64b9811b11ca00a406a84b90b9e01944ae81b9007a04fc4a180a901d201e427a8c6d014a02f406a8147008a0d4a074c0d502ee)) (q (ReplayFast.packedGroup 6 0x3601d804b0006004c014839119e20084018818b0019004e00f835900550016014803f003233c40028012801f0114001802900ce0044009805901010036007800c802f006c00b402780360212012c01b0065008e007807a8027006c009402180b6108a00ec05b0229001e0608007001e000c470800f02ae006e0078003047e00a4013802a800300040a44019807e008200bc001003900360bd800580520ed4093801f005e01da001c02900ce0006002866b00ae19c400081c9001a008c001808b0cde006400d80df002e2f7200dc0010006003400280190ce2015c0e4866b0046022c3378be5002f001402f8061002d0066002866b00c2015c33881c90046022c337805f019e04ac00bc011000e0b0415d8017029500360308057000a19c400081c9011619ac02f8311000e00640fd8009001a00da001c057000a19c400081c9011619ac02f80070006008c006c69b001e0b94317800700be0044000808b000a018422582c1057601040288024800700a401f800700be00440308057000a19c40e4866b06ae00640fd800d00120c143e58069006e028c02183870d36000a00cc06100be015c043800700520044000808b000a19c42f2800f0b720f0c01c807d05be33fc020400180be0214014803f001e017c00880050cde015c03086830092018c03f84f305aa05ec000801900e20fd403a8503078a015403640178d4a02c2002c029000a015c00b800f006a012c002805700be006c028806d0bbe08d403c401b801e00d400d800500ae01842e9802d0456073c029806a805b018402b8035001e0014039822b017a01aa00bc02d002d00d602b80610112017c01a8085001e080c122403580ae022402f8061006a0214007812c806b015c038401b80ae01845128031006a15b4038801b00de019201ac06100ae02240028389011a023c5128031007a01b40328cef016a150401a85cc811f2894018817b041e0c24036817d00c90236002806a80b304dc09c800f02f50016046800500c2015c02c800500be018402b8311007e1ecc1b387cb0a0613e4034828b030e0e1c0cb8674811b017c03080570622022404687cb008601a2046c05700c2001402cc009187a289433a400580be018402b831100b232a40a0854d00120d4c0fd84fd000a01f41708646800b0b8c16f80048113017c0084023804631745f380e318a5021e66580f9062213e40348353001a1542042c01105f90206201801880fb019400c803106a613f427c83ad07e9008e0118bdf019e313a020c02b05760104352894100fa2772020c933134601044c5407d80822662026c05b0099015602a80a0802f03440354001802e000203dc105000101e60708000804f009c00040198032000203bc09f000101d6052800080e70df40004071820e0002036c213000101ae3db8000808b011400040698a2a0002033c4fb0001019627a800080c70784000406188da000202fc46700010176232800080b71364000405788e20002028c16b0001013e0b88000809b13b4000404b89d60002023c4bb000100fe25c8000807b13a4000403b8286000200dc001042614542a2823708ce006a01bc0010722136425c803b006e00fc5de8c5d177e03bc01e8c60807f00041c884d9097203640678ba518b22e9c01ec0eb07062aca01bc00100762f845f38aed15de017400c803717c6100c2338ab2807700041c884b9001a0d2401d8be117ce2bb4577805d003204c45f1403b80020e4425c803b177a31745df801901de04c4630403b80020e4425c80d9019e2e9462c8ba70262006201bc0010722136425c8aed15de2f8c1c183be806b000426c8101050e177451a84f48047037c0728be0803f05dc000401b8a3a15c2000c09d003e0494000801b0045007e01180d5003e02bc352823f023d007e0ac8029004602fc0614015827a04ec00a40018002004200dc5cf02ce011a007c127001e00a400d801d8172001a007c01d0452022c007806500510076003812700520a9400dc04f001d004611f8035005212e40bb84d9006e0dbc19f8179005e05c400d81050f6e14543e5800900220df200dc22f0035005e00b800d0131006e00d8037000e015c01484d902f20b942688177005e12e419f80e102e20dbc350801d128224a44ad89d3003e0c8c03e829101561c1c05186f10f6e1454065805902fa2fa402d829c806f00a401d84fb006e08fc0194037881600da01dc227005e05c40bc8177000e00a401e86a70d3e006c05982e511c62504494897112b600ec4e9403d93b624fc49388e112de27444ac803b89a212bc01e402f847e00ea00ec01d11c2001c02b86a111c500763538006803702dc01484d9097213ec017801b00a2007418684f3022200fa00ec029016e00bc00d84b909b213ec028804b0372255c003867f003a269c4928133009a1aac4b689e9015a02244c18061132d014634182170d220b5418383830cce17ac546404b8b5216641c884d909721edc28a81e705aa0442017c007003a0a9200dc029016e13ec25c81b900360d6427a808f0d22149c2058031021a0d4a00dc0290372255c34180b709f6001c33f84d9003a269c25c85990b52006c27981bb010e249416a89830266012c6498213009a01544b680610d56265c4f4833f014e00ba025c01b09e624940998087130602dc0dd82d5059e0b4401485990372) (q (ReplayFast.packedGroup 2 0x11c00b804c8007009c000c03b001e000c0008029004a0e4401f805d0d0616b42d4808303f60ed4107800b0012001400e851f01d60fc4036819d0046013c00b40058272001c02c822719c1000601d804b000a003c0068029072233c4035851f0062000400a400d80061a0c01240058006003424b82e90009) (ReplayFast.packedGroup 0 0x80110006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20919 : (runProg 6 (evenMask 217) (s20919,get4 s20919 0) p20919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h88 h98 h103 h104 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s20919 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4079 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1166,Z5158,Z1166,Z1166⟩,⟨(R Z2162 u34 34),(R Z7087 u104 104),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z2973⟩,⟨⟨Z263,Z4450,Z263,Z263⟩,⟨Z1362,Z5718,Z1362,Z1362⟩,(R u45 Z2312 45),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z492,Z4866,Z492,Z492⟩,⟨(R u93 Z1530 93),Z6084,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2511 113),Z3451⟩,⟨⟨(R u80 Z827 80),(R (R Z4986 u12 12) u76 76),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u98 Z1847 98),Z6522,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u113 Z2726 113),Z3724⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4118 u12 12) u76 76) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1229 88),(R Z5311 u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2199,Z7323,Z2199,Z2199⟩,Z2997⟩,⟨⟨Z299,Z4579,Z299,Z299⟩,⟨Z1413,Z5757,Z1413,Z1413⟩,Z2329,(R u64 Z3266 64)⟩,⟨⟨Z555,(R (R Z4915 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1568 29),Z6184,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2553 113),Z3505⟩,⟨⟨Z927,(R (R Z5005 u12 12) u76 76),Z927,Z927⟩,⟨(R Z1945 u34 34),(R Z6616 u104 104),(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2773,Z3795⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4183,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R Z5508 u127 127),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2236,(R Z7697 u104 104),Z2236,Z2236⟩,(R Z3046 u127 127)⟩,⟨⟨Z354,Z4723,Z354,Z354⟩,⟨(R u84 Z1454 84),(R Z5867 u127 127),(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u109 Z2361 109),(R u64 Z3282 64)⟩,⟨⟨Z688,(R (R Z4935 u12 12) u76 76),Z688,Z688⟩,⟨(R u98 Z1750 98),Z6250,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u113 Z2602 113),Z3591⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5024 u12 12) u76 76),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u103 Z2021 103),Z6674,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u103 Z2816 103),Z3874⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4251 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1323,Z5643,Z1323,Z1323⟩,⟨Z2270,Z7821,Z2270,Z2270⟩,(R u64 Z3070 64)⟩,⟨⟨Z429,(R (R Z4748 u12 12) u76 76),Z429,Z429⟩,⟨(R u93 Z1494 93),Z6004,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3357⟩,⟨⟨(R u80 Z756 80),(R (R Z4968 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u103 Z1798 103),(R Z6418 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R Z2654 u20 20),Z3656⟩,⟨⟨Z1095,(R (R Z5047 u12 12) u76 76),Z1095,Z1095⟩,⟨Z2048,(R Z6861 u104 104),Z2048,Z2048⟩,(R u88 Z2873 88),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4095 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1172 u24 24),Z5173,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2174,(R Z7137 u104 104),Z2174,Z2174⟩,Z2979⟩,⟨⟨Z270,Z4515,Z270,Z270⟩,⟨Z1375,Z5739,Z1375,Z1375⟩,(R u109 Z2316 109),Z3158⟩,⟨⟨(R Z507 u76 76),Z4898,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1534 93),Z6120,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2517 113),Z3456⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4990 u12 12) u76 76) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1858 98),(R Z6570 u104 104),(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2748,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4130,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z5460,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z2212,(R Z7371 u104 104),Z2212,Z2212⟩,Z3009⟩,⟨⟨Z308,Z4606,Z308,Z308⟩,⟨Z1426,(R Z5788 u127 127),Z1426,Z1426⟩,(R u45 Z2333 45),(R u64 Z3270 64)⟩,⟨⟨(R Z560 u76 76),(R (R Z4919 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1582 93),(R Z6204 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2557 113),Z3531⟩,⟨⟨(R Z957 u20 20),(R (R Z5009 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1949 u34 34),Z6632,(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z2777,Z3811⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4198,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),Z5527,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2241,Z7725,Z2241,Z2241⟩,Z3052⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4733 u12 12) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),(R Z5871 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2365 109),Z3319⟩,⟨⟨(R Z695 u16 16),(R (R Z4954 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u98 Z1756 98),Z6276,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u113 Z2613 113),Z3596⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R (R Z5028 u12 12) u76 76) u127 127),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6681,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u103 Z2829 103),Z3880⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4350,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1341,Z5659,Z1341,Z1341⟩,⟨Z2276,Z7846,Z2276,Z2276⟩,Z3086⟩,⟨⟨(R u65 Z446 65),(R Z4767 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1498 93),Z6016,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u80 Z2468 80),Z3384⟩,⟨⟨(R u80 Z806 80),(R (R Z4973 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1818,Z6430,Z1818,Z1818⟩,(R u84 Z2669 84),Z3675⟩,⟨⟨(R Z1116 u24 24),(R (R Z5051 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2083,Z6876,Z2083,Z2083⟩,Z2916,(R (R Z4051 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4103 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1181 88),Z5242,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u98 Z2179 98),(R Z7148 u104 104),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z2987⟩,⟨⟨Z289,Z4531,Z289,Z289⟩,⟨Z1403,Z5745,Z1403,Z1403⟩,(R u109 Z2320 109),(R Z3205 u128 128)⟩,⟨⟨(R Z511 u76 76),(R (R Z4906 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1554 29),(R Z6140 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2523 49),Z3463⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4995 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6582,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2755,Z3758⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4151,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u88 Z1237 88),Z5496,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2220,Z7390,Z2220,Z2220⟩,Z3021⟩,⟨⟨(R Z326 u39 39),(R Z4618 u127 127),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1440,(R Z5806 u127 127),Z1440,Z1440⟩,(R u45 Z2337 45),(R u64 Z3274 64)⟩,⟨⟨Z618,(R (R Z4924 u12 12) u76 76),Z618,Z618⟩,⟨Z1606,Z6214,Z1606,Z1606⟩,(R u49 Z2577 49),Z3540⟩,⟨⟨(R u84 Z970 84),(R (R Z5014 u12 12) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u98 Z1967 98),Z6644,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2783,Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4219,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z5566,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2245,Z7784,Z2245,Z2245⟩,(R u64 Z3058 64)⟩,⟨⟨(R u88 Z385 88),(R (R Z4738 u12 12) u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1485 93),Z5958,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2394 45),Z3333⟩,⟨⟨(R u80 Z710 80),(R (R Z4959 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6350,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u113 Z2617 113),Z3617⟩,⟨⟨Z1042,(R (R Z5039 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u103 Z2029 103),Z6692,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2841,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4366 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,Z5698,Z1353,Z1353⟩,Z2285,Z3098⟩,⟨⟨Z459,Z4827,Z459,Z459⟩,⟨(R u29 Z1503 29),Z6030,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2492 49),Z3395⟩,⟨⟨(R u80 Z813 80),(R (R Z4977 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1827,Z6444,Z1827,Z1827⟩,Z2675,Z3707⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z5055 u12 12) u76 76) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2121 109),Z6914,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2942,(R (R Z4063 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4110 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1190,(R Z5306 u127 127),Z1190,Z1190⟩,⟨Z2189,(R Z7180 u104 104),Z2189,Z2189⟩,Z2991⟩,⟨⟨Z294,Z4543,Z294,Z294⟩,⟨Z1409,(R Z5749 u127 127),Z1409,Z1409⟩,(R u109 Z2324 109),Z3209⟩,⟨⟨(R Z533 u12 12),(R (R Z4910 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1564 29),Z6170,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2549 113),Z3489⟩,⟨⟨(R Z906 u20 20),(R (R Z5000 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6596,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2768,Z3767⟩⟩,⟨⟨⟨Z88,Z4174,Z88,Z88⟩,⟨(R u88 Z1242 88),Z5503,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2225,(R Z7605 u104 104),Z2225,Z2225⟩,Z3033⟩,⟨⟨(R u103 Z344 103),(R Z4706 u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1446,(R Z5862 u127 127),Z1446,Z1446⟩,(R u109 Z2357 109),(R u64 Z3278 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4931 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6224,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R u49 Z2588 49),Z3581⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5018 u12 12) u76 76),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u103 Z2015 103),Z6660,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2787,Z3855⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4242,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1310,(R Z5580 u127 127),Z1310,Z1310⟩,⟨Z2254,(R Z7801 u104 104),Z2254,Z2254⟩,Z3062⟩,⟨⟨(R u88 (R u80 Z396 80) 88),(R (R Z4742 u12 12) u76 76),(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u93 Z1489 93),Z5988,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3351⟩,⟨⟨Z724,(R (R Z4963 u12 12) u76 76),Z724,Z724⟩,⟨(R Z1788 u39 39),Z6392,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2650 u20 20),Z3642⟩,⟨⟨(R u93 Z1076 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2044,Z6770,Z2044,Z2044⟩,(R u64 Z2857 64),Z4023⟩⟩,⟨⟨⟨Z247,Z4414,Z247,Z247⟩,⟨Z1357,(R Z5706 u127 127),Z1357,Z1357⟩,(R u45 Z2299 45),(R Z3103 u128 128)⟩,⟨⟨Z479,Z4856,Z479,Z479⟩,⟨(R u29 Z1508 29),Z6068,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2506 113),Z3413⟩,⟨⟨(R u80 Z823 80),(R (R Z4981 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1837,Z6512,Z1837,Z1837⟩,(R u113 Z2713 113),Z3715⟩,⟨⟨Z1148,Z5109,Z1148,Z1148⟩,⟨(R Z2157 u34 34),Z7029,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z2959,(R (R Z4074 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4083 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1167,Z5159,Z1167,Z1167⟩,⟨(R u98 Z2164 98),Z7096,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z2975⟩,⟨⟨Z267,Z4458,Z267,Z267⟩,⟨Z1368,Z5721,Z1368,Z1368⟩,(R u109 Z2313 109),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z503,Z4872,Z503,Z503⟩,⟨(R u93 Z1531 93),Z6088,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2512 113),Z3452⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4987 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u98 Z1848 98),Z6524,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2731,Z3729⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4119 u12 12) u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1230 88),(R Z5312 u127 127),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2209,(R Z7324 u104 104),Z2209,Z2209⟩,Z2998⟩,⟨⟨Z300,Z4583,Z300,Z300⟩,⟨Z1414,(R Z5785 u127 127),Z1414,Z1414⟩,(R u45 Z2330 45),(R u64 Z3267 64)⟩,⟨⟨Z556,(R (R Z4916 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1569 29),Z6190,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 (R u98 Z2554 98) 113),Z3506⟩,⟨⟨Z934,(R (R Z5006 u12 12) u76 76),Z934,Z934⟩,⟨(R Z1946 u34 34),(R Z6620 u104 104),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2774,Z3797⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4186 u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1247 88),Z5516,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2237,(R Z7705 u104 104),Z2237,Z2237⟩,(R Z3048 u127 127)⟩,⟨⟨Z357,(R Z4726 u127 127),Z357,Z357⟩,⟨(R u84 Z1457 84),(R Z5868 u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u109 Z2362 109),(R u64 Z3283 64)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4936 u12 12) u76 76) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u98 Z1751 98),Z6252,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u113 Z2603 113),Z3593⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5025 u12 12) u76 76),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u103 Z2022 103),Z6676,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u103 Z2819 103),Z3875⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4318,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1327,(R Z5646 u127 127),Z1327,Z1327⟩,⟨Z2271,Z7825,Z2271,Z2271⟩,Z3072⟩,⟨⟨(R u65 Z434 65),(R (R Z4749 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),Z6008,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2435,Z3359⟩,⟨⟨(R u80 Z758 80),(R (R Z4969 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u103 Z1808 103),(R Z6420 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2659,Z3671⟩,⟨⟨Z1101,(R (R Z5048 u12 12) u76 76),Z1101,Z1101⟩,⟨Z2049,Z6867,Z2049,Z2049⟩,(R u88 Z2879 88),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4098 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1175 88),Z5180,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u98 Z2176 98),(R Z7145 u104 104),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z2983⟩,⟨⟨Z282,Z4518,Z282,Z282⟩,⟨Z1380,(R Z5742 u127 127),Z1380,Z1380⟩,(R u109 Z2317 109),(R u64 Z3169 64)⟩,⟨⟨(R Z508 u76 76),(R Z4900 u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1535 93),Z6128,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2519 113),Z3458⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4991 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1859 98),(R Z6572 u104 104),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2749,Z3738⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4134,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z5463 u127 127),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2215,(R Z7372 u104 104),Z2215,Z2215⟩,Z3011⟩,⟨⟨Z314,Z4610,Z314,Z314⟩,⟨(R (R Z1437 u12 12) u20 20),Z5797,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,(R u45 Z2334 45),(R u64 Z3271 64)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4920 u12 12) u76 76) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),Z6208,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 (R u98 Z2558 98) 113),Z3533⟩,⟨⟨(R Z959 u20 20),(R (R Z5010 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1950 u34 34),Z6634,(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2778,Z3818⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4210,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1266 29),(R Z5531 u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2242,(R Z7770 u104 104),Z2242,Z2242⟩,Z3054⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4734 u12 12) u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),(R Z5872 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2383 45),Z3320⟩,⟨⟨Z696,(R (R Z4955 u12 12) u76 76),Z696,Z696⟩,⟨(R u98 Z1757 98),Z6280,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u113 Z2614 113),Z3613⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5036 u12 12) u76 76),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6682,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u103 Z2832 103),Z3881⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4354,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1347,Z5660,Z1347,Z1347⟩,Z2279,Z3088⟩,⟨⟨(R u65 Z447 65),Z4803,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),Z6020,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u80 Z2474 80),Z3385⟩,⟨⟨(R u80 Z807 80),(R (R Z4974 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1824,Z6432,Z1824,Z1824⟩,Z2671,Z3677⟩,⟨⟨(R Z1117 u24 24),(R (R Z5052 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z2084 45),Z6906,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2921 113),(R (R Z4054 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4105 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1182 88),Z5280,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u98 Z2180 98),(R Z7149 u104 104),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z2988⟩,⟨⟨Z291,Z4534,Z291,Z291⟩,⟨Z1406,(R Z5746 u127 127),Z1406,Z1406⟩,(R u109 Z2321 109),(R Z3206 u128 128)⟩,⟨⟨Z512,(R (R Z4907 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1555 29),Z6148,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2524 49),Z3464⟩,⟨⟨Z883,(R (R Z4996 u12 12) u76 76),Z883,Z883⟩,⟨(R u109 Z1905 109),Z6584,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2762,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4154,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z5498 u127 127),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2222,(R Z7531 u104 104),Z2222,Z2222⟩,Z3023⟩,⟨⟨(R u103 Z335 103),(R Z4691 u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u84 Z1441 84),(R Z5810 u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2338 45),(R u64 Z3275 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4926 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6216,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2578 49),Z3542⟩,⟨⟨(R u84 Z971 84),(R (R Z5015 u12 12) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u98 Z1968 98),Z6648,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2784,Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4227,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),Z5567,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2248,Z7785,Z2248,Z2248⟩,(R u64 Z3059 64)⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R (R Z4739 u12 12) u76 76),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u93 Z1486 93),Z5964,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2395 45),Z3335⟩,⟨⟨(R u80 Z711 80),(R (R Z4960 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6358,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2626,Z3618⟩,⟨⟨(R u29 Z1044 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2041,Z6696,Z2041,Z2041⟩,(R u64 Z2845 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4378,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1354,(R Z5701 u127 127),Z1354,Z1354⟩,(R Z2290 u76 76),(R Z3099 u128 128)⟩,⟨⟨Z466,Z4849,Z466,Z466⟩,⟨(R u29 Z1505 29),Z6036,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2493 49),Z3397⟩,⟨⟨(R u80 Z817 80),(R (R (R Z4978 u12 12) u76 76) u127 127),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1828,Z6500,Z1828,Z1828⟩,Z2681,Z3708⟩,⟨⟨(R u88 Z1133 88),(R (R (R Z5056 u12 12) u76 76) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z2122 109),Z6987,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2946,(R (R Z4066 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4111 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1194,Z5307,Z1194,Z1194⟩,⟨Z2191,(R Z7257 u104 104),Z2191,Z2191⟩,Z2993⟩,⟨⟨Z295,Z4546,Z295,Z295⟩,⟨Z1410,Z5750,Z1410,Z1410⟩,(R u109 Z2325 109),(R u64 Z3216 64)⟩,⟨⟨(R Z536 u12 12),(R (R Z4911 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1565 29),Z6172,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2550 113),Z3498⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5001 u12 12) u76 76) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1924,(R Z6608 u104 104),Z1924,Z1924⟩,Z2769,Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4178,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1243 88),(R Z5505 u127 127),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2230,(R Z7608 u104 104),Z2230,Z2230⟩,Z3034⟩,⟨⟨(R u103 Z346 103),Z4714,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1448 84),Z5863,(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u109 Z2358 109),(R u64 Z3279 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4932 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6228,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2589 49),Z3582⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5019 u12 12) u76 76),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u103 Z2016 103),Z6664,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2792,Z3861⟩⟩,⟨⟨⟨Z141,Z4243,Z141,Z141⟩,⟨Z1315,Z5592,Z1315,Z1315⟩,⟨(R Z2264 u12 12),(R Z7805 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3066⟩,⟨⟨Z406,(R (R Z4745 u12 12) u76 76),Z406,Z406⟩,⟨(R u93 Z1490 93),Z5996,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2412 109),Z3352⟩,⟨⟨(R Z747 u16 16),(R (R Z4964 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1789,Z6406,Z1789,Z1789⟩,(R Z2651 u20 20),Z3645⟩,⟨⟨(R u93 Z1077 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2045,Z6809,Z2045,Z2045⟩,(R Z2863 u24 24),Z4027⟩⟩,⟨⟨⟨Z259,(R Z4418 u127 127),Z259,Z259⟩,⟨Z1358,Z5713,Z1358,Z1358⟩,(R u45 Z2300 45),(R Z3104 u128 128)⟩,⟨⟨(R Z480 u12 12),(R Z4858 u127 127),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1509 29),(R Z6070 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2507 113),Z3417⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4982 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1838,Z6514,Z1838,Z1838⟩,(R u113 Z2714 113),Z3718⟩,⟨⟨Z1160,(R Z5114 u127 127),Z1160,Z1160⟩,⟨(R Z2158 u34 34),(R Z7045 u104 104),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z2962,(R (R Z4075 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4087 u12 12) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1169 u24 24),(R Z5164 u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2165,(R Z7099 u104 104),Z2165,Z2165⟩,Z2976⟩,⟨⟨Z268,Z4502,Z268,Z268⟩,⟨Z1369,Z5723,Z1369,Z1369⟩,(R u109 Z2314 109),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z504,Z4895,Z504,Z504⟩,⟨(R u93 Z1532 93),Z6092,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2514 113),Z3454⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4988 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1852,Z6526,Z1852,Z1852⟩,Z2734,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1231 88),Z5426,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2210,(R Z7345 u104 104),Z2210,Z2210⟩,Z2999⟩,⟨⟨Z302,(R Z4587 u127 127),Z302,Z302⟩,⟨Z1417,Z5786,Z1417,Z1417⟩,(R u45 Z2331 45),(R u64 Z3268 64)⟩,⟨⟨Z557,(R (R Z4917 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1580 93),Z6192,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2555 113),Z3527⟩,⟨⟨Z936,(R (R Z5007 u12 12) u76 76),Z936,Z936⟩,⟨(R Z1947 u34 34),(R Z6622 u104 104),(R Z1947 u34 34),(R Z1947 u34 34)⟩,Z2775,Z3799⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4187 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1251 88),(R Z5520 u127 127),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2239,(R Z7706 u104 104),Z2239,Z2239⟩,(R Z3050 u127 127)⟩,⟨⟨Z360,(R Z4730 u127 127),Z360,Z360⟩,⟨(R Z1462 u76 76),Z5869,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u109 Z2363 109),(R u64 Z3284 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4952 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u98 Z1752 98),Z6260,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u113 Z2604 113),Z3594⟩,⟨⟨(R u84 Z1030 84),(R (R Z5026 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z2023 103),Z6678,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2820,Z3877⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4326,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1328,Z5647,Z1328,Z1328⟩,⟨Z2273,Z7835,Z2273,Z2273⟩,Z3080⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),Z6010,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u64 Z2452 64),Z3373⟩,⟨⟨Z776,(R (R Z4970 u12 12) u76 76),Z776,Z776⟩,⟨(R u103 Z1809 103),Z6424,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u84 Z2663 84),Z3672⟩,⟨⟨Z1112,(R (R Z5049 u12 12) u76 76),Z1112,Z1112⟩,⟨Z2050,Z6871,Z2050,Z2050⟩,(R (R Z2887 u104 104) u128 128),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4099 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1177 88),(R Z5182 u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u98 Z2177 98),(R Z7146 u104 104),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z2984⟩,⟨⟨Z283,Z4526,Z283,Z283⟩,⟨Z1394,Z5743,Z1394,Z1394⟩,(R u109 Z2318 109),Z3183⟩,⟨⟨(R Z509 u76 76),(R Z4902 u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1536 93),Z6136,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 (R Z2521 u97 97) 113),Z3460⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4992 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1869 u104 104),Z6576,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2750,Z3741⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4138,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u88 Z1235 88),Z5475,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2217,(R Z7373 u104 104),Z2217,Z2217⟩,Z3016⟩,⟨⟨(R Z322 u39 39),Z4611,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5801 u127 127),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,(R u45 Z2335 45),(R u64 Z3272 64)⟩,⟨⟨(R Z563 u76 76),(R (R Z4922 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1591 93),Z6210,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2575,Z3534⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5011 u12 12) u76 76) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1956 98),Z6636,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2780,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4211,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),Z5554,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2243,(R Z7772 u104 104),Z2243,Z2243⟩,Z3056⟩,⟨⟨(R u80 Z381 80),(R (R Z4736 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1483 29),Z5935,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2385 45),Z3324⟩,⟨⟨(R u80 Z708 80),(R (R Z4956 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6284,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u113 Z2615 113),Z3614⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5037 u12 12) u76 76),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6683,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z2835 u127 127),Z3885⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4358,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1349,(R Z5662 u127 127),Z1349,Z1349⟩,Z2280,Z3092⟩,⟨⟨(R u65 Z452 65),(R Z4812 u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1501 29),Z6022,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2482 u104 104) u128 128),Z3392⟩,⟨⟨(R u80 Z811 80),(R (R Z4975 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1825,Z6436,Z1825,Z1825⟩,(R u84 Z2672 84),Z3679⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z5053 u12 12) u76 76) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2110 109),(R Z6909 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2927 113),(R (R Z4055 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4106 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1184 88),Z5293,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u98 Z2182 98),(R Z7150 u104 104),(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z2989⟩,⟨⟨Z292,Z4538,Z292,Z292⟩,⟨Z1407,Z5747,Z1407,Z1407⟩,(R u109 Z2322 109),(R Z3207 u128 128)⟩,⟨⟨Z528,(R (R Z4908 u12 12) u76 76),Z528,Z528⟩,⟨(R u29 Z1556 29),Z6150,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2526 49),Z3465⟩,⟨⟨Z901,(R (R Z4997 u12 12) u76 76),Z901,Z901⟩,⟨(R u109 Z1906 109),Z6588,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2763,Z3761⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4155,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5499,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2223,Z7559,Z2223,Z2223⟩,Z3028⟩,⟨⟨(R u103 Z336 103),Z4694,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1443,(R Z5846 u127 127),Z1443,Z1443⟩,(R u45 Z2339 45),(R u64 Z3276 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4927 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6218,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R u49 Z2579 49),Z3564⟩,⟨⟨Z988,(R (R Z5016 u12 12) u76 76),Z988,Z988⟩,⟨(R u98 Z1969 98),Z6654,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2785,Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4231,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R Z5576 u127 127),Z1307,Z1307⟩,⟨Z2250,Z7789,Z2250,Z2250⟩,Z3060⟩,⟨⟨(R u80 Z390 80),(R (R Z4740 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1487 93),Z5968,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2398 45),Z3337⟩,⟨⟨Z715,(R (R Z4961 u12 12) u76 76),Z715,Z715⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6360,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2628,Z3619⟩,⟨⟨(R u29 Z1050 29),(R (R (R Z5041 u12 12) u76 76) u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2042,Z6704,Z2042,Z2042⟩,Z2846,Z3983⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4402,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,Z5702,Z1355,Z1355⟩,(R Z2292 u76 76),(R Z3100 u128 128)⟩,⟨⟨Z469,Z4854,Z469,Z469⟩,⟨(R u29 Z1506 29),Z6052,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2497 49),Z3399⟩,⟨⟨(R u80 Z818 80),(R (R Z4979 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1835,(R Z6504 u104 104),Z1835,Z1835⟩,(R u49 Z2682 49),Z3710⟩,⟨⟨(R u88 Z1134 88),Z5096,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2133 u97 97),(R Z7011 u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2953,(R (R Z4070 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4114 u12 12) u76 76),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1200,(R Z5309 u127 127),Z1200,Z1200⟩,⟨Z2197,Z7285,Z2197,Z2197⟩,Z2994⟩,⟨⟨Z296,(R Z4550 u127 127),Z296,Z296⟩,⟨Z1411,(R Z5751 u127 127),Z1411,Z1411⟩,(R u109 Z2326 109),Z3237⟩,⟨⟨Z550,(R (R Z4912 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1566 29),Z6180,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 (R u98 Z2551 98) 113),Z3501⟩,⟨⟨(R u84 Z920 84),(R (R Z5002 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1928,(R Z6610 u104 104),Z1928,Z1928⟩,Z2771,Z3793⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4179,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z5506,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2233,(R Z7610 u104 104),Z2233,Z2233⟩,Z3035⟩,⟨⟨Z347,(R Z4718 u127 127),Z347,Z347⟩,⟨(R u84 Z1450 84),(R Z5865 u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2359 109),(R u64 Z3280 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4933 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6238,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2590 49),Z3585⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R (R Z5020 u12 12) u76 76) u127 127),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u103 Z2019 103),Z6666,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2796,Z3866⟩⟩,⟨⟨⟨Z148,Z4246,Z148,Z148⟩,⟨Z1321,Z5593,Z1321,Z1321⟩,⟨(R Z2267 u12 12),(R Z7806 u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3067⟩,⟨⟨(R u1 Z408 1),(R (R Z4746 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),(R Z5998 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3353⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4965 u12 12) u76 76) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1796 103),Z6408,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2652 u20 20),Z3649⟩,⟨⟨(R u93 Z1082 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2046,Z6853,Z2046,Z2046⟩,Z2867,Z4030⟩⟩,⟨⟨⟨Z261,Z4422,Z261,Z261⟩,⟨Z1359,Z5715,Z1359,Z1359⟩,(R u45 Z2303 45),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z483 u12 12),Z4859,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1510 29),Z6080,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2508 113),Z3422⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4984 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R Z1839 u34 34),Z6516,(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R u113 Z2719 113),Z3719⟩,⟨⟨Z1161,Z5144,Z1161,Z1161⟩,⟨Z2159,Z7057,Z2159,Z2159⟩,Z2965,(R (R Z4077 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4094 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1170 u24 24),Z5172,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u98 Z2171 98),(R Z7120 u104 104),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z2978⟩,⟨⟨Z269,Z4514,Z269,Z269⟩,⟨Z1370,(R Z5724 u127 127),Z1370,Z1370⟩,(R u109 Z2315 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z506 u76 76),(R Z4897 u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1533 93),Z6096,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2515 113),Z3455⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4989 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,Z6528,Z1853,Z1853⟩,Z2747,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4123,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5438,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2211,(R Z7362 u104 104),Z2211,Z2211⟩,Z3005⟩,⟨⟨Z305,Z4602,Z305,Z305⟩,⟨Z1420,(R Z5787 u127 127),Z1420,Z1420⟩,(R u45 Z2332 45),(R u64 Z3269 64)⟩,⟨⟨(R Z559 u76 76),(R (R Z4918 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1581 93),Z6200,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 (R u98 Z2556 98) 113),Z3528⟩,⟨⟨Z954,(R (R Z5008 u12 12) u76 76),Z954,Z954⟩,⟨Z1948,(R Z6624 u104 104),Z1948,Z1948⟩,Z2776,Z3800⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4195,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1254,Z5521,Z1254,Z1254⟩,⟨Z2240,(R Z7710 u104 104),Z2240,Z2240⟩,(R Z3051 u127 127)⟩,⟨⟨Z366,(R Z4731 u127 127),Z366,Z366⟩,⟨(R u29 Z1470 29),(R Z5870 u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2364 109),Z3317⟩,⟨⟨(R Z694 u16 16),(R (R Z4953 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u98 Z1755 98),Z6274,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u113 Z2612 113),Z3595⟩,⟨⟨(R u84 Z1031 84),(R (R Z5027 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6680,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u103 Z2823 103),Z3879⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4334,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1330,Z5648,Z1330,Z1330⟩,⟨Z2274,Z7844,Z2274,Z2274⟩,Z3081⟩,⟨⟨(R u65 Z441 65),Z4758,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),Z6012,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2457 u16 16),Z3382⟩,⟨⟨(R u80 Z805 80),(R (R Z4972 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1815 u97 97),Z6428,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2665,Z3674⟩,⟨⟨Z1114,(R (R (R Z5050 u12 12) u76 76) u127 127),Z1114,Z1114⟩,⟨(R Z2053 u39 39),Z6872,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u49 Z2895 49),(R (R Z4050 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4102 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1180 88),Z5217,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2178,(R Z7147 u104 104),Z2178,Z2178⟩,Z2985⟩,⟨⟨Z286,Z4530,Z286,Z286⟩,⟨Z1400,Z5744,Z1400,Z1400⟩,(R u109 Z2319 109),Z3202⟩,⟨⟨Z510,(R (R Z4904 u12 12) u76 76),Z510,Z510⟩,⟨Z1553,(R Z6138 u104 104),Z1553,Z1553⟩,Z2522,Z3462⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4993 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,Z2754,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1236 88),Z5476,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2219,(R Z7374 u104 104),Z2219,Z2219⟩,Z3018⟩,⟨⟨(R Z323 u39 39),Z4615,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5804,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,(R u45 Z2336 45),(R u64 Z3273 64)⟩,⟨⟨Z564,(R (R Z4923 u12 12) u76 76),Z564,Z564⟩,⟨(R u93 Z1593 93),Z6212,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2576 49),Z3536⟩,⟨⟨(R u84 Z967 84),(R (R Z5012 u12 12) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u98 Z1957 98),Z6640,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2782,Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4215,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),(R Z5558 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2244,(R Z7774 u104 104),Z2244,Z2244⟩,(R u64 Z3057 64)⟩,⟨⟨(R u88 Z382 88),(R (R Z4737 u12 12) u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1484 93),Z5954,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2386 45),Z3325⟩,⟨⟨(R u80 Z709 80),(R (R Z4957 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6288,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u113 Z2616 113),Z3615⟩,⟨⟨(R u84 Z1039 84),(R (R Z5038 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6684,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2840,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4362,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1350,Z5696,Z1350,Z1350⟩,Z2282,Z3094⟩,⟨⟨Z455,Z4821,Z455,Z455⟩,⟨(R u29 Z1502 29),Z6024,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2490 49),Z3393⟩,⟨⟨(R u80 Z812 80),(R (R Z4976 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1826,Z6440,Z1826,Z1826⟩,(R u84 Z2674 84),Z3691⟩,⟨⟨(R Z1119 u24 24),(R (R Z5054 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2115 109),Z6913,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2933 113),(R (R Z4062 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4107 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,Z5303,Z1186,Z1186⟩,⟨Z2185,Z7165,Z2185,Z2185⟩,Z2990⟩,⟨⟨Z293,Z4542,Z293,Z293⟩,⟨Z1408,Z5748,Z1408,Z1408⟩,(R u109 Z2323 109),(R Z3208 u128 128)⟩,⟨⟨Z531,(R (R Z4909 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1557 29),Z6164,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2531 49),Z3467⟩,⟨⟨(R Z904 u20 20),(R (R Z4998 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6592,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2764,Z3763⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4170,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u88 Z1241 88),(R Z5502 u127 127),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2224,(R Z7597 u104 104),Z2224,Z2224⟩,Z3029⟩,⟨⟨(R u103 Z341 103),Z4702,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u84 Z1444 84),(R Z5859 u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2356 109),(R u64 Z3277 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4928 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6220,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R u49 Z2587 49),Z3566⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5017 u12 12) u76 76),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R Z1974 u104 104),Z6656,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2786,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4239,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1309,Z5577,Z1309,Z1309⟩,⟨Z2253,(R Z7797 u104 104),Z2253,Z2253⟩,Z3061⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R (R Z4741 u12 12) u76 76),(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u93 Z1488 93),Z5980,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2409 109),Z3339⟩,⟨⟨Z722,(R (R Z4962 u12 12) u76 76),Z722,Z722⟩,⟨Z1765,Z6382,Z1765,Z1765⟩,Z2645,Z3620⟩,⟨⟨(R u29 Z1051 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2043,Z6766,Z2043,Z2043⟩,(R u64 Z2851 64),Z4006⟩⟩,⟨⟨⟨Z244,Z4410,Z244,Z244⟩,⟨Z1356,Z5705,Z1356,Z1356⟩,(R u45 Z2297 45),(R Z3101 u128 128)⟩,⟨⟨Z478,Z4855,Z478,Z478⟩,⟨(R u29 Z1507 29),Z6060,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2505 49),Z3405⟩,⟨⟨(R u80 Z819 80),(R (R Z4980 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1836,Z6508,Z1836,Z1836⟩,(R u113 Z2708 113),Z3712⟩,⟨⟨Z1146,(R Z5101 u127 127),Z1146,Z1146⟩,⟨Z2136,(R Z7014 u104 104),Z2136,Z2136⟩,Z2958,(R (R Z4071 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4115 u12 12) u76 76),Z35,Z35⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5310,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2198,(R Z7312 u104 104),Z2198,Z2198⟩,Z2996⟩,⟨⟨Z297,Z4567,Z297,Z297⟩,⟨Z1412,(R Z5752 u127 127),Z1412,Z1412⟩,(R u109 Z2328 109),(R u64 Z3265 64)⟩,⟨⟨Z551,(R (R Z4914 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1567 29),Z6182,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2552 113),Z3503⟩,⟨⟨(R u84 Z923 84),(R (R Z5003 u12 12) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1939,(R Z6612 u104 104),Z1939,Z1939⟩,Z2772,Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4182,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z5507 u127 127),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2235,Z7625,Z2235,Z2235⟩,Z3045⟩,⟨⟨Z353,Z4722,Z353,Z353⟩,⟨Z1452,Z5866,Z1452,Z1452⟩,(R u109 Z2360 109),(R u64 Z3281 64)⟩,⟨⟨Z671,(R (R Z4934 u12 12) u76 76),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6244,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2591 49),Z3589⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z5022 u12 12) u76 76),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u103 Z2020 103),Z6668,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z2810 u39 39),Z3868⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4247,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1322,Z5620,Z1322,Z1322⟩,⟨Z2269,(R Z7810 u104 104),Z2269,Z2269⟩,(R u64 Z3069 64)⟩,⟨⟨(R u1 Z415 1),(R (R Z4747 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1492 93),(R Z6000 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2421 109),Z3355⟩,⟨⟨(R u80 Z755 80),(R (R Z4966 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u103 Z1797 103),Z6416,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R Z2653 u20 20),Z3651⟩,⟨⟨Z1091,(R (R (R Z5046 u12 12) u76 76) u127 127),Z1091,Z1091⟩,⟨Z2047,Z6854,Z2047,Z2047⟩,(R u88 Z2870 88),Z4038⟩⟩,⟨⟨⟨Z262,Z4426,Z262,Z262⟩,⟨Z1360,(R Z5716 u127 127),Z1360,Z1360⟩,(R u45 Z2310 45),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z491,Z4864,Z491,Z491⟩,⟨(R u93 Z1527 93),Z6082,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2510 113),Z3427⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4985 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u98 Z1846 98),Z6520,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u113 Z2720 113),Z3722⟩,⟨⟨Z1165,(R Z5147 u127 127),Z1165,Z1165⟩,⟨(R Z2161 u34 34),(R Z7060 u104 104),(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z2970,(R (R Z4078 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20919 ok20919)
