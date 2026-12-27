import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s36724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528440393833) (lf 972885282054144068) (lf 57349)) (node (lf 303139) (lf 10469531676) (lf 303139) (lf 303139)) (node (lf 94905178124558540946620442) (lf 8855401004873196158992) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 9150666024534118629430) (lf 2056403) (lf 2056403))) (node (node (lf 40133315338247) (lf 8389402689) (lf 738665110377365512) (lf 40133315338247)) (node (lf 3154485291) (lf 819744752982736926) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1130493675550572552) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480967) (lf 3309863) (lf 6789194530728616263694) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 900827140072210486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738501) (lf 7822203199355556839452) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 1130504671069667342) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 3375457) (lf 8707691961886615994416) (lf 47832447049751)) (node (lf 134702322573461) (lf 1117024659922944112) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 9150548925446248644652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 972867689868099620) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1597575) (lf 66527500640313) (lf 129752774836294) (lf 1597575)) (node (lf 12148056197) (lf 13691543628) (lf 12148056197) (lf 12148056197)) (node (lf 9224227824150015983770) (lf 117658213859356) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 9298167925027583557696) (lf 16980386013) (lf 16980386013))) (node (node (lf 9597722763) (lf 3547567) (lf 8707745983091911983112) (lf 9597722763)) (node (lf 59926403915789) (lf 810742501865848876) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 117660629778496) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1130533257969762312) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316511015053) (lf 3424565) (lf 9076473705580984451092) (lf 97316511015053)) (node (lf 11216124835161333661712) (lf 1080969474624847936) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1843405) (lf 1008892086894460956) (lf 1843405) (lf 1843405)) (node (lf 139104127639725) (lf 738675560972320788) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 253979) (lf 3244397) (lf 9076897059339120836656) (lf 253979)) (node (lf 65424767508519) (lf 86871082516496) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917878962176150) (lf 819750798149206062) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727329169461) (lf 91269867552806) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630683653) (lf 1121530463204868280) (lf 1062977065811017832) (lf 4630683653)) (node (lf 15503646887) (lf 16643981379) (lf 15503646887) (lf 15503646887)) (node (lf 16980091061) (lf 10604232734) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 9298113888429124780108) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049483) (lf 3457297) (lf 6124958620587021942796) (lf 95118293049483)) (node (lf 8707709976289488486564) (lf 1135014320024813612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166964745) (lf 123158993305676) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 1130494775330652172) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 3522881) (lf 792716002487304214) (lf 1204243)) (node (lf 12953460881) (lf 1008918477656555596) (lf 12953460881) (lf 12953460881)) (node (lf 16174882961) (lf 9150593953745941037086) (lf 16174882961) (lf 16174882961)) (node (lf 69826572574823) (lf 1071941933398343700) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12684861581) (lf 3342711) (lf 1062968266563715142) (lf 12684861581)) (node (lf 135802102669463) (lf 7084252365015470014480) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900407449987481672) (lf 9150593962542034059310) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 139104664330421) (lf 1130511270421233712) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617319431) (lf 115457101795695841518534718) (lf 1099009161364930670) (lf 2617319431)) (node (lf 11879620745) (lf 900827138327379996) (lf 11879620745) (lf 11879620745)) (node (lf 12953575599) (lf 109962840309806) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1117015861346893920) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 3359007) (lf 8707655913298387664908) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 1116988376039227438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044953874296242312) (lf 131956428636256) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16712016103) (lf 1130533258238197772) (lf 16712016103) (lf 16712016103))) (node (node (lf 10182981059645083369476) (lf 3391821) (lf 7969876235535350530084) (lf 10182981059645083369476)) (node (lf 1482805) (lf 116559172321364) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 8264952087519248678956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211049) (lf 1130531059885998102) (lf 7584211049) (lf 7584211049))) (node (node (lf 10671595665) (lf 864780748316999696) (lf 10671595665) (lf 10671595665)) (node (lf 1405189058732695604) (lf 7527055287578597376016) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 761883) (lf 9298239976024551850036) (lf 761883) (lf 761883)) (node (lf 113039213253971786519593014) (lf 1130511270958104632) (lf 113039213253971786519593014) (lf 113039213253971786519593014))))) (node (node (node (node (lf 155655) (lf 8121147449) (lf 1062957274601717828) (lf 155655)) (node (lf 1400995) (lf 11544059948) (lf 1400995) (lf 1400995)) (node (lf 1548443) (lf 9298275985030361579536) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1116992771602710582) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9740205138888510980100) (lf 7584096321) (lf 7969741112153366380552) (lf 9740205138888510980100)) (node (lf 7181033515) (lf 954852741804097566) (lf 7181033515) (lf 7181033515)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1130500272620437512) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187857) (lf 3457325) (lf 828740401459822606) (lf 1187857)) (node (lf 62125695688749) (lf 1080963977066709046) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832738445) (lf 8264952078723155656732) (lf 14832738445) (lf 14832738445)) (node (lf 62129722466349) (lf 972862741193359374) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171532435) (lf 3162467) (lf 7969876242132420296752) (lf 118208171532435)) (node (lf 134702591025301) (lf 131952335110256) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 9150666019036560490540) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 1130533259848810532) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335443) (lf 136905775456473) (lf 134150821412934) (lf 1335443)) (node (lf 125906229502117) (lf 14228676692) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 138548935098396) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 1080969472141819968) (lf 14832803997) (lf 14832803997))) (node (node (lf 7453250302387237781643) (lf 3260681) (lf 972852292208869384) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 878307491996762156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412670170696942895236) (lf 138551351017536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 1130537656016338952) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956873) (lf 3178809) (lf 9076545763175022510100) (lf 9731956873)) (node (lf 132503030849709) (lf 1116999922857476160) (lf 132503030849709) (lf 132503030849709)) (node (lf 1974473) (lf 8264925058224903012382) (lf 1974473) (lf 1974473)) (node (lf 139104396091565) (lf 792718756500865044) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269907) (lf 3285391) (lf 9076861034940148318264) (lf 1269907)) (node (lf 65424633258007) (lf 100065222246416) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951382) (lf 8855301942174068244526) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641320661) (lf 1044926383417786406) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 11074084997) (lf 2072827) (lf 1099005862830047336) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 16913031292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 105564659515436) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1008918475173527628) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 3178773) (lf 6493920523659648335884) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 819750800632234030) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 13691240524) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1130500272888872972) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3227973) (lf 882787995034877974) (lf 12013707411)) (node (lf 1466419) (lf 1117004868713644108) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 9298275992726942973982) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143666995246) (lf 738675561106538518) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 8117414155484147122316) (lf 3391869) (lf 9076861052532334362712) (lf 8117414155484147122316)) (node (lf 135801968320663) (lf 8855139796094808195088) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 1080959576537169966) (lf 136904298930391) (lf 136904298930391)) (node (lf 9150688575524852891828) (lf 1130522265537675312) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 4764852231) (lf 8523849793) (lf 1130538762775740532) (lf 4764852231)) (node (lf 15637717129) (lf 954852741669879836) (lf 15637717129) (lf 15637717129)) (node (lf 12819226783) (lf 123156980039726) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 1135043453995942008) (lf 1876131) (lf 1876131))) (node (node (lf 9961376916589078724614) (lf 3490079) (lf 9076842996352382992396) (lf 9961376916589078724614)) (node (lf 97318524477583) (lf 107214061682734) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925323) (lf 136355548954736) (lf 1925323) (lf 1925323)) (node (lf 16712016101) (lf 1130537656284774412) (lf 16712016101) (lf 16712016101))) (node (node (lf 99516339626117) (lf 3539277) (lf 9002803832771928522790) (lf 99516339626117)) (node (lf 64324987412517) (lf 1117010366271782998) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530389) (lf 7527091331768779194412) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722695729) (lf 1130537656955863062) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15100797073) (lf 900827137522073616) (lf 15100797073) (lf 15100797073)) (node (lf 136902151184567) (lf 783705508455759888) (lf 136902151184567) (lf 136902151184567)) (node (lf 614427) (lf 8855337975369133785142) (lf 614427) (lf 614427)) (node (lf 136905775440087) (lf 1044936279022436408) (lf 136905775440087) (lf 136905775440087))))) (node (node (node (node (lf 1106053) (lf 8121131113) (lf 1098986071620747332) (lf 1106053)) (node (lf 55528894341157) (lf 12080144436) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564827) (lf 94568469331996) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 9298059838636526469184) (lf 8389402717) (lf 8389402717))) (node (node (lf 9731907719) (lf 3219847) (lf 7969786148149640167432) (lf 9731907719)) (node (lf 11745452171) (lf 1116982328389730334) (lf 11745452171) (lf 11745452171)) (node (lf 55531042086981) (lf 123157516910646) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 1130511267736879112) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175837705) (lf 3408175) (lf 1044913185855422478) (lf 26939175837705)) (node (lf 35737416605713) (lf 1135007172595253302) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 7822320292945868685340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630988) (lf 1062934733740933134) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 819742003734659206) (lf 3178857) (lf 1044931877553094704) (lf 819742003734659206)) (node (lf 9002857885867424759956) (lf 1135043453861691459) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 1116987274044571692) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 1107975678689460260) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 872488965) (lf 136905641238713) (lf 1044953871208480856) (lf 872488965)) (node (lf 10847144912193109418018) (lf 15033720928) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8389107757) (lf 109961766567966) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 7822338331533634011208) (lf 1826911) (lf 1826911))) (node (node (lf 42333143965709) (lf 3195149) (lf 1098953083654291464) (lf 42333143965709)) (node (lf 130303739125925) (lf 918841537910636588) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736542807803314182) (lf 117661166649416) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 698136016963354636) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940489) (lf 3440955) (lf 8781532965983954173972) (lf 9731940489)) (node (lf 106114751783057) (lf 918844288233209928) (lf 106114751783057) (lf 106114751783057)) (node (lf 1974417) (lf 864777998329970718) (lf 1974417) (lf 1974417)) (node (lf 139104127393965) (lf 882790749048438804) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10478020865789331144716) (lf 3457393) (lf 1071964470836248644) (lf 10478020865789331144716)) (node (lf 93696104730989123407855638) (lf 116557896908816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882133) (lf 8265042160611307880494) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104933028069) (lf 1071947981182058534) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 13221601413) (lf 8389566573) (lf 1071986464089030764) (lf 13221601413)) (node (lf 15637733541) (lf 734173611149213724) (lf 15637733541) (lf 15637733541)) (node (lf 8523358271) (lf 117659287601196) (lf 8523358271) (lf 8523358271)) (node (lf 1843417) (lf 9150593983432754987092) (lf 1843417) (lf 1843417))) (node (node (lf 7527046280383705464964) (lf 3277079) (lf 6493929530858903093260) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 918841538044854318) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490495625) (lf 136353669906516) (lf 13490495625) (lf 13490495625)) (node (lf 13282196226605860044900) (lf 882790748511567884) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7748434236364146507923) (lf 3162439) (lf 1107967979624644630) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 112163273293900) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 7084333445201925619756) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 1130500273559961622) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10551960982613777399830) (lf 3383707) (lf 9076897093423981297774) (lf 10551960982613777399830)) (node (lf 9076626847213796245654) (lf 7379409277394614468624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9150593986187843240136) (lf 9150449850652492824628) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 69827109511255) (lf 1130533260654116912) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 9597689991) (lf 8523751521) (lf 7231763262812585050120) (lf 9597689991)) (node (lf 15637880969) (lf 1116982328255512604) (lf 15637880969) (lf 15637880969)) (node (lf 11806208975238779568176) (lf 11677974574) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 698134917183275016) (lf 1892515) (lf 1892515))) (node (node (lf 9731956871) (lf 3227941) (lf 666610814874189838) (lf 9731956871)) (node (lf 96218744414351) (lf 1008913530995081268) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601153092) (lf 16644030584) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9150666052579048063176) (lf 1130484879860072462) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 954848892909928580) (lf 3359063) (lf 972868784883286054) (lf 954848892909928580)) (node (lf 64324987297813) (lf 1080987066810892384) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 864785694911365164) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 792723704772952100) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15101075613) (lf 1080971122617221136) (lf 15101075613) (lf 15101075613)) (node (lf 16711622837) (lf 8855247882485865283600) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 8855401025763917086774) (lf 1810635) (lf 1810635)) (node (lf 1117028513516142806) (lf 1071957876786708536) (lf 1117028513516142806) (lf 1117028513516142806))))) (node (node (node (node (lf 1597573) (lf 66528306077753) (lf 118757658394694) (lf 1597573)) (node (lf 10773348927598900822020) (lf 12885450816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 2056371) (lf 105563585773596) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 8855401031261475225664) (lf 8389369933) (lf 8389369933))) (node (node (lf 13490069641) (lf 3350935) (lf 7969822176946659196936) (lf 13490069641)) (node (lf 26941055131685) (lf 89620801896478) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115943859833552900) (lf 12214845494) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1130522262853320712) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225005488064806920) (lf 3211569) (lf 9076861011850404134926) (lf 1225005488064806920)) (node (lf 11215908654132681342992) (lf 900827140743299136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826959) (lf 9298077833243826683932) (lf 1826959) (lf 1826959)) (node (lf 110016824881924623227781164) (lf 1130537656418992142) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 963870386419851398) (lf 3309929) (lf 9076770958549554233392) (lf 963870386419851398)) (node (lf 1499191) (lf 138549404876924) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 8264961095818015064110) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329415221) (lf 828753601303609382) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1409392645) (lf 1121531563521933496) (lf 1071975468972752984) (lf 1409392645)) (node (lf 12282355879) (lf 16107462768) (lf 12282355879) (lf 12282355879)) (node (lf 12953559197) (lf 123155906297886) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 9298276015816687157320) (lf 8523604055) (lf 8523604055))) (node (node (lf 80999653353768227677749252) (lf 3244303) (lf 8781623031379431981064) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 1080971124496269356) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166964805) (lf 138551887888456) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 698140415009931276) (lf 7449927719) (lf 7449927719))) (node (node (lf 11879456905) (lf 3350935) (lf 9002749780780306956310) (lf 11879456905)) (node (lf 11879686289) (lf 1117002671837872200) (lf 11879686289) (lf 11879686289)) (node (lf 16175079629) (lf 8265096195010743402526) (lf 16175079629) (lf 16175079629)) (node (lf 9298240007368015970476) (lf 1130522263658627092) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 85837127663780156267462668) (lf 3342709) (lf 8781623064364780814404) (lf 85837127663780156267462668)) (node (lf 101717107957927) (lf 136349106503696) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 8265096203806836424750) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641205941) (lf 1130538757541249062) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 7231862348606289805445) (lf 1139548161054572732) (lf 1108015258624950299) (lf 7231862348606289805445)) (node (lf 12416508041) (lf 878297595318222876) (lf 12416508041) (lf 12416508041)) (node (lf 4228243487) (lf 138550008840236) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 1117010363788755030) (lf 827459) (lf 827459))) (node (node (lf 1171471) (lf 3440925) (lf 7231871351402665394188) (lf 1171471)) (node (lf 61026049810471) (lf 1008901980485607470) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638143177) (lf 131955757547606) (lf 15638143177) (lf 15638143177)) (node (lf 13282196226605860028488) (lf 972862741059141644) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 46732801122323) (lf 3293511) (lf 9076545771971115532324) (lf 46732801122323)) (node (lf 12282388627) (lf 1080980471888609364) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 8264925065921484406828) (lf 64327403610181) (lf 64327403610181)) (node (lf 1080995317913796782) (lf 85222218055702) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12819095703) (lf 10939924496) (lf 12819095703) (lf 12819095703)) (node (lf 66524279136309) (lf 7527046280379342618640) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454554312) (lf 9150548929844295155764) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 69826975260727) (lf 1130537658700693552) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11208351879) (lf 8389599329) (lf 7969660047360073564168) (lf 11208351879)) (node (lf 1044936279761125512) (lf 85770363232284) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12953559217) (lf 112162266251316) (lf 12953559217) (lf 12953559217)) (node (lf 1990851) (lf 1130484879457419272) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3162407) (lf 738668408912248846) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 1135006073083625524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601103884) (lf 7379472334386467536924) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040960235) (lf 1130494775464869902) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519248516) (lf 3391835) (lf 9076861025044543668262) (lf 954862087519248516)) (node (lf 101716973740197) (lf 1135030262339436640) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206549) (lf 8265042159511796252716) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177961) (lf 882795697320525860) (lf 16175177961) (lf 16175177961))) (node (node (lf 123158188507292) (lf 1135014318145765392) (lf 123158188507292) (lf 123158188507292)) (node (lf 499755) (lf 7527172381168909221904) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 8855446061760190873654) (lf 1827019) (lf 1827019)) (node (lf 1117028512710705334) (lf 1107986673805738040) (lf 1117028512710705334) (lf 1117028512710705334)))))) (node (node (node (node (node (lf 90117) (lf 66528440393785) (lf 1130522266879852612) (lf 90117)) (node (lf 319523) (lf 13087506460) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 9150666003643397701648) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 9298239977124063477814) (lf 1728667) (lf 1728667))) (node (node (lf 40133315338245) (lf 8121098337) (lf 7969732104954111623176) (lf 40133315338245)) (node (lf 3020251147) (lf 864780749256523806) (lf 3020251147) (lf 3020251147)) (node (lf 614467) (lf 136351522422836) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 747682759421771784) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745222791) (lf 3326247) (lf 792711604440793102) (lf 11745222791)) (node (lf 1450033) (lf 918834390481076278) (lf 1450033) (lf 1450033)) (node (lf 15906480325) (lf 7895990175650529263644) (lf 15906480325) (lf 15906480325)) (node (lf 62129722662957) (lf 882790748645785614) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10256632915856606773254) (lf 3408225) (lf 8781478938181588418608) (lf 10256632915856606773254)) (node (lf 103916265447573) (lf 1117024662070427760) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 8855446056262632734764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 1044925283906158628) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1204363) (lf 136905775554793) (lf 138004547862598) (lf 1204363)) (node (lf 15369412773) (lf 13690830915) (lf 15369412773) (lf 15369412773)) (node (lf 4362575925) (lf 123155772080156) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 1008911878103760960) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476770955) (lf 3178761) (lf 8781532959386884407304) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 810742495423397932) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670172896167502018) (lf 123158187999296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1071941932593037320) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956877) (lf 3359031) (lf 6125057704176870785044) (lf 9731956877)) (node (lf 11879702701) (lf 1080971125838446656) (lf 11879702701) (lf 11879702701)) (node (lf 1974477) (lf 7527046288075924013086) (lf 1974477) (lf 1974477)) (node (lf 139104396091621) (lf 1130493676355878932) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 221203) (lf 3309933) (lf 882806686732550200) (lf 221203)) (node (lf 65424767508503) (lf 94567664025616) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 7379562416274619760686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434528969722038816768052) (lf 137999849930790) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 4630814725) (lf 1024123) (lf 1130533264412213352) (lf 4630814725)) (node (lf 15503515783) (lf 16644595832) (lf 15503515783) (lf 15503515783)) (node (lf 12684992669) (lf 95669054717996) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 954875279644983372) (lf 1827031) (lf 1827031))) (node (node (lf 112710479093899) (lf 3522833) (lf 7969633027961332547596) (lf 112710479093899)) (node (lf 8707655931444491223180) (lf 94568939765804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 131955086458956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 792710503452598284) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 3547567) (lf 9002803823975835500566) (lf 1543675923)) (node (lf 16174817457) (lf 1008918479804039244) (lf 16174817457) (lf 16174817457)) (node (lf 16175079569) (lf 1008893186406088734) (lf 16175079569) (lf 16175079569)) (node (lf 69826572574767) (lf 1130534358286712852) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14832345229) (lf 3449251) (lf 1071975465952673862) (lf 14832345229)) (node (lf 100617327796375) (lf 7379400270195359711248) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 9298167915131978907694) (lf 123709622509781) (lf 123709622509781)) (node (lf 9298276040563618513108) (lf 96767425691696) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 4764803079) (lf 8523849849) (lf 1130537662861443182) (lf 4764803079)) (node (lf 15637815461) (lf 918823944650850332) (lf 15637815461) (lf 15637815461)) (node (lf 12953575583) (lf 112161863598126) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1135030259856408672) (lf 1925349) (lf 1925349))) (node (node (lf 25840603750411) (lf 3408159) (lf 9002803818478277361676) (lf 25840603750411)) (node (lf 91277957943850287122169870) (lf 1135002774548742190) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 136354475212896) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 1071941932861472780) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182981059645553156100) (lf 3440973) (lf 972867685371658276) (lf 10182981059645553156100)) (node (lf 31339638579237) (lf 116561319805012) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 8855247897879028072492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913457) (lf 1062934734277804054) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12953313437) (lf 878307490117713936) (lf 12953313437) (lf 12953313437)) (node (lf 106115288719541) (lf 7822203192758487072784) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 1135006070600597556) (lf 778315) (lf 778315)) (node (lf 113038991888536552793096246) (lf 101165472202808) (lf 113038991888536552793096246) (lf 113038991888536552793096246))))) (node (node (node (node (lf 286727) (lf 66528440295513) (lf 1130533261996294212) (lf 286727)) (node (lf 1466531) (lf 13087637548) (lf 1466531) (lf 1466531)) (node (lf 2056381) (lf 1116971880881782800) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1135007170112225334) (lf 1810525) (lf 1810525))) (node (node (lf 1188989884648439812) (lf 3162371) (lf 8560036922513145774088) (lf 1188989884648439812)) (node (lf 11745468587) (lf 954849988058832926) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 828747552714588168) (lf 7315693637) (lf 7315693637))) (node (node (lf 9346855575561) (lf 3506477) (lf 882783596988366862) (lf 9346855575561)) (node (lf 35737416622097) (lf 1080971125167358006) (lf 35737416622097) (lf 35737416622097)) (node (lf 15906480269) (lf 8264961085922410414108) (lf 15906480269) (lf 15906480269)) (node (lf 68726792429645) (lf 1130522263255973902) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 100615985488007) (lf 3195235) (lf 8560172052492199690288) (lf 100615985488007)) (node (lf 134702322458773) (lf 131949851967555) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 9298239971626505338924) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662547) (lf 1071946881670430756) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597587) (lf 136905775456441) (lf 138005084799046) (lf 1597587)) (node (lf 8412526040113556504708) (lf 14362632278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 10470015004) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 9298276011418640646208) (lf 16980353229) (lf 16980353229))) (node (node (lf 1155085) (lf 3293449) (lf 1044909887320539144) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 900827139401121836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172895966150788) (lf 12885934144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1107970729612066824) (lf 1892455) (lf 1892455))) (node (node (lf 1187983) (lf 3277113) (lf 6789194534027151147028) (lf 1187983)) (node (lf 12953460911) (lf 1135012670153392192) (lf 12953460911) (lf 12953460911)) (node (lf 1646737) (lf 8264952079822667284510) (lf 1646737) (lf 1646737)) (node (lf 132507057627309) (lf 1130500273425743892) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269899) (lf 3309935) (lf 972885277557702724) (lf 1269899)) (node (lf 65424633159703) (lf 105562780467216) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 9298023799943902789678) (lf 1777753) (lf 1777753)) (node (lf 136905641320629) (lf 1130531060959739942) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 13221568645) (lf 2056435) (lf 1130537662458789992) (lf 13221568645)) (node (lf 11879637157) (lf 1335422) (lf 11879637157) (lf 11879637157)) (node (lf 4362592311) (lf 109962706092076) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 9298276018015710412876) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552966797) (lf 3195157) (lf 6789068428839538032652) (lf 112711552966797)) (node (lf 1433647) (lf 864786796906020910) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 117661971955796) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 828747552983023628) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3260741) (lf 1044917583901933590) (lf 12013723795)) (node (lf 3691421747) (lf 1117004865827602499) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 1116979577463177246) (lf 5704933395) (lf 5704933395)) (node (lf 16175194347) (lf 747682760361295894) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302559) (lf 3416479) (lf 9076861061328427384936) (lf 1302559)) (node (lf 7010591510958326464662) (lf 9150287701274697891856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043081) (lf 7896026217641687826484) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298262528114529304756) (lf 1044931880975925296) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2617434119) (lf 8523817073) (lf 7231754255613330292744) (lf 2617434119)) (node (lf 12416589961) (lf 1008895937198424092) (lf 12416589961) (lf 12416589961)) (node (lf 864796144030826654) (lf 131953073193006) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925351) (lf 85221278965768) (lf 1925351) (lf 1925351))) (node (node (lf 9961448974183116652550) (lf 3522847) (lf 9003074034455920082956) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 819754099167117364) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663115) (lf 138554572243056) (lf 1663115) (lf 1663115)) (node (lf 16712081641) (lf 1107970729880502284) (lf 16712081641) (lf 16712081641))) (node (node (lf 117108525670533) (lf 3391829) (lf 828753595599355942) (lf 117108525670533)) (node (lf 31339638464533) (lf 1135024764781297750) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 8264961094718503436332) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584194609) (lf 1130538756467507222) (lf 7584194609) (lf 7584194609))) (node (node (lf 15101075615) (lf 918841536031588368) (lf 15101075615) (lf 15101075615)) (node (lf 16711622839) (lf 7084360451406527102992) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608356753915930) (lf 9298059833138968330294) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775440055) (lf 1130531062167699512) (lf 136905775440055) (lf 136905775440055))))) (node (node (node (node (lf 1138821) (lf 8121131097) (lf 1130537660042870852) (lf 1138821)) (node (lf 10773132750418740527108) (lf 12215148598) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 2056383) (lf 95667980976156) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 7822338327135587500096) (lf 6510321693) (lf 6510321693))) (node (node (lf 13490004103) (lf 3285391) (lf 8560081958509419560968) (lf 13490004103)) (node (lf 15772016811) (lf 1116979577060089886) (lf 15772016811) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 131953610063926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 85221278531592) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035244958226898321416) (lf 3457327) (lf 1062927584633339918) (lf 10035244958226898321416)) (node (lf 62126769446957) (lf 1135014320695902262) (lf 62126769446957) (lf 62126769446957)) (node (lf 1958091) (lf 900805695837372444) (lf 1958091) (lf 1958091)) (node (lf 110016824881924623630630956) (lf 1071941932995690510) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 963857191810515078) (lf 3211625) (lf 1071953475719970864) (lf 963857191810515078)) (node (lf 9002839869819446395028) (lf 1135043458626453624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8264952088618760306734) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 1130538757407031332) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409359877) (lf 136905641107641) (lf 1130531064315183192) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 15033172035) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8389107741) (lf 112160789856286) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 8855392028460266979400) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217707533) (lf 3244301) (lf 1107960283043250184) (lf 42334217707533)) (node (lf 130303739125901) (lf 1008900885470511148) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217821732469624815622) (lf 123158724870216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 698139315498287116) (lf 7047274535) (lf 7047274535))) (node (node (lf 11879456909) (lf 3473723) (lf 9076861015148939018260) (lf 11879456909)) (node (lf 132504104607919) (lf 963880284506996808) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101173961) (lf 7896107270340352737310) (lf 15101173961) (lf 15101173961)) (node (lf 9298240007368016167116) (lf 1130511268542185492) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10478164980977407000588) (lf 3482023) (lf 1098986069003124804) (lf 10478164980977407000588)) (node (lf 93696104703966975552176150) (lf 117657408552976) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 8855337970971087274030) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028053) (lf 1130534359494672422) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 11074183301) (lf 114852565098911132447113276) (lf 1130534364192292972) (lf 11074183301)) (node (lf 12416589991) (lf 774708756574732316) (lf 12416589991) (lf 12416589991)) (node (lf 4228309039) (lf 123156845821996) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1008922873220038740) (lf 843877) (lf 843877))) (node (node (lf 7527046286980976582794) (lf 3326231) (lf 6789140486433576091660) (lf 7527046286980976582794)) (node (lf 61026184060967) (lf 954858789453594670) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906181) (lf 138552693194836) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 1130511268005314572) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1220629) (lf 3211591) (lf 9076770944255903072278) (lf 1220629)) (node (lf 12282405043) (lf 963886881576763476) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 7527055302971760164908) (lf 14430134419) (lf 14430134419)) (node (lf 16175194287) (lf 828747553654112278) (lf 16175194287) (lf 16175194287))) (node (node (lf 10551960982613777399822) (lf 3408255) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076653869361651826838) (lf 6420241635954756255760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638600) (lf 7822338320538517733428) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69827109511223) (lf 1071953478740197424) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 10134560903) (lf 8523751489) (lf 639585918575034376) (lf 10134560903)) (node (lf 828759099600830600) (lf 1134996726765027356) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12953575609) (lf 100067638165556) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 698136016694919176) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3260709) (lf 6493929531958414721038) (lf 96217938927759)) (node (lf 105015105872015) (lf 1080962877555081268) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052438445024641036) (lf 16912466044) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1925227) (lf 698140415144149006) (lf 1925227) (lf 1925227))) (node (node (lf 954862087519248530) (lf 3424599) (lf 1044926379994955814) (lf 954862087519248530)) (node (lf 93089501971846011145191444) (lf 1080987068958376032) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 7527172396562072010796) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194349) (lf 1130500274499485732) (lf 16175194349) (lf 16175194349))) (node (node (lf 15101075601) (lf 1116982327450206224) (lf 15101075601) (lf 15101075601)) (node (lf 16711688377) (lf 810727106220032016) (lf 16711688377) (lf 16711688377)) (node (lf 2056413) (lf 9150548930943806783542) (lf 2056413) (lf 2056413)) (node (lf 1117028513516142774) (lf 1130534360702631992) (lf 1117028513516142774) (lf 1117028513516142774))))) (node (node (node (node (lf 1138823) (lf 8121032793) (lf 138003205521478) (lf 1138823)) (node (lf 12148121765) (lf 13087801408) (lf 12148121765) (lf 12148121765)) (node (lf 1400987) (lf 109961632350236) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 963875881829974080) (lf 6241755165) (lf 6241755165))) (node (node (lf 900799099506311300) (lf 3449251) (lf 882780298453483528) (lf 900799099506311300)) (node (lf 26941055082509) (lf 107212987940894) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713432342661) (lf 109964048269376) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 1044920334828765192) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225005488064790536) (lf 3244337) (lf 6051207677487115059220) (lf 1225005488064790536)) (node (lf 11216124835161333678124) (lf 918839888039215168) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1958031) (lf 8265096193911231774748) (lf 1958031) (lf 1958031)) (node (lf 139104396091627) (lf 1130538755930636302) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7896026205551422750854) (lf 3342697) (lf 9076843016143592292400) (lf 7896026205551422750854)) (node (lf 31339772796967) (lf 138546921832515) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881943) (lf 8855256906177794457646) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727597867093) (lf 1130504672680280102) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 2483134469) (lf 1121531563521802424) (lf 1130534362850115672) (lf 2483134469)) (node (lf 11745419399) (lf 16107044931) (lf 11745419399) (lf 11745419399)) (node (lf 16980123837) (lf 131951999451166) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 1117002667207360584) (lf 6376054815) (lf 6376054815))) (node (node (lf 81000833945388945089052676) (lf 3293455) (lf 9002983960264349253640) (lf 81000833945388945089052676)) (node (lf 130304812884133) (lf 1116987276527599660) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259987013) (lf 13422805064) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 738675560435449868) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187977) (lf 3375425) (lf 9076536757075279380502) (lf 1187977)) (node (lf 16174686381) (lf 1135017070347386952) (lf 16174686381) (lf 16174686381)) (node (lf 16174915729) (lf 9150548917749667250206) (lf 16174915729) (lf 16174915729)) (node (lf 9298226494919463764140) (lf 1044920335634071572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537312397) (lf 3252619) (lf 9002983993249698086980) (lf 10537312397)) (node (lf 101717107957911) (lf 138548129792016) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 8265105211006091182126) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641074869) (lf 828759098861748272) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1105927) (lf 1139548160517701820) (lf 1108015261108060268) (lf 1105927)) (node (lf 15637880999) (lf 810737553593761820) (lf 15637880999) (lf 15637880999)) (node (lf 8523341871) (lf 11543756844) (lf 8523341871) (lf 8523341871)) (node (lf 843843) (lf 9150666047623862812768) (lf 843843) (lf 843843))) (node (node (lf 17043571204107) (lf 3473693) (lf 8560036924712169029644) (lf 17043571204107)) (node (lf 34637770711055) (lf 1008913530592428078) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270217) (lf 136353804124246) (lf 14564270217) (lf 14564270217)) (node (lf 136905372803303) (lf 1044920335097200652) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46732801187861) (lf 3342663) (lf 6789194542823244169252) (lf 46732801187861)) (node (lf 16308953267) (lf 1117009266760155220) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 8855220876281263800364) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 137998776188950) (lf 1974385) (lf 1974385))) (node (node (lf 14966579351) (lf 9664225296) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023607) (lf 7822194185559232315408) (lf 66524816023607) (lf 66524816023607)) (node (lf 778333) (lf 8855446060660679245876) (lf 778333) (lf 778333)) (node (lf 69826975162455) (lf 1107982275759226928) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 11208417415) (lf 8389599297) (lf 6124994647185017716744) (lf 11208417415)) (node (lf 1044936280432230536) (lf 774708756708950046) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12953526449) (lf 116560312827956) (lf 12953526449) (lf 12953526449)) (node (lf 1990819) (lf 698140414741495816) (lf 1990819) (lf 1990819))) (node (node (lf 10671480971) (lf 3211559) (lf 6494001589552452780046) (lf 10671480971)) (node (lf 8781442908838841073806) (lf 98966986276916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980293) (lf 7527046286976412385308) (lf 13758980293) (lf 13758980293)) (node (lf 15906726091) (lf 792718756098211854) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3473755) (lf 9076897053841562697766) (lf 1237015)) (node (lf 101716973740181) (lf 1135030264486920288) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 8265060173910305767468) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 1130511269615927332) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1008911880251736208) (lf 89619862372368) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 516147) (lf 7822320286348798918672) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 9150593966940080570422) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 1130538758749208632) (lf 1112522164304265398) (lf 1112522164304265398)))))) (node (node (node (node (node (lf 155653) (lf 8121147497) (lf 1044942876092203076) (lf 155653)) (node (lf 1351843) (lf 10940039198) (lf 1351843) (lf 1351843)) (node (lf 1548467) (lf 9298239956233342550032) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1080963974583681078) (lf 2056395) (lf 2056395))) (node (node (lf 1188959098322862084) (lf 8121098305) (lf 7231871349203642138632) (lf 1188959098322862084)) (node (lf 7181017131) (lf 900827138461597726) (lf 7181017131) (lf 7181017131)) (node (lf 680003) (lf 138550545711156) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1130494775062216712) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745353871) (lf 3375405) (lf 7969786151448175050766) (lf 11745353871)) (node (lf 35737416622125) (lf 954863187500105782) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758931085) (lf 8264925057125391384604) (lf 13758931085) (lf 13758931085)) (node (lf 68727060930637) (lf 85221681184782) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777044238822162438) (lf 3473761) (lf 9076626843361478115376) (lf 10256777044238822162438)) (node (lf 101716973625493) (lf 1135039058432458864) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 9150593961442522431532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 1130531060825522212) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335435) (lf 136905775554777) (lf 130852286480454) (lf 1335435)) (node (lf 15369281669) (lf 14228414548) (lf 15369281669) (lf 15369281669)) (node (lf 4362575917) (lf 131951865233436) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 9150666030031676768320) (lf 14832804045) (lf 14832804045))) (node (node (lf 11476787339) (lf 3211529) (lf 9002893888271801679880) (lf 11476787339)) (node (lf 90673421184014633310388236) (lf 819749701120606252) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7822338331541218279556) (lf 131954281152576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1130534357481406472) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956873) (lf 3408183) (lf 6789149498030877360148) (lf 9731956873)) (node (lf 106114751783085) (lf 1116998271643877440) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679505) (lf 8264916051025648255006) (lf 1679505) (lf 1679505)) (node (lf 132507057823917) (lf 747682760227078164) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1286299) (lf 3162479) (lf 7969876246530466807864) (lf 1286299)) (node (lf 30239992635415) (lf 95667175669776) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068054) (lf 7527136368864564609070) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 112434676557187076642734132) (lf 972868789379727398) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 9463472261) (lf 1040507) (lf 1071984265065775208) (lf 9463472261)) (node (lf 127005875364007) (lf 16912769148) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091053) (lf 98967589650476) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 9150548943038434689100) (lf 14967038111) (lf 14967038111))) (node (node (lf 95117487743109) (lf 3358995) (lf 9076437672385918910476) (lf 95117487743109)) (node (lf 8707709976289488486540) (lf 94566456254508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745221) (lf 136353133035596) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 792718755963994124) (lf 15638257831) (lf 15638257831))) (node (node (lf 82814444134824463330082835) (lf 3178821) (lf 9076590800270807924758) (lf 82814444134824463330082835)) (node (lf 132504104607889) (lf 1080976071694614604) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069563076752) (lf 9150666011339979096094) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 69826438324271) (lf 1130537656821645332) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14832607389) (lf 3187075) (lf 1098997064119550022) (lf 14832607389)) (node (lf 135801968418967) (lf 7526974222785304559632) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441764553) (lf 1008901982499110958) (lf 119311441764553) (lf 119311441764553)) (node (lf 9298276040563618513076) (lf 138000521019440) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1543626759) (lf 8523849841) (lf 1108016360619688046) (lf 1543626759)) (node (lf 12416491657) (lf 918820090991370268) (lf 12416491657) (lf 12416491657)) (node (lf 12819292335) (lf 116559910174766) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1117024657439916144) (lf 1990885) (lf 1990885))) (node (node (lf 25840603750407) (lf 3440927) (lf 9076590794773249785868) (lf 25840603750407)) (node (lf 91277957943850287122137102) (lf 1135014320159031342) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12175328511995280900106) (lf 138553498501216) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175145189) (lf 1130534357749841932) (lf 16175145189) (lf 16175145189))) (node (node (lf 99516339626131) (lf 3457357) (lf 9076861023945032040484) (lf 99516339626131)) (node (lf 31339638579221) (lf 1008923977362178134) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530437) (lf 9297969755648862617644) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584210993) (lf 1071941933532561430) (lf 7584210993) (lf 7584210993))) (node (node (lf 15100797085) (lf 900799095143424016) (lf 15100797085) (lf 15100797085)) (node (lf 136901614297269) (lf 7895990169053459496976) (lf 136901614297269) (lf 136901614297269)) (node (lf 1007711) (lf 8855301946572114755638) (lf 1007711) (lf 1007711)) (node (lf 136905775538391) (lf 138001057890360) (lf 136905775538391) (lf 136905775538391))))) (node (node (node (node (lf 548871) (lf 66528440295481) (lf 1071964473856475204) (lf 548871)) (node (lf 1351717) (lf 11678277678) (lf 1351717) (lf 1351717)) (node (lf 1564851) (lf 1134986279391297552) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 8855337980866691924032) (lf 6510321749) (lf 6510321749))) (node (node (lf 1188989885118226438) (lf 3187075) (lf 7231916385199915925512) (lf 1188989885118226438)) (node (lf 11611234443) (lf 1008913529518686238) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 112162400469046) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1130504670667014152) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854093) (lf 3522861) (lf 8560172033800502018062) (lf 26939175854093)) (node (lf 62126769446959) (lf 1116992774085738550) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306960629957) (lf 8855301932278463594524) (lf 130306960629957) (lf 130306960629957)) (node (lf 59930162339885) (lf 1044920335231418382) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118208171532423) (lf 3309923) (lf 8781532981377116962864) (lf 118208171532423)) (node (lf 6936804533563976614036) (lf 131954482593904) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 1080958477025542188) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 1098968479434702884) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7158066364012550996100) (lf 136905775325369) (lf 135250333057094) (lf 7158066364012550996100)) (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 98966650126366) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 1116998269160849472) (lf 14832738461) (lf 14832738461))) (node (node (lf 42332338626571) (lf 3326217) (lf 1062924286098456584) (lf 42332338626571)) (node (lf 97318390292621) (lf 918828887084204067) (lf 97318390292621) (lf 97318390292621)) (node (lf 12027736550504451858498) (lf 112163608428616) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449944167) (lf 1130538755527983112) (lf 7449944167) (lf 7449944167))) (node (node (lf 11879456911) (lf 3359035) (lf 8781442893991406600212) (lf 11879456911)) (node (lf 11879702673) (lf 105564056043584) (lf 11879702673) (lf 11879702673)) (node (lf 1974497) (lf 9150395795362336374814) (lf 1974497) (lf 1974497)) (node (lf 139104127590605) (lf 828747553519894548) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1286173) (lf 3342703) (lf 1044942872669372484) (lf 1286173)) (node (lf 93694038668630720082395158) (lf 109960827043856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 864786794422992942) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576213) (lf 1062940781927301158) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10000375941) (lf 2056427) (lf 1108013062084804712) (lf 10000375941)) (node (lf 12416508069) (lf 1032259) (lf 12416508069) (lf 12416508069)) (node (lf 4362592303) (lf 112161729380396) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 1135019264740130892) (lf 1843423) (lf 1843423))) (node (node (lf 6346382602072256233604) (lf 3277077) (lf 7231790286609372577804) (lf 6346382602072256233604)) (node (lf 26941189349391) (lf 900827139535339566) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564270277) (lf 123159530176596) (lf 14564270277) (lf 14564270277)) (node (lf 1108016365787996326) (lf 828739305504964620) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 14161207443) (lf 3293509) (lf 1062931982679851030) (lf 14161207443)) (node (lf 3557187603) (lf 1135019264605519939) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 1134993975972691998) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 1130494776001740822) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10551816850382935736334) (lf 3539325) (lf 9076870070726705397868) (lf 10551816850382935736334)) (node (lf 9076653869361651925158) (lf 9297861653864642740240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 8264961099116549947444) (lf 136904298930389) (lf 136904298930389)) (node (lf 9298276040562678857908) (lf 1130531061630828592) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4764917767) (lf 8523817057) (lf 7969624018563054534664) (lf 4764917767)) (node (lf 15637881009) (lf 1080953531236483100) (lf 15637881009) (lf 15637881009)) (node (lf 1581121) (lf 136351119769646) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 130852286586990) (lf 1990887) (lf 1990887))) (node (node (lf 9961448981879698046982) (lf 3178789) (lf 9076861010750892507148) (lf 9961448981879698046982)) (node (lf 105015240155279) (lf 954862087988478004) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679437) (lf 16107159664) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 1130538755796418572) (lf 16175145161) (lf 16175145161))) (node (node (lf 117110136348821) (lf 3424597) (lf 882796791127900198) (lf 117110136348821)) (node (lf 64325255864357) (lf 1135024766928781398) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007239381) (lf 8855301941074556616748) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584161841) (lf 747687708499165220) (lf 7584161841) (lf 7584161841))) (node (node (lf 12953297041) (lf 1008895936393117712) (lf 12953297041) (lf 12953297041)) (node (lf 12953526453) (lf 7379508356586416799760) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 900819989488533558) (lf 1827037) (lf 1827037)) (node (lf 136905775308983) (lf 1062950677531951160) (lf 136905775308983) (lf 136905775308983))))) (node (node (node (node (lf 1204357) (lf 8121131065) (lf 1107993270875504708) (lf 1204357)) (node (lf 10773348927599370608674) (lf 12885426211) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1466539) (lf 98966515908636) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 8855355995265201438784) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731907717) (lf 3293443) (lf 7231952413996934955016) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 1134996726899245086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 136351656640566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 137997836664840) (lf 15906709733) (lf 15906709733))) (node (node (lf 1224988445433233416) (lf 3506479) (lf 1071934784022298638) (lf 1224988445433233416)) (node (lf 62125695672337) (lf 100066497904694) (lf 62125695672337) (lf 62125695672337)) (node (lf 1663119) (lf 7822338307344378200092) (lf 1663119) (lf 1663119)) (node (lf 110016382146554406048989228) (lf 1130534357884059662) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870386419851410) (lf 3228009) (lf 1107982273275805744) (lf 963870386419851410)) (node (lf 9002857884217955877012) (lf 136350381621368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 7084369475098456277038) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 792724804284579878) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483101701) (lf 136904835801273) (lf 1062968269717995608) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 15033983072) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559221) (lf 116558836432926) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 9150539933640156676168) (lf 8523620447) (lf 8523620447))) (node (node (lf 42333143932933) (lf 3162383) (lf 8560262102494514708488) (lf 42333143932933)) (node (lf 97318390243469) (lf 1008913530458210348) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736550504384708614) (lf 131954818023496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 666609718919331852) (lf 7986864231) (lf 7986864231))) (node (node (lf 1187981) (lf 3506491) (lf 6125057705276382412822) (lf 1187981)) (node (lf 132503030849681) (lf 1008916280780783688) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174915785) (lf 7896125284738862252062) (lf 16174915785) (lf 16174915785)) (node (lf 9298240007368016167084) (lf 85222083837972) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10478164998020038606868) (lf 3424627) (lf 8560262135479863541828) (lf 10478164998020038606868)) (node (lf 93696104730989123407757334) (lf 123154966773776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 7896125293534955274286) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104933028021) (lf 1130537658029604902) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 13221666949) (lf 1139548161054703836) (lf 1099008061853302892) (lf 13221666949)) (node (lf 11879637129) (lf 878296495806578716) (lf 11879637129) (lf 11879637129)) (node (lf 4228309023) (lf 131952938975276) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 9150666042126304673878) (lf 876645) (lf 876645))) (node (node (lf 7527046286980775231620) (lf 3375389) (lf 9002749775282748817420) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 1008901980485435427) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502109321) (lf 14228111444) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196222757368004680) (lf 85221546967052) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 29139004465171) (lf 3227975) (lf 9076861016248450646038) (lf 29139004465171)) (node (lf 12148170899) (lf 1008922875703066708) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 7822203208151649861676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040943791) (lf 1130504671606538262) (lf 16040943791) (lf 16040943791))) (node (node (lf 86441664369572064459407374) (lf 3506559) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1515577) (lf 6715389541134645952528) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570708) (lf 8265060178308352278580) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 66528440148023) (lf 1130534360165761072) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 11208302727) (lf 8523620417) (lf 7969633025762309292040) (lf 11208302727)) (node (lf 1044936280432230564) (lf 1134992876326379548) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12953575601) (lf 105565196386356) (lf 12953575601) (lf 12953575601)) (node (lf 1925315) (lf 1130481580922486792) (lf 1925315) (lf 1925315))) (node (node (lf 10671497359) (lf 3309861) (lf 6789077437138304417806) (lf 10671497359)) (node (lf 131403384938639) (lf 1080971125033140276) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124496039062568972) (lf 7895918118056491204636) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976939) (lf 738675560569667598) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087049461892) (lf 3277145) (lf 1071947978161831974) (lf 954862087049461892)) (node (lf 93091568025198314593337364) (lf 1117015863829921888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 7822320301741961707564) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194345) (lf 828752501791981604) (lf 16175194345) (lf 16175194345))) (node (node (lf 105563720745104) (lf 1116999919636250640) (lf 105563720745104) (lf 105563720745104)) (node (lf 1116998273120780468) (lf 7379517363785671557136) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810587) (lf 9298122883533751631926) (lf 1810587) (lf 1810587)) (node (lf 1117028513516011702) (lf 1098979474550980664) (lf 1117028513516011702) (lf 1117028513516011702))))) (node (node (node (node (lf 1204359) (lf 8121032761) (lf 127553751547974) (lf 1204359)) (node (lf 11611185285) (lf 13423108168) (lf 11611185285) (lf 11611185285)) (node (lf 2056363) (lf 112160655638556) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 8855446067257749012544) (lf 8389369885) (lf 8389369885))) (node (node (lf 1006739467) (lf 3482023) (lf 7969876220142187741192) (lf 1006739467)) (node (lf 59926672416805) (lf 783720904101576748) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 112163071557696) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1130531058946473992) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 3309873) (lf 6124994653782087483412) (lf 79724190736521)) (node (lf 11216124826914795126800) (lf 1008911880586788928) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130856783528078) (lf 8855446047466539712540) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057873069) (lf 698140415546802196) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269787) (lf 3178861) (lf 8781713125362212110384) (lf 1269787)) (node (lf 31339772796951) (lf 138551552360572) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 9150404811357684154414) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727597867061) (lf 882796796832153638) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 4630618117) (lf 9187586568371679461560) (lf 1130537661385048152) (lf 4630618117)) (node (lf 15503581351) (lf 16107724912) (lf 15503581351) (lf 15503581351)) (node (lf 12685058221) (lf 136350046027806) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 8265096220299510841420) (lf 8523603999) (lf 8523603999))) (node (node (lf 81000834017446539126980612) (lf 3375377) (lf 9076770936559321677832) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1116999921515298860) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 116561923440716) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1130493675819008012) (lf 7986798631) (lf 7986798631))) (node (node (lf 11879456905) (lf 3408193) (lf 747680006213517334) (lf 11879456905)) (node (lf 106114751766673) (lf 109964250038344) (lf 106114751766673) (lf 106114751766673)) (node (lf 16175079625) (lf 963857190132301854) (lf 16175079625) (lf 16175079625)) (node (lf 9298240007367613317292) (lf 1130531059751780372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12684861589) (lf 3277175) (lf 9076861041537218084932) (lf 12684861589)) (node (lf 105015777091735) (lf 9664708624) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601495457864) (lf 9150548926545760272430) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104664461525) (lf 1130504673351368752) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1006706695) (lf 9335178535360133824700) (lf 1108015258960576620) (lf 1006706695)) (node (lf 15637733513) (lf 819744752848519196) (lf 15637733513) (lf 15637733513)) (node (lf 8523341855) (lf 98967723868206) (lf 8523341855) (lf 8523341855)) (node (lf 843811) (lf 1080987064327864416) (lf 843811) (lf 843811))) (node (node (lf 25839664226315) (lf 3490077) (lf 6789194529629104635916) (lf 25839664226315)) (node (lf 61026049777679) (lf 1080959579020197934) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012041) (lf 138552827412566) (lf 15638012041) (lf 15638012041)) (node (lf 16175145191) (lf 1130531059214909452) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801122309) (lf 3162443) (lf 9002803831672416895012) (lf 46732801122309)) (node (lf 16308920467) (lf 1117009268907638868) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 7527082324569524437036) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 1130522263792844822) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12819095695) (lf 774708755769425936) (lf 12819095695) (lf 12819095695)) (node (lf 1405189058262908980) (lf 8855211853688846254096) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 761939) (lf 9150593965840568942644) (lf 761939) (lf 761939)) (node (lf 69826975162423) (lf 1130538758212337712) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 747680011046158471) (lf 8389533793) (lf 675614715594063880) (lf 747680011046158471)) (node (lf 1044936280432214152) (lf 783715955963707422) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 869299194305118384) (lf 117659824472116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 1130485978969063432) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222795) (lf 3227943) (lf 6789149494732342476814) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 107214464335924) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 8264916049926136627228) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 1130500273023090702) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327059) (lf 3539291) (lf 7969822198936891752496) (lf 30238650327059)) (node (lf 134702591025331) (lf 123156242088032) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 8855355984270085161004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177905) (lf 90170355925028) (lf 16175177905) (lf 16175177905))) (node (node (lf 123158188507280) (lf 107212048416784) (lf 123158188507280) (lf 123158188507280)) (node (lf 516139) (lf 7896107262643771342864) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 9298167919530025418806) (lf 1826971) (lf 1826971)) (node (lf 2039929) (lf 107762541969476) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 90119) (lf 8121147481) (lf 1130531062973005892) (lf 90119)) (node (lf 1368227) (lf 10603749406) (lf 1368227) (lf 1368227)) (node (lf 1548459) (lf 1080943083862753296) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 9298276005921082507318) (lf 1663131) (lf 1663131))) (node (node (lf 9740205138888510980100) (lf 8120967233) (lf 747672309632122888) (lf 9740205138888510980100)) (node (lf 3154468875) (lf 918823944785068062) (lf 3154468875) (lf 3154468875)) (node (lf 1614019) (lf 12080627764) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 792718755695558664) (lf 7047258149) (lf 7047258149))) (node (node (lf 6420178585566483398790) (lf 3391789) (lf 9076590795872761413646) (lf 6420178585566483398790)) (node (lf 26941189365777) (lf 963877534855512118) (lf 26941189365777) (lf 26941189365777)) (node (lf 15906611405) (lf 7822230220953321111580) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930605) (lf 137998239318030) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615985488019) (lf 3514795) (lf 882802288686039088) (lf 100615985488019)) (node (lf 134702591025317) (lf 1135039060579942512) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 1008900882987483180) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 111830139851395719213236274) (lf 1062939682415673380) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1597579) (lf 136905775554745) (lf 138004682096710) (lf 1597579)) (node (lf 99517413499013) (lf 14227767363) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575901) (lf 136349911810076) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 9298239982621621616704) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624500363) (lf 3227913) (lf 9076680864566774104072) (lf 13624500363)) (node (lf 90673421238059478307651596) (lf 864785697394393132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 136352327729216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1098963530357309448) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015049) (lf 3424567) (lf 9002758786880050085908) (lf 97316511015049)) (node (lf 97318524526737) (lf 1116998268757762112) (lf 97318524526737) (lf 97318524526737)) (node (lf 1843401) (lf 9150359766565317345310) (lf 1843401) (lf 1843401)) (node (lf 139104396091597) (lf 1130494775867523092) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1302683) (lf 3244399) (lf 972878680487936056) (lf 1302683)) (node (lf 65424633258023) (lf 98965710602256) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568621101206) (lf 7822284274044454305838) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139104933028083) (lf 1130522264866586662) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 10000343173) (lf 1007731) (lf 1130534363923857512) (lf 10000343173)) (node (lf 127005338427527) (lf 16912449603) (lf 127005338427527) (lf 127005338427527)) (node (lf 16980091037) (lf 100067101294636) (lf 16980091037) (lf 16980091037)) (node (lf 1826975) (lf 963882478899740748) (lf 1826975) (lf 1826975))) (node (node (lf 95118293049477) (lf 3424531) (lf 6051198665889813790732) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 107213927465004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166948361) (lf 138552156323916) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 792710508485935116) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 3195205) (lf 828744799506333718) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 1080976073842098252) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728595) (lf 9298239963929923944478) (lf 1728595) (lf 1728595)) (node (lf 69826438291503) (lf 1130538756333289492) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121506572181645) (lf 3219847) (lf 1108015258624950342) (lf 121506572181645)) (node (lf 105015642742935) (lf 7822122127965194256400) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 9298239972726016966702) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298276040563618382004) (lf 972874286937866288) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 2617368583) (lf 8523849825) (lf 1130538762373087342) (lf 2617368583)) (node (lf 15637880997) (lf 918841536836894748) (lf 15637880997) (lf 15637880997)) (node (lf 12819292319) (lf 117659421818926) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 1135039055949430896) (lf 1876163) (lf 1876163))) (node (node (lf 81604190059559036492267526) (lf 3473695) (lf 8707836057283482812428) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 95668451393582) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679563) (lf 15033417824) (lf 1679563) (lf 1679563)) (node (lf 136904835899593) (lf 1098963530625744908) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108525670547) (lf 3490125) (lf 792724798580326438) (lf 117108525670547)) (node (lf 29140480991253) (lf 1080981571400237142) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771155) (lf 810742499382820908) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194665) (lf 1130534358420930582) (lf 7584194665) (lf 7584194665))) (node (node (lf 12953313425) (lf 900809545336029200) (lf 12953313425) (lf 12953313425)) (node (lf 12953526455) (lf 9150368766067990708240) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 9150449851752004452406) (lf 680011) (lf 680011)) (node (lf 136905775538359) (lf 1130522266074546232) (lf 136905775538359) (lf 136905775538359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 66528440164409) (lf 1130534361507938372) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 12080930868) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564843) (lf 86871887822876) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 9150485886046581620800) (lf 6510321741) (lf 6510321741))) (node (node (lf 1188989885118226436) (lf 3195139) (lf 792708305905909768) (lf 1188989885118226436)) (node (lf 15772000427) (lf 1080950779504255006) (lf 15772000427) (lf 15772000427)) (node (lf 46734412161093) (lf 117659958689846) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 882790748243132424) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854089) (lf 3359023) (lf 972855590743752718) (lf 26939175854089)) (node (lf 62125695688721) (lf 1116999922186387510) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886822541) (lf 864776898818342940) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 1130531059349127182) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782210711) (lf 3342691) (lf 972874282441424944) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 1135043456478969976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 9298276000423524368428) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 1130537657895387172) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1089541) (lf 136905641238745) (lf 138005219033158) (lf 1089541)) (node (lf 10846928735012479320070) (lf 15033172003) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4094009373) (lf 105563719991326) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1135012667670364224) (lf 16980353181) (lf 16980353181))) (node (node (lf 24740957921293) (lf 3178765) (lf 1071931485487415304) (lf 24740957921293)) (node (lf 95119232770189) (lf 918828892922937388) (lf 95119232770189) (lf 95119232770189)) (node (lf 12027664485213765386246) (lf 116561655005256) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986815079) (lf 639588114712608780) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731940489) (lf 3391803) (lf 7969876226739257507860) (lf 9731940489)) (node (lf 16174686383) (lf 107215269642304) (lf 16174686383) (lf 16174686383)) (node (lf 1843345) (lf 8264961087021922041886) (lf 1843345) (lf 1843345)) (node (lf 139104127590573) (lf 1130504671472320532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 33537050976269) (lf 3408241) (lf 1062957271447289924) (lf 33537050976269)) (node (lf 93696104730989123407855654) (lf 112159850332176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 7896107279136445759534) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664576181) (lf 1130533259983028262) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074117765) (lf 2072701) (lf 1130538761970434152) (lf 11074117765)) (node (lf 11208532105) (lf 1597566) (lf 11208532105) (lf 11208532105)) (node (lf 4362592287) (lf 116559775957036) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 8855446078252865290324) (lf 1843421) (lf 1843421))) (node (node (lf 7526974222789667537028) (lf 3162391) (lf 8781316788803793485836) (lf 7526974222789667537028)) (node (lf 61026184060971) (lf 918829992434565166) (lf 61026184060971) (lf 61026184060971)) (node (lf 15638012101) (lf 131955623329876) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 1130504670935449612) (lf 1908841) (lf 1908841))) (node (node (lf 14161436819) (lf 3342661) (lf 1071939182068809750) (lf 14161436819)) (node (lf 7717953587) (lf 112161125810252) (lf 7717953587) (lf 7717953587)) (node (lf 16309199059) (lf 6641611587432091074604) (lf 16309199059) (lf 16309199059)) (node (lf 16175194343) (lf 792718756635082774) (lf 16175194343) (lf 16175194343))) (node (node (lf 10551960965571011592206) (lf 3359103) (lf 9076897092324469669996) (lf 10551960965571011592206)) (node (lf 9076653869361651925142) (lf 702640715162943504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 8855301945472603127860) (lf 136903762026697) (lf 136903762026697)) (node (lf 2023543) (lf 1062946279485440048) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4765048839) (lf 8523817025) (lf 8707493781512778776584) (lf 4765048839)) (node (lf 15637815433) (lf 1080949679992627228) (lf 15637815433) (lf 15637815433)) (node (lf 4362543153) (lf 138550143057966) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 630578716434595848) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387271) (lf 3195173) (lf 6789068429939049660430) (lf 96216999387271)) (node (lf 131404458762415) (lf 1008905283517022260) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551661581) (lf 138555109113976) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016073) (lf 698139315632504846) (lf 16712016073) (lf 16712016073))) (node (node (lf 810733704834072708) (lf 3539285) (lf 7969876236634862157862) (lf 810733704834072708)) (node (lf 64325255864341) (lf 117660831432790) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237781) (lf 9150449846254446313516) (lf 121510599237781) (lf 121510599237781)) (node (lf 13577312605488510992432) (lf 1130494776941264932) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 15100780689) (lf 1008913528579162128) (lf 15100780689) (lf 15100780689)) (node (lf 136902151184565) (lf 7822230214356251344912) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810643) (lf 8265060179407863906358) (lf 1810643) (lf 1810643)) (node (lf 135805189939383) (lf 1130533261190987832) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1335429) (lf 66528306077785) (lf 1130538759554515012) (lf 1335429)) (node (lf 10773348923200854310916) (lf 12886237248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1466523) (lf 100066027552796) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 918839885556187200) (lf 6241820701) (lf 6241820701))) (node (node (lf 13490004101) (lf 3326211) (lf 828737102924939272) (lf 13490004101)) (node (lf 1417261) (lf 1134993975838007326) (lf 1417261) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 138550679928886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 972862740790706184) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225005488064806924) (lf 3178801) (lf 1107963581578133518) (lf 1225005488064806924)) (node (lf 62126769446929) (lf 107214598553654) (lf 62126769446929) (lf 62126769446929)) (node (lf 1958111) (lf 8265060165114212745244) (lf 1958111) (lf 1958111)) (node (lf 110016824881924623630434348) (lf 1098963530759962638) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 963870385950048390) (lf 3260777) (lf 8560262124484747264048) (lf 963870385950048390)) (node (lf 9002857885867424645268) (lf 136352529105016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 7896026214343152943150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1130500274633703462) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 1121531563521933528) (lf 1130533263338471512) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 16107044899) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559213) (lf 117658348077086) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 9150666034429723279432) (lf 6510338079) (lf 6510338079))) (node (node (lf 42334217805837) (lf 3211535) (lf 8707836055084459556872) (lf 42334217805837)) (node (lf 130304007577765) (lf 1080958479508570156) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 136352864600136) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1130484879725854732) (lf 7449927751) (lf 7449927751))) (node (node (lf 11879456909) (lf 3522875) (lf 738672806958759958) (lf 11879456909)) (node (lf 12953460909) (lf 1080973874818842696) (lf 12953460909) (lf 12953460909)) (node (lf 13758963857) (lf 8265060166213724373022) (lf 13758963857) (lf 13758963857)) (node (lf 8855504637150434525356) (lf 137998641971220) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10478164998020038606860) (lf 3277173) (lf 8707836088069808390212) (lf 10478164998020038606860)) (node (lf 93696104730988573316399126) (lf 131951059927056) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 8265060175009817395246) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641205973) (lf 1107976778201088038) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13221798021) (lf 1139548161054703804) (lf 1130537662727225452) (lf 13221798021)) (node (lf 15637815463) (lf 783715955829489692) (lf 15637815463) (lf 15637815463)) (node (lf 8523341879) (lf 136350985551916) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 1080981566769725526) (lf 942181) (lf 942181))) (node (node (lf 7527046286980976582788) (lf 3391773) (lf 6494001588452941152268) (lf 7527046286980976582788)) (node (lf 25841409253391) (lf 1008901984982138926) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 123159664394326) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196226605860044872) (lf 137998105100300) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 46731190509587) (lf 3260743) (lf 9002758795676143108132) (lf 46731190509587)) (node (lf 16308936883) (lf 1008922877850550356) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 7895990184446622285868) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 1130511268676403222) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546511) (lf 107214463729699) (lf 10671546511) (lf 10671546511)) (node (lf 35737953558581) (lf 7379472327789397770256) (lf 35737953558581) (lf 35737953558581)) (node (lf 1117015867454570696) (lf 954862085505450036) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69826975260759) (lf 1098975076504469552) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10134610055) (lf 8389599345) (lf 8559928836122088685576) (lf 10134610055)) (node (lf 1044931881714614408) (lf 89620667678748) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12953559225) (lf 109963242962996) (lf 12953559225) (lf 12953559225)) (node (lf 1925283) (lf 698139315229851656) (lf 1925283) (lf 1925283))) (node (node (lf 11745239183) (lf 3326245) (lf 675618014128947214) (lf 11745239183)) (node (lf 7010555477762724118670) (lf 1116991674574110772) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285601153036) (lf 8264852999531353325596) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315742795) (lf 747682759824424974) (lf 7315742795) (lf 7315742795))) (node (node (lf 7822230220957683957892) (lf 3359067) (lf 1107976775717666854) (lf 7822230220957683957892)) (node (lf 93091568025196665124454420) (lf 1117015865977405536) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510330671253) (lf 7896107278036934131756) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194289) (lf 1130504672546062372) (lf 16175194289) (lf 16175194289))) (node (node (lf 123155906789520) (lf 1134996725959720976) (lf 123155906789520) (lf 123155906789520)) (node (lf 499763) (lf 819734305474789392) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 963870384271835190) (lf 1827027) (lf 1827027)) (node (lf 9150697582724241866934) (lf 1130537659237564472) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 1335431) (lf 8120901689) (lf 138004279394374) (lf 1335431)) (node (lf 15369347237) (lf 13423370312) (lf 15369347237) (lf 15369347237)) (node (lf 2056347) (lf 116558702215196) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 9150593972437638709312) (lf 15101305045) (lf 15101305045))) (node (node (lf 5033287691) (lf 3514795) (lf 8560172030501967134728) (lf 5033287691)) (node (lf 59926672416781) (lf 878297596391964716) (lf 59926672416781) (lf 59926672416781)) (node (lf 125907571875973) (lf 116561118134336) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 1062934733338279944) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956877) (lf 3391797) (lf 9002686729286012026900) (lf 9731956877)) (node (lf 11216124835161333678096) (lf 1008913531800387648) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1679561) (lf 9150593952646429409308) (lf 1679561) (lf 1679561)) (node (lf 139104127639757) (lf 1130485979774369812) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 237595) (lf 3195245) (lf 9076861030542101807152) (lf 237595)) (node (lf 31339772698647) (lf 85771570872336) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568621101266) (lf 9297978763947629002798) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66528305913909) (lf 1130511269750145062) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 2483200005) (lf 1121531562716496056) (lf 1130538760896692312) (lf 2483200005)) (node (lf 12282290311) (lf 16644333688) (lf 12282290311) (lf 12282290311)) (node (lf 12685058205) (lf 138549069316126) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 9150539935839179931724) (lf 15101321431) (lf 15101321431))) (node (node (lf 95117487743115) (lf 3408145) (lf 9076861008551869251592) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 1135001675037114412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745223) (lf 117661435084876) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 747682759690207244) (lf 6912794663) (lf 6912794663))) (node (node (lf 1450129) (lf 3473729) (lf 9076545764274534137878) (lf 1450129)) (node (lf 132504104607917) (lf 954875282128011340) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101141137) (lf 8855446048566051340318) (lf 15101141137) (lf 15101141137)) (node (lf 1957999) (lf 1062934734143586324) (lf 1957999) (lf 1957999))) (node (node (lf 14832345237) (lf 3309943) (lf 1044953867785797702) (lf 14832345237)) (node (lf 101717107859607) (lf 6420169578360718196752) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498056) (lf 8855446057362144362542) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104664461493) (lf 882802294390292528) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1543577607) (lf 8523800687) (lf 1130538762238869612) (lf 1543577607)) (node (lf 12416589989) (lf 864780749122306076) (lf 12416589989) (lf 12416589989)) (node (lf 12953575607) (lf 105564793733166) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 9298276029010826690656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 17043571204103) (lf 3522845) (lf 7969786150348663422988) (lf 17043571204103)) (node (lf 91276186993368266130636814) (lf 1080971124630487086) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906121) (lf 14362329174) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 1062934733606715404) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10182836931262867980292) (lf 3375437) (lf 882795691616272420) (lf 10182836931262867980292)) (node (lf 8929043885775664726162) (lf 1135023665269669972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 7822230229749414133804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 1044920335768289302) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191210140077751713934) (lf 878296495001272336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1405189058732695606) (lf 774698309201002512) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 761931) (lf 1008905281033994292) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 882806692436803640) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1122313) (lf 8389533761) (lf 7231862342004387381256) (lf 1122313)) (node (lf 1400875) (lf 810737553727979550) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 738675560167014408) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911367) (lf 3260711) (lf 747675608167006222) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 878307492667850806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 9150359765465805717532) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 828747553117241358) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836371475) (lf 3318163) (lf 8560118009296671146032) (lf 47830836371475)) (node (lf 99517816152213) (lf 123158389571680) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 8265096202707324796972) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175145137) (lf 137999715713060) (lf 16175145137) (lf 16175145137))) (node (node (lf 123158188490896) (lf 10940022812) (lf 123158188490896) (lf 123158188490896)) (node (lf 417835) (lf 954842294296150032) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1008906380545622070) (lf 1728715) (lf 1728715)) (node (lf 8121147509) (lf 138001863196740) (lf 8121147509) (lf 8121147509)))))))
set_option maxRecDepth 524288 in
private def p36724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c91a914903560efc1e483c70786108481788091fc9464e02d810903ae0bc4040806305e60ba4083851b0a3206ac91a83c9078e0f0c8a484210c02409c817859f10be32ec2e58cf0a29311e40fe81f50a5a110c1a342f380b604240eb82f103b6044404080631f863f1428d82f323260f241e383c3232a10848a4922d03f90bc605282f1020d48b621c81f72293149c8a442f3a46a146428a81d705e20bcc11c8191191648b491c814d0a4e0714919c43903ed00360068001246549361ad8420a4970d4c1e641c58c120714210524583ae4914083524980aa05d2923c57b02e949160118192a4871104222822aa47f27144c85151912625d42de514990be32ea44dc297068d188e4d4892a83b70e64088808100be0184031805d00b6002c000889b03b643dc8a49141227a0ba410382490cc219ac35586cb0d8a092c1299151229644dc8a38687101a1b544c9889111de085c14b82a1247e45320edc39902120184031805d00b6076c87f92350222018403181db22ce01741cc82ed821202ac02d82ec838b071432781fa85db43fc17382ed03ae3e8c7d0922d0c4611e4210510f890e081402b802c83b7226c1cc811101020424031805d00b6002c000820703b60924330866b0d561b2c362910f2216440c88b91110496094c87c91090d0e203436a8993112223bc10b82970542444c91fc503246f1df439b510f80b648d2878c66f0cc212ac28f84a883b7226c088810900c60174921910b22060bac87884cd0ca248fc19584fb03fa076c28e50f180ba018c88a839900b6443c923805d00c6443c88a8487040e016c321851d09d6095c1299111221248dc922802d028e43c2923c197028e43c41299245221148de040806300ba015c02a90f9246e43c2922c08100c6017412b824b222243e491bc36b246d490e1cc81110212018c02d81d705d20bc41798fc31f8a064491685150a3205342108609038a193c0fb52378016000435688210d0e48da465c9c7119526964e289a4a4833c547898608a47b193c2808544a46f1b5410c9227a442264a47bc6a700ae129a44dc3990222020402f806100c6016c44d88f7244d25364bf894c91ef226c1cc811101020424030806300ba016c91a910321fe081c12486cb0d921b141258253222e445488890f911ee442291ac1d70322008c0835227a28244f410382490d961b24362824b04a645448a7914b226e23dc8a35221938e23ba47bc80d11ed226e1cc805f00c2018c02e889b2442489c1cc889b24420424055806100c6017402d8623040e0bac1749235222a3c1432881ff03fa191c28e84890be2139c27484eb247e1364888923d0392051c0cb802d0b9648dc0b483f5221148f62238443247948fe1978544a47b14a426c87392222444c277875d1985188e7d0862321fd48d6031805d05d60ba491a9114a46f0184031805d21fe02042ce9117101a23dc12590f8a46b0184031805d21fe020488782570496094c88890f92212208447b52218222042402f806300ba016c8a080ab22063f0c311c1d70a2a14640fe81f5032248ac311814d244147ee0a38053071605d247bc6ad0d0a002c00091fb0daa02cc4cd82171133226447b40a9835602a2919c6850daa47e424b5227a1ee0ba489e5225935225d2910c6090816072244dc081021248cc44d81ad016207dc29085271959238691388e0913748d4919846124420e6408880810156017c030806300ba016c1959237113610e40f881a5244a0a2c8a0922b245a07242f98420a47348b47e28420a44b314c625852910e2315244dc32b08c2303c60881a1039a10dc14588e523da226c9128c14a46f0cac2308c2b0872316c145921f034207348f688e5190e226c912c34b124e48941d65235a4660e640888081021202ac02f806300b602bc059832b246a48e460d8cad034a10e491b5239a47207c428f8529198248ee4388cc2a473307429981f6a46b48d421c81a500b6018c02f83990656332491bc62d039248ac8a05235983a07dc2998c1aa4670444195806300ba440c02f806303ae4502918c207049148be21a847ca45b052c0c8522b828e0642910d2210896115c6555229820a0bf2913c9d11301059e0b5816700594886040845508ae487c0589220a44b0f5423e522383d607c460752219976147c664521fa40a310290ec43708f9486e40e876ea4332524459c9bb116547ee35691faa42f0fcc67848cd935223324d0c9bb134148563c487c2a427212442d5211938e251a907c9a1137625224b8c9d112e1483646b8982a417260c483c9cb120d25ce44d8972a40f481c6205209865611f2903ccab240b078c6155203929a25fc47a5201886e47c28ffc921138623628fec3f30dde20fa8fdc00d00021a1424a86d523f3251c4e38992a3ef0a2c17c51f58d861bc24d8c6c70fe5227644e89b0a3e708241058420a3e30a2c16251ef927a235e4e588d6a3db086c21e82be923f272c48f51eb8912122c30449e793d2279c01651e98a92165a8f3c37923c5479638382a6a3c70a2c21e8420a3c30d2c1d851df8d4612a24c4c8ed1283271447c48a191422502446c88d1312197a489c9b31225243e4e8890e9393272c4e451dd93a223828edc9d511d3261c47449cf93a2273a8ecc43d0581227e44f88dca3af067c05781b723ab045c46b89cb117d474e37f841b0c11) (ReplayFast.packedGroup 6 0x80c35f8234a59711bc18f52c989a612a28b9c203073e45cc04652c780664502962c2d104654b0e24082030d7e08d425983990b121fda960c959255208ca95fc93912b645fa95ec1bb009a035a95dc4810d76163425944af8902163c25752b990361b52945d28b12054ade1cf881906de1ef493a52b580220084351857109514ace94b808aa56325444e288a301154abe2b98170a55b48444a952ab871205d2954c97f12014a9e92c8944a54b19cc3ac459b8d021b522ccc59b0b321822951d29d0da94a8636a929f89624a7687f8990a5370b4c119529988fe1a3c2ac8496a52f22b494ac93912b612c22d3c481095d16962d285f70b4d4a4e3c486a30cf94a462ad8496a2271a8c2b89112a3bf121c8ef400580be0614002808aa51f01340dd919aa51b0eac93a528b9272266c368528988f607d2943c58f19614a1635d859309654a0e93980632503266493fc08b07a725fc45543d187a210341e9411d808a0474929492b840224aa93ac20324e903d60cb8195002a03d404d527d91fa22e64dd88b8a4f700540088190a4f3080c1199277a2d6022a93ac6b300d608d2468c20302860e7c11a87cd830a23fc1cbc9a911a10e4e1cb840507251f1e321859e8333133c34c86f0832b066400e81948e7b051c0b746658f9a19943e347398e7a198c39c490993662422486c943121949ce35886d4a4e31a9c115456b8ad61822937c0a1019949b63c487c4a4d71e2435187c4a4d3121c353822b02ca05b401680c30955499e23283caa4cb19ec01652638cc2198c3ac526190e2310292fc0b31a2d497649c899aa4b70e040b75259938a25442584217840200ec1508216a4af051c0ba525582da0e42929c0a101a11fe63c487c88feb1fd433687f8a4a3081c124c6cb049124de2008943126d249e4e18926a49f1f543e88c98851b0b04164828d019d48e63f987f107921682916c7a11999466e05080ce92eb06ac0d280ce8a9f153c3ca437b86f605ba178c9750eb10bb617682f0a32f0824146802ca32b12c488b808ca283018c8a05193874208d28c2c01f0cf945fe35f84b1890212c28bec48100de12ca4dbc9a9136d45de204841b057d45d610386c90cf945ce11a916b9282228a8b3c14d0b3215528a7c265057d453604488ef91de452e4e388a4932b265448dc9bb123545263698233228f25044c84917938a245a8a0c481096244de044911792a2271445151159fee0dac7a2496d938625b2889c48709aa012c254478f8f1e1822884c4d30de1125623f8494a207120425650ff938a254287cc201042d43de039809a8f17212c3c54975851610823c5c78b0c1124ae1b58687007e0862494c685098a1b523dec3dd11f2271449445df8f82216206bc14702e1034e069801301ad13e63de87ad0cf913d627a85df09f1224e42486270f662172448c59712e62392447c88f1cb6218c72e488f90ee338a42dcce119ca2194673480799c2339443f8ca28b7f18ac42d43bd9092216442d87890d3a19f20bcc3330f0105ce0b9801502f10eee02a84a485e7003c448888e85e3465c8bf880f23350bb6176917d101a4662176c82110164612175c6990945076e3b186ad0dad071634382168017017c031805d038a43dc005851b229d002e0e2805f00c6018489e81112282095c8a5800b04a620748a3400b838a017c0318061227a04448a0825722961ab40e2805f00c6018489e81112282017487b82e904ae452c0ed80810212002c000824b04a644dc8a386870daa264c4cb8891112623bc495821707be0a5c150846d068e1df48a642e78aea17520e2c06100c6017417590ff038a146c8ba41c580c2018c02e82eb21fe075c7d1811122ce3e84084805b05da07141738107014a0bc41799171248a1674404917685cf075c173917105e7207c8b583c1100e45da173c651065607f20e2c2ed00c2018c02e82eb21fe075c7d1811122ce3e840ed80810212016c0e28107014a0b9c178d16b07760ef48a4842085cf0184031805d21fe075c02d8107014a3e8c7d09245229216241788893132e0f1c8b9877f05ce10841e2917710be32ec3778cf085cf11d417941c585da018403182eb038a45ac1e0917710be0fac67841c58222018403182eb22ce017487f82e705da11940eb81db0102042402d85150a3207144498997078e45cc3bf832b05e707f42938cbb193621cc65a41c59f463e8449582f107be162423681c503250bc6495897507be11b40fe86490ca216fc8b842ed85da016c02e806300c20424175923521fd0bb6030806300ba0bac08882ed22cd07160a5814d03890bae088806300ba016c10382f1220643e488a82eb0d92095c1249111077e0f2488491170d5e203417950f98222018c02e82f1220643e41df83c92212445c889880d04ae4442889c2f100c6017487c83c9222e1ad411c82f2a1f30444031805d05e2440c0ed808100b6464c88990f8a3270bc4103805b2326092435582f2a3270444031805d05e2440c0ed80812227322c28f8323191a02cc62350f984ae444410382490d96094c88b880d22110bce031805d0222440c12b911103b60204084800b0002092c12990f922121a1c36a8993132e224444988ef1256085c1ef8297054211b41a3877d22250bc6084805b05e20bcc1749244878f1ab43b086d685e3016c08481d705e2018c8c982f305d2)) (q (ReplayFast.packedGroup 6 0x48e207ac07701e949e60309278a507130c9415269840a49a28ebc42f23ad48fe026923ea2931acc8a4525b8d664d32922c6b326dd48d635b92c08f7b01843de51e589824a1a156c06d0559474e037930ca21301dc91a49d180ee49124e5c84d23a5271e21891e4938b121c95149c3897e4d624dec05d26a126d61d093129367018499749a98ebe4be24c7c061258926362439292930f20cc97e497f80de4bca4bec481250925ee037931886f705241bd49798292496a0e2c2010389177e42485de92cf1a6488441b5833e06d20e6c1a10399074e0d081d290a7210c429421584020852109c201042508661008218836f067c0db41b9833e06e20d8c19f036106ce0cf81b2892711fc249449988fe12620eac1a103a907460d081d0839f06840e74237840608da117c203045d12ce24084b28467080c1194231840608c2430c84510c112d624084b4928713149be48eb928623aa46fc94311bd230e4a188c29273261c4b348979272225a456c939115922564bf889492b325fc4ac48bb92fe22ea4b2c9b312c923064d988c08f0f270c3c3488b9386222a490c9c3124124c64e58930918b272c462496193962582499c9d1126505164e88144924727444914977935226f2458c9c7116113964e284e4801f27140074787936a1e1a32fc98f0cbd25764c6865e8bd725f42f5493592f617aa499c9770bd524c64bc85ea89cb25742724401926a1002497c9310801231e4998400918b24bc2004145918a0512445c8c70289003e445800e912b22540074897912e003a9b6c06925c54b3603792cca5bf130496f5271840a49c22a7c84b0a9d085e3468216a2cf122c8b3517f80de45fa2dfc8490b7d0eee24383baa487081492142eb890e0baa0a8c1a902a11e564258794852b082414a41c9834a0722115c2050455129624384a48957121c25546ff909a1bfa42cc84910b1215e424885690ab212442a435f84160d7a0efc1a703bd2176424885c894f121c25344a3890e128a47bc48711ed4a8e28284a6895b1ac424092a309594aae2a6859e937f13144df42358d66080c9b682348593051c95542c38586101c1645291898a4a429bfc09d01d54df60209290a47f06ec0b78023019923e635888f9247e49ca976c69f25d9237646e8401130e24d29bdc36102e925460eb8106920724e448148f98406120447c8951046a065c25948d38f0a164c1d588d29337240c49c899b26f31db4368514984060b4c3b19148a6ef25644bf899926eb1db436952958d624a529b9c46d07c14dc637c867c937f010449491f92521234e0c287e3137e234a9b7c80d23264db68a386d4a6d74a7c36953698bfe16a24b5c9cb12d504ce4138132a52311fc3429290a6cf00dc0455353840e09e22bbd1ef08e115562409352829b1e2c304814d0aa915ae2bb856aa6cb157424bc47f092d4d8e3b086d2a6c3080c11a530384061acc981535f88821082960c20325c60b74960535d8d624a5a1e4c10b0111092603d8207079209229adc6b109614d66341881724e54d5e019808a81fb03f4016535587324b6a9a9c58f09654a6e101929aa6a31acc962534f8d0a1ab43b186d2a69b1db436b534b822202229a4c683268f204493953458d624a7a099c7890d4604ca9a1c2b308414976456925d0da54d0692e88aca67f1a043b486d2a67b251c045533b90e23292455c085053e22ac18e897f12394ce647c89c5266f228c04245698ad21822996c10f0109234603588d08953015425484a70aee4cb2989c0610d7a200c989533586de320a999c5b719a14cc623681f4a65f0dbc40187bc933f271c4cf532d89ce18223dec3a10f7a464a4ddc0eb116b271445a49a79376269a97cc29f0d1613bc97c47cd80c6050c3e652c9922e0c723e6c3ab0b261f34966431f84060c7a4d6c749120624e44d649b98d324b223d1c9030f4624e44dc532b83ae064a994c12501354c9e025809aa59315cc964492d93a224b42005277a4ee4b1610192c4a64b032c0b853238f121fc2986c58f26194c8634a86f90ee21cda98fc8ad1272256c2d3531d80664ac2986c48126194c6e220838ca61b1afc9869319873e4b3298bc04701354c5693e80eaa627464c3c287e3137e240a2c3c5750bb1160e2c185ef0b0d4bee03792faa57f01bc95f9192a62310dc15f530f890e12a2986d2a909654c2e258930981d622e44aa45f98bfe17e42cf431f84660c7c48bc91711f14c1e0229305825e026a467c9c5119d4c0e1cf8234a60317fc2cf52ed890e014497642ad8cb2195c3298593250a0e8c4ac82ad0fc54bfe1f681f4a5fb0e242ba87c8a5f74aec95491938406464a97cc6f50e294bde0dd80ce87070e0c21052f58cde19c401652f389020eac94292cd25534aa44ac52f180c6022a977c06101154bb628784a6a5d7075c0ca52e98c86182295fd2bf12054b9e03092b1a56245fa972c6b70e914b8e35b84b0a52b4a5448152e180c612c296fc06325754b763c68420a5b711bc1ef49c18ca645024dfc9391381262e4e3898b0cbd0ab64bf89be826715ec1c487c88147013409981bb01460ab406652d9840601848c9c6bd2325023e37c8736811b0234000808ea5af11bc1f052d588fe00dc24b41978b120e640cb52c9890e4b22969c6bf22814b4646b88e2a2970a4c2104947a296251a967c03725314b2602a92c8a59b) (ReplayFast.packedGroup 6 0x46f40a3804322664f5c4a7889904320dac9e544d78592472c8b2836109ad4f6e03786bf25354f5e2ad849689af01cc04d825d09ae45e48de804304324e6c476419780e64f5c47d895304ba45e403786bf259a065c25953d780e648449eb93c7a78e46f29ebc043092e155c2ad817522654f5603993c789ae026a164d1650d6212fc34393c7059246a441086d513262644908922121fe24ac899814726f646f49ea836106da05d42bd91cea7ab086400084b0a78f049c8cf802f0096011c02291bd226643b42ad829b25850b2634384bf0d6201cc093919f013609648bc806f278e205c8e782c909a246f2164d3d50aae156c1649132a7ab010c34392c3092e25149088941132608cc18486d2a78f01bc25f86b100e6134447c91bd028e4f1a993d1c700ca472413491cb264e09948d45327a64e093c8bc53278092208425f807300de4c9c8998147013623e4268868523794c9e02486b1104201cc4df91bd09a2026a961c4c5240506160dd81f680cb471c8aa81852232019499390ed2392163c9ea92c322f209748e58259049e1ac425f91a922ca12cc410868727ad4b0e2c78065008a049c8cf82d10d7e4f6c8e592c30b1e12cc25c93dda37a1a644e253db8d7e12fc96084b2a7ab45542c7911900ca049c8cf84b709ba472c35884b312b6240c9ea92c522f14f5625b91550b1e446403284dd23961ac42598959133213448de8259125220848d453c384ba45e20c2d32721da45548e4818522ca4f0c25b93d522f2096412e91a92396208434391c700da163c35884b327af4a7493953d5896e471c035822d030a4594093919f27aa09c48e5868722924f4628d91cca7874c9c87680712607011404d4185814201c4132824f04d246a48bc91cb00d61acc981839f104223fc4a08397132224a48de910f02824f440c25327a2aa47249eb911927864c9a9c9c04901354c9e0389393264e46f29c9c0710156049c8cf93db27ba0a6c8b28265049e09a49c991a8a7bb049c04d8c4b00920b0a9c9d1792726472a901c69321f2480c24b53db8972471a9e1c4b722aa4724093919f2786137426891c70b4a472c8de806d0b1e1ac401e86850966254c4ac92111332125c24a86d30daa02c418b85b9184232840f88cd6a78712dc8aa8127233e4f6c8bc93dd235209941389165239600ec14d93c303894f761ea839f07a22ea29edc0ab024e467c12793daa7af049c8cf810d239216949eb53dba2ca0b0c14d8ba2a7af45545d993d18b1e471a9e5c2712351049e09393caa2a345444ab42558d6648844c992b8827b0a5c15a8139838a4592093c26b2352049c09c913304de09848e591650d6624ac34393d0824f049c8de826f27ae472a093c12704c24592093c139226612dc09e825504d646a488991cf06de049c88c8067007e1a4410c88ed12824e5413791caa72b4c9c981807322a909568e4826f239612fc8e34139a38e04e4093911900d24f6c8e4804704aa45e49ee931704d601cc1378261235245548e5916512f61a1c47d9221272a12ec8de91df0ae6473c252836d0a0a086401d90eca72b0e7c9ca53dda7b6472426a91bd09be472c093911900d21ac425b84b112a6256c48192210d0a09ac13091a927624b348b283d9008608629edc047024e44649ed915500e6051c8e380690272026c25b826f04aa09ac13091cb22f246a48b288210d0e23e29edd1c704aa09ac9eac5ab02f616942c7917923520f441cf8c8e824f09bc8e58127237a4f549ebc4bb238d4f56130916504de472c13591a904aa45e49ea8047226624ac9e1d3d311d9049e13791cb27ae09548bc8127096e13549e141278096049c038809aa7b3233447953d78d664f2a9eac12700e2026c1378255239645e435984db278747249e1899127a74e6c8e353d1a442264c9e7c81d0da94e4e035839f27254f3625b809aa79709548bc53c98ec247329e3c9bf22654f162828544a78709ac13091a922ca208434386d4a72f43e424a8297272d4dee02184970432155c9bd53c180c24d5a9dfc6bf00de0b4c98653ad80824eb29dec2f50adf1b2491845698ade15a29ddc36102e515560368554a7731e9c33e53b788be11f29dac909118d4c26034936d05aa4c229d9c57b09554ec6358868525414ebe32381dea4331a2c04e803d053e02f490c849483070e7c0c153ad8ab6124a9d5c64903ed4ea60d681fea74f01ac98153a5871215f29d1c58f17654e869ce86d6a73f06ec0b9539d93224e6e87f917ea733155c95e539789da03429cac81d0469263637c898ca7271a144108234a7231a0c40c86d4a71f207436b538d8d1e125a9c5d361255212ca4d3d14911fa19544d353898c8e119c0ef42378d7e0b4411b47a580961a6425346898d1221443d2527d85a249f29c3c4b1253a1b5a9c2c39f26994c8e361882326451b6632984948daf1b6432986d6a3bf15ec8ef53839efa3dfc304513b873e0e8489d538188de0dbc63a537d801e2512658c5b519614d460339350a6df1acc11953598d0a1b4a9a6d17f265f4aa4966531988de0c7a98ac8410f1220fa989c06925e54c36960917ea5fb1a7c25346e98dd220a441787950cf94be616e927d81d649f411952f3a2fe1afc961c2d12583256c951c903046508de98a8236a5271bd44d649a7934e1d22942c06f258505368f5814c8953121c25452398d96))) (q (q (ReplayFast.packedGroup 6 0x28401f90bf09be00dc01991bd2266141497b44df807e42fc03191cd01ea472c35692b281eb00fc85f84fb233e137c8b38109022243b405091c700c603d491e91bd259613648e492f925364d5c899851f25ed4be601f90bf006e03d4027804d25f24594899869327ad4b2e01f90bf09f6467c8b3811121da48f48de8037238e03d4965804f009a4594899869325f24f5c24b91c90aae157432891cf105e176297cc03f217e00dc07a806326794b2e01f90bf09f6467c8b3811121da48f48de8037238e03d4031929b0115496692c88eca53700fc85f84fb233e459c08890ed247a46f401b84df238e03d403180a10212473445288a3242248844a0851522f209448b28693272d48f634c84cf1375459e27d919f239a00fc85f91c700c6459c07a84c1097a43b48e491bd006226e4899923d114a228c91089410a2a45e412891650536084c1b58564a47b00fc85f90ed006202128b3d1cd238e13ec8cf9167277e45e28b3d1cd238e1adc01f90bf04a2459401a9140937701444e24951806e450249ac4f71193259449a456584b646a228ac6b92535137e27d919f239a00fc85f911909be46a428a89410aca096c8bc451589be46a428a803f217e13ec8cf810f00ba4cda2e8c135247d145601f90bf006a099c8b244df807e42fc27d919f021e473426f90ed0a2a00bc0018035006e45948de869b0ba2228c04684b71389174601f90bf021e0b5402e89ba8acb1ae44c7451986da4fb228ac4fb233e473416a803f217e043c02e8501114e246c3b292ca89bf00fc85f84fb233e043c8e682d500ba00c404e84df0a0300fc04290be89f7473401f90bf27b24f44876826304da095c8b291a922f21ae49f184fb2232027408592f889f7471c25b803f217e00c49ec905f20b6130425e91c9237a1dfc0968699137244cc1b58515010a22944519221128208649ea869122aa473c2b8882f05d6140427d85990ba219040a6451586d6417c82d923d0a2a14643048565261e004c00888c9128208cc9ea82cb12a24552464d05f20b6182401f90bf006223244768213043202bc348815f239e050c3c5916722a94f8e8e6825722f21ae401f90bf27a243b401893d927c54fbe3498494a64f1ae4018810b264d4fb63488218a7d71adc9f2c4bd09614f8e95991c6a7b300fc85f806104ae45e20b0d3d902c14f762ad9202a7a3095c8bc803f217e01841319165006a471c07a92b0a79b4e6c4515365a38e03d601f90bf01ea12f402891bc9137226c109532785ba02248b58232a543131c8e447a592b212c226fc9bb1145049e9b291ce81eb00fc85f84b7097a4f72032c64903fd00fe8e384df235200fc3588064807f137c8d4803f00cb09c48e5403f81ea011403284df2352049c8cf87a5003601d4038917922324d4447d922109b604c41329165254212ec8de8505094a03442b98297226600fc0e252a1824e467c9e687a500ea45e4038911926a225044c893748f4b03d4022930509b6019207ac4df235209648bc8127233e03d48aa806b04e2472c359826522ca43b401d829b038a23b44a092c5223208cc16993d081eb43b426f91a9024e467c132827104b245948e591790d0e1acc9ca88ed12824d4488c806509b604a407a91c689bf4f948bc806527c6137c99392a10ffa1e9402d8073238e45549ea890112b212d42c493e98ca2175a3d2c127233e4f948bc806527c6137c99392a10ffa4fa4290852f0a5a1e9498b91bd2266205413491cf22ca1a5c34986f127ce1b0447691c7239a2504037929aa7d3049c8cf93e522f201949f184df264e4a843fe93e92232019c962890112b2175c2c484b5238d4fa6093919f27ca45e403293e309be4c9c95087fd0a36471c8e6806f05a608cc4808959096a16242eb53e584ba4f8e9e192a0a55b13b425892ad09294f8624a91f90da54c9e9509327278720748e55327a5d24f0a950d32722f24a84974c6bf238d4a8695092e8a72b00ec14d90f8a543019495091650d221a4c9ca52a1a54209a48e552e9a542472c993917927c245549ea88fb24424ba495091cb00ca4f948de91131372473c899836f27c54f96093919f00ca010c9f3821921f244cc1b0836d0536473c8768575273d4f8695091cb024e467c993917900ca471c03793e122324b1447d922127ca46f4134916527ce010c8998219008e051c1b0836d02ea15d48e753e780820dac10c53e5a542472c03291131372473c899826906de45949f1c03f04314f8695091cb00ca471c26f932722f2049407ac06f00e6049c8cf809b005e0124022916521da0a6c87c88ed128243fc966839901ea4f7e2c484b4a7ab01ac1cf9360a5434a848e353cd80ca1a143419395a37a444c8e752a1a64e45e43598127233e019403792a1237a444c26a91cf0d0604ec4cd9394a5434c9c8bc806f0d661a1425d92a0a64f019426d824f22ca4c9c1b5913300ea4f1a993c25d23964c9c03a93cb8276026a993c04b009246f48b28685264e471a9e3c13b262d4c9e02184bb0432489c9394995863a265436b52e984d2459226bd22113261b4a164c54d25d1019609d8064832f253c44c821880cb4724093919f238e4c9c8b28065005e012c0238045237a44cc87684b90ab60a6c901406580ca01cc9e691c900ca471c99382c92396459403981970d264f1a0cbc2c92396459426b93d5032e) (ReplayFast.packedGroup 6 0x58c8b28659237a232c13191ca919700fc85f80330d661324a0246598d4e015c938836104c60f848e588191042473c8e484cd27ed058e4548623114a488401f90bf006603d41b5892b04320f848e586930ffa1b040cc91bc824f2294910803f217e00cc093916506d624ac10c91cb0d2648f48de4127914a232c01f90bf0066013c09391bd0d4e141493880d309560d840d6855702c5049e4529221242200fc85f80330cb219fc34d81270992472a32cc04f1152188c236822b06c2098c9e183e08ba306bc2b28337233d06be0d786590ca644cc01f90bf027a46a406191790066080c88c805d252e15948cf85d1011649e445288a311520b2c4589221128248941a39361052e226c8b28263056a086c8e590ed0d0a027408591bd017a02e417984ed02aa055c47b8beb17e213341ed91c91112170244dc36b042517462b2919f22664a5c0d7803f217e04f48d48033223217448e58501114a228c131922112824594963836b0596226a2e8c4b70cfe00fc85f86850d0e1a0c26591bd22ca473c9f991c8835f44cc01f90bf0066446402e92970ba2472c0d780850116042c26584c921da231e8e491bd0ca24b6a0d7c0c322f217448e586b30aca467c8999297007e42fc09e91a90066446402e80f50e7e416482e88a511460f4c458922112822664495936f26c2459416582d705b60e6c1a38297056a43b404e810b017206bc463889d238e130c941921b0da517462b2919f22664a5c01f90bf0066446428088a5114648844a085d105964b1a280c03f217e0174280808b02164d9487652c7818645e401f90bf2232017497482328acb44cc01f90bf018645e4019911900ba043c04288a31282159294bc0f50eee1dd48cf9297239517461a38263052e43e48b2413d807e42fc89980330ba2472c94b919f018645e409e91c909964f04452922122320174451894126de0b2c07a877708f604fc1a3825f052e04e209ec5d123964a5c8cf803f217e00cc06191792232017407a92c70212042c876847b0ca21ddc96d91bd0992471c8bf895312b64884481813d26de0b2c1a352db899a4f12963c5d12396030c8bc86b3007e42fc9cb92c7238d4b5e343825f22c94a8635393f0a52f030c8bc803f217e00cc88c805d021e4ce49a845d1807e42fc019911900ba1744042810f04da467a2e8c0c322f200fc85f911900ba228c4a0826d233e159697492c489bf45fc8e340c3a52e472c0618564895f1a441b8940081874a5c8e593c9007e42fc88c84df233e043c07a86c900ba502c8b280350a02229490892210a32473c0619155095e4b5c8de836106d61a4c899939525424e7c87640c380f64a5c8e5803f217e137c8cf940b22ca00d488c805d021e140445292210a32473c34b9211279203d4364820725ae0d841b59133028e174437884b7018643b49ca8693099e46f2061c0c3009a46f4349937a8ba3502c8b2911901ea1b2426f919f27924a5c8e592d706d644cc1b0807b007e42fc01a805d021e14044548623114e246c3fe846f25b60e6491882cb06320a5c14d85d121d9502e94b8251239512be01f90bf0d32043c02e803525ae0dac280836d2266228c8e789b90af6015487f91c9261e12dc25791c6a54300fc85f80370aae15d49508496a8131084a03c78d06bd030e02684870af600b425580c302ed4b5e01f90bf006a043c02e8085114a488428c91cf0d2e22a431188a321fe086432993e30de21ff496b53e3807e42fc02e84b727c5049e09393e722c950168a091c6a8071db436b41278cfe1a9c35281272379500610c93f591ea0f4c0425297a52e471a9f6c10f228125460878950a52f00fc85f84c30d62446402e84df233e043c94b93fea79300fc85f911909be467c087805d0eb64fb49fa91c709864e3c8b2824d235250048e493c927fd500601f90bf00ba4e3c8b280570d4e5004266930ea80300fc85f85710ae6473c8998683103200cc94153ff807e023485f53fd8d0e4e529fdc6a700ae12aa9fac75b007e42fc8de84c9006e02241e9899926b21ac48e353ed81ea1dd48e553c990420f4c4cc86d6a71f1ac4261803526c71a1c9ec44df89be095c8e544dfa23200fc85f84df25f200fc85f805d0496459401a808aa39b1d6c9c744df807e42fc88c805d238e228c87f803f09be42fa331c6730cc61f2226fc4c326b503d607a91cb239a4f249fa91650d0e1ab49b193c909be43b401f90bf13320f4c00593ed13214fe634386ad0ec6135c9ca43c9806201741e453f5a7ea00fc85f8063238d002e005808ca7eb4f2407a91cb239a1d849f6899127ea0f1c40d91c8a7ef15c498753f5a792473407a91cb0d5a1b4c9ac867f0d0646f48e784cd27e715c49f8c057261d4fb687f93c9239a03d48e586ad27c712c48e353d9a4ba02229e8d1f909294f2607a91cb272f00fc97c90be89bf03d48e5803f217e137c97cc4c3238d05860b08218a5ef13b424a52cb85ba4dba26fc4df238d4a6e93480cca2cf26641e9808c89f70e140b744dfa39a03d48e586ad007e42fc03184df021212c48a08959005e266427d44df807e42fc03191cd01ea472c35684df00a246f4342936b01ea4f248e544df807e42fc03191cd09be44649b6895b12b222b44cc808b09f703d48e5803f217e00d401b803322ca46f489986a70a0a26ec25584cd0af647244e191ce89bf)) (q (ReplayFast.packedGroup 6 0x3b5425d824f25c239c29e2c1ab0352443c768802f009239c426486d3278726641e9939f8116018c76a53979daa12ec2948aaa874f0a0442282a70a0224144e7890f10c20e9c17045df8c4e11042ef51518b1a454495d5395816e06da9c6c48b0b414e2e32287ed031e168a9bdc4470c5e4a4490987a725f14da6104820705ed4d960c4818d00594d7e2d285a90a9a176299ec54d0b8a15fa99cc38b05fd4cb614882fca5f31c8c38d867ca5d31ebc3df867ca5b718cc31a8e1aa5af19b433087c88557184c95c40c981920722152c2ab07f20a92963c64326d2147295cc42f015e06da952c4e70a21023e3b9808ea52f18a43d99291888e21628cec3090e8646728cfc62f233d491e2128305248d0bfe352822a85f70bfc20782faa48f0a04153521b84720f42129c2fd04a60c028efc6212425476e3d08374a39f10ec90941d58c7a11743ef81d481472164909869d01461cda8e5c66d25490dce14c8372a3930efc03d922a83ab060443091db03a90b8e48a82e2925f249c497491591d224528e3c6a50d4221728dec28106120a9a8d4c61910a5467e2239212a2f31bac13e51658f6a21628aac0ab05f20bfc13f811d0552083413b471d8e4a1c7433e50ed888a43b205fc0c5017e00b289ec339043609ca899c4452233188442c5117924e2392876c62120f525be46f896ea17f086c1c7507d8a9a168283dc7292425417e20782c0a0bb178c27b4beb816e2faa2b3c5670c110da61b4892ca0b30d2c4964bf186d20aa25f5c48f12f2233e46784f4937b233c27949798852185405b815b0371251e07982fc919f259446d48cb857e0a3c39948c780aa4bf2445c23905ed1cf605980e1060e19660e985d1822e170646088e680d71704035806f00da41ea035c5c1210e01ac83e45c180be0184031913c8b17018426086bf0acb022c88b84b289bf1a4c9ca43bb80ba4cb21c1d3e711de02320e3c04d02ee06940e3860886ff1afc11940f58f921f0c1a9935e807f00fc28d80f486f74e54088914c85df00d4088914d27f9002e005808a85b700dc99e929884ab00cc9ab89472521065e0eb819a830715749c641638b120e649c5413982124502093c6a7099a26ea061c361043102ee35988211251028e33987c8807f058c01f90bf2232017405d91bd006e028c04488a321fe030c26f91788147049c88c80f5007e42fc82f905b0216043c876919f009a06ec0518777032e472416d864f027211e423d8255242646a441d881f19d233bc4328cf08273446401f90bf021643b4093810f233e028c0dd804d0212417c82d81f50396060c8d4837b02721cf40ec83828273446401f90bf0212049c08590ed037607d40e5818323520b6c32680f5021e467c3bb8163017646f401b805d03be0bbc045834704da229414b82b52396488409c4183a23200fc85f82db0c92065c8e48127021643b40dd804d02c602ec8de8037018645e402e881f0116228c45488cf244a17042ab8171257a05040c1915485b7065c8e4803f217e4464087919f021643b409380a3037601340848163017646f401b805d20be416c04588a524224a648e781ff04ab11e423a89790841065e88c803f217e042c8768127021e467c05181bb009a04240b180bb237a00dc82f905b0ca207dc0ff846308f210840a4897902e205bc8e7855706c20dfc3478497032e45920b1c0bb237a00fc85f84bd238d02ee09380c322f200fc85f911900ba416482e80bb21da058c8e489b90ae6472c12a9165006a0b5c16d8089096e14141dd42db81ea00fc85f8109021e467c328877725b50b5e34380350d66017445288a3244225040e28219137a4dbc9b0834b08520b5c16d8501925a0d4648282a684ab049c0b191c90ae602ec87681af8a0a4fea0b1c0bb21da058c91e91ca82c702ec8768127018645e401f90bf2232132c0d781630212043c8cf81bb0a0a034c14b82b522ca00d412a81c482c7058c9ff41af817643b409380550cfe1a1c3419165239e0e2c2bd822b0956032c0b94163818645e401f90bf2232017445183d3128226641a891cb0d66132c4de816326c2467c96b81af23510d4605d923d21d9058e1e98999018645e401f90bf0d66132c95c40bb824e01540619179223200fc85f816323961acc1a891df239e1a0c05d91c90996205c1e493410da902ee0b191cb024e01541a891df239e1a0c01f90bf2232042c04e803100ba15cc98784a50d4e13b48b280bb114a4be404440bb807e42fc01888b1244202ec10c81ad27750d460619179007e42fc88c84b707924f4c45141af818645e4359812700aa0e7c41091550daa051c343868322ca473c1c5924682c7446401f90bf021600c409380c322f201744dc91c9238e1afc2608163226e4f8a0b1c1271372472401f90bf238e130406191790d7e120434c911902160274018805502a6080c02e905920ba129c27683c9114a228c45882f3128243fc05e80bb04664b342aa84b3085e0b5c16d83510b16222c4974127818645e49748126827b00cc26393d6824f030c8bc803f217e44cc019911900ba049c084808511462504962813f233d049e2e881af226600fc85f813d235200cc88c805d252e15948cf8163021643b4093808b0a02472c26484cb118d058e2b2919f22664a5c2e881af08da00fc85f813d2352030c8bc80332232017404288a90c46) (q (ReplayFast.packedGroup 6 0x4f4c0d581a713d6085c47889a1123626a452a940d1e05295616a810d063927ae02581ab034e3de42778d5305aa02540838ef493bf4f4c7c58ee3005e085c47a83d313be012c7518111010a018c81249df9dc6181c2fa8511201a27762778c4c8f4b102420d82c50c0e06a42fa81ab221e14443d2900d1dc613bc4a6c29f18991e962fa8607035606a48878511016a102420d82c50ebe014c02481ab0352443c01782210f4a0a7c4a68e8f022227747ce891785a61ae4030831d122e08ca4eec1ab0352443c12890050d5a268c99f89ada682002a4d1c4c31ff9253614f81a509de1a2c4d48d5319f635744d182d3129a125424c815b1e4a39dc12884c91e751e963af86f5009206ac0d4910f1da239c434587a51d7e094476d86ad27891e9616986b900c226b411940b58812106c1628607035210442fa81ab0f4a02d4102820d221e27ac016851113ba277c14f93f11dc63b4476a8ebf27c60be43af82d31db62b7c13486ed1ce212f456649df8bea181c288841b034a104476f9051201240844ef82f91f5a0b4c56880b714b1277e35b803d049e094474f9041022212f403180890ec64d049ac49dd8812106c16280b5035606a4102802d0bea181c887851113d61e940d28411282229544ee8edf20a202c44ef8a7b153e04ac17e4a7b85aa04ac78849dd8812106c16285f50c0e06ac0d480b5221e1444102802d13d608343d2841127e20be4a0993fe816b1e94204841b058a06a420885f5035629ec4ee93d32822505c17e82f9040e00b405a93f71dc61d7c55c93971db6484c5638ac110be218c4288eeb157a208c77353f7834a2954058812b13bd02d69e981a514aa3b7c7c380b1016a4fdaa0bd3d3035206ac0d38a9f27fe504c8288f8705a60b5401d8fad1e22081c083802d02124fdaa09d41109de504ca0ac6070bfa1472a09c1a90356069c08385310a5650540168669156e129ca095415890e2ae4a09c75f20194ffe54f81a90356069c76f8ee30ebe0b4c16a8ebf1d62081c083802d0a622ae29e9d3ff27a63b7a4eeca7b0f4a102420d82c50c0e06a420885f503561444243802d040e0be44ee8ab1153e4ffca0a8edea7ff0a6c14f8f8695632ac416a82d11f612ac630385fd0bea180c77b82d3248127760d581a713b929ee3d2840908360b1430381a9082217d40d581a71f9e3b147e98f7115620a842888487005a081c17c8f95153e0b7477d89dd8a4a041a3d2c40908360b1430381a90bea06ac3d28fcf1d8a27ac7b882a115621444243802d040e3e5410b8fc311da1afc03789410466069c53d851b0a4a3bec07089dc95633dc415081a9035650442778fbf090e00b41038669094e1344267827693d73b147e7840908360b1430381a9034a17d40d58205221e00b42888fbf09de1a2c01e8fc31562299c05789eb27e62cc424a8099129e3a1c45693fea7e712ec25e8fcb04d23a1a3d2c40908360b1430381a9082217d40d593f30f4a146c17b9413221e1444a0b8ebf1d623b4476a806725e612ec25e8edb04d239c2a0bc29f282e2a7aa09c4110812106c16293f30a360bdc3d28607035217d40d59415053e504c54f802d090e1444a0bd41109de3e741688f02a82b3afc7588ebb05a20a7454f54138822102420d82c527e6146c17b87a5053e2a7ca0994150a4a148c4ee830f156d50560d2829f14a619a4a0884ef016227742958531094e2adc3b49004a8270a7c3ba876b156d50460d481ab155e2ac401647a58812106c16293f3035206ac7d687a5005a504480490210d7e3b7c1028f8705360694529803b0cd2504c55784a7016212dc4ee914101323a7aa09cedf040a3e1c14d85250a3627740868f10a8233eb41028f871dbe137c4768941281f408435f806f281d1e96204841b058a4fcc7d68edf090e4024810803d0d7e01bc3d28f8705361a4c87c88ed1282503e962851b1e211e967d690210d7e121c804803d0cce08ac3d2904104d23a7c0889405897a45023d2cfad204201bc35f8487201212eca0287a500de1afc0d581a712024d441198f11059650360948106a80b121c804902109761b3c7d6806f007a3a7c13d8111070a0e1c0448f3f20aa22949088182a7e7181c0d485f50356081c01684870a224fcc76f9009204200f4a028f87049e094474f904102221324a05c6b1228150162439009007a069414d8ab114aa02c49fbd4052082121c8048693007a408412e8e9f097a4fdaa02c9df2042121c80484bb038a2aac47a809907a63a7c9ffc06301114fce2fa8607090e14449f8829d0d1a2ac49f98ed11daa010c9ff8edb0ed21ac425d940189ae07129ffc29d27fd4fce0d2829d14aa121c01d84ef01624fcc80293ff8eea1dac55c53f780c60dea9f9c29d13be121c7fe868d0ed21ac40e28ab911e248842a1891b13262ad419088870da14fc624381a527e20a7c5588a5509de02c47bc8ffd13be093c1288e8f200a130c3b48aab0a822ae29f8ced11daa3aec345824f04a239c476d80370992018c3b486b125021b4a9cbc40908360b1476f8ec51dc64e5c9f1cee31dbe1a04204841b058a3b140d4841103563afc17c82d3153e0a7475d910f1da23b5403784bb22912a7e0d481ab153e2a7401653978d5a1a043ad81a90356081c01684871da23b5425d86d3132243fc9e4939727a70a7475d53c9835606a48878ed10d5a) (ReplayFast.packedGroup 6 0x84c9fe889b0d220d848208fed20aa134c8108831206a4b7c3e4878920b5135e25b808c863702d4204841b058a0c6c3d284e509ae17d402586070a221d2414f89dd0c0617d402580470afe00bc48b8f3104020a7c7fe8217090223b447888b30276146c781809d021a01a405c8bdb02ae003a26bc4e50812106c16280b506361e943a4829f1d2e135c749854b09de245c747868d00aa085c910899311263a6c3b486b1097e1b4a449c4ed0bea180c17588930b01152e3d2831b016a102420d82c50e92139426b8e931d2e0a7c017854b122e085c4a6c8f111662a7c37bc09d021a02f22a5c6070bea123425c85111ae5135e05a831b0f4a102420d82c50e92181c2fa84d7091a13bc288854a89af12dc48b8e8f0d1a133c74d8e930ed21ac426b82168a9702d418d87a50812106c162894d0e9113963d2840908360b1405a831b111a39ac2d58749053e00bc303819d034a17d40d38967091a11fc34584ef0a222ab467d8d230ca2146c6bd8e730c6e184c325809d021a260405e88af11662524749849915a2003c2a589330dee13924b3c40908360b1405a831b0f4a22343a4829f005e245c747820d0402015410b8e9309022b4428d8e73013a04344b34ad180d22a7e28d8e7292cf39dc204841711da23c400788b30172055c0aa8c4f188a15c41ca488d834a069c09d876b8ca207da3a4c02f1ce2012c02480471da24f4c75d888d1db61d243608eb31da217d430184dd0eea3b5448c8ed90afe1dac25c855b1c651d267598ebb1da210242fa84170c063b9c1ca85850e91246634b882f0de122363458769038a48844c98ed509761ac436947a58f4a3b543d2831b016a00bc204841b058a17d428d8eb1021e2af476d86c1111a12f42608ed11db2015c3ba896727a620bc42e89191dcd2236017810f157a3b6c0318089114a228c9108941111a094475f86bf2589223675d868d27a643e475d47a5863602d40178111111a2a7c3d28abd0a363c3255ec0630ed21a0426186b127b11e960318111005e2af43d2900500ae3e0c9fa82168f4b044425e87a4957b1da434084c30d6249741e44a9f805e407454f88a50a360eec7824a9f8d02181c0d485fd0bea180c0d592112442085c9c1910f1ffa27ae27784c90929277e8b583c8935723d41e9800a934b146c782499580c6021248cc76b10a2362a449c4ed05d61b0420484110eea0664418889308fa1dac6c58d6d10d23632455c46f1ad9223618d829f0812106c16287750ed631523d2c4ef24311e0e3c1888c8e9315741b88d5e86370c6c05a802f0f4a22ac48b829d0d1a43e447689a50e923a8c025900c8e930b2c37a875f0e921adc749804b1ff922ae204841b058a0b2c45586070bea12342888919132a1bd43af89ab1ce226a44ce89a525ca3a4a4d5c5f50c0e12342888109034a069c02493d31d7613bc6be852d03ed265675180491f152466345802f053a43e447688f1134a268448c89dd1dc5246637a875f0e9226a454f48ab805e22ac3af89951ce2012c0248ed127a63aec345831d21f2488448c49958ebe0a7c18e8919133e48844d48217122f245c02b804b1cfd245e74780491ef122ae30385f51dc63a8c14f804b0a224034277809517b11e9618d82cb016a00bc45593d30f4a1a3487c88ed11e2269448d89170ed60c7248bc2cb02223b8c37a875f153e1d22455c41b08220c6c17c82cb016a10241628607035217d40d5910f0a2222ac0888ee313d61bd43af8ed50d6e018c3a484b112b226aa455c1ab0352443c165802f122e26543af89df115627aa52ac3bf24f527ae76884bd1da9277e3af80891146229c87f891b063a0a7c9e482511db526561658ee3201a0a7c2778221047209341288d5d1ad23fc482283d90ed213244ca4917835606a488780631daa40943af829f063a24644cf89a91ff91e9601786070bfa17d430193d31d763e2c088875f063a24741e98ade863702d4204841b058a1e949e989df0ebe0c6c4f58a551cfe044455e89171ed92af63d2831b14aa27ac73f81110812106c16280b513be1d7c9e9802f157a48c4568825b1eea2f74453891b08de0c825eec111005e181c2fe85f50c062b7e042806327052b460178e7f022209f47c183bf1e92017c04286ad0d021d7c30385fd0bea180c1e989990da6130c9c14abd8d561b147be8f8300c61a0426193d895474d040444a5593d60c6c204841b058a02d43d289df0ebe4f4c0d581a7042e23c448d8a55154629ec7394aa393d6102420d82c5016a1e944ef86f527a61d7c346821711e2268448d871302220c8408893d30812106c1628aa30812106c162853110d22f7a551cbdd0a5e22046c14a7b8256041a4f5c31b0812106c16280b50f4a277c9e985f50bfa181c30189cb005e3aec738868d21f223b44a089eb1d7e018428a49eb8dea1d7c75d868d005e43e4910899311da080400b80190812105c4f58edb0d8a096c7658a7b1da211fc54f888d0f0619f434b86e51dce0e3c1b68d62953f1adc76a4a7b9d963aec10080170032102420b80550d323acc1c6867d06d61e0c5518d4f111a1d1c6b349eb8d5a1b4c2618ed48637102420d82c5016a1e944ef93d313d63aec346875f005e06940d390f911e2246c52c8eb105aa0c7418d8109266129660d581a7281927ae2fa8607016a012c288840908360b143d289df0ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c05a8a591f7e12ec4468e8700c61ac43428ec5007a1d242ab92a7092d1d267e382131f9602d452c8fbf14c23b144d58fd71f8612ec7e3888d1d0e00f456f8f290e92060a56fc1a9034a05c2556c213040a081c446827693573f2c52c8fbf0d0a3b1401e8fc313561ff444692831d0d26ae7e58a591f7e3f0c3428ec5007a1f2454f84db1d0e26ac7dd881d250526ae1b084bb0d0a00f41c38f711356086254fc6510bb129860d481ab0cf2499252cc69f099a135e28184a6893315cc2b88f2906e23f5a109cec5035606a410984d7005a121c7df803d1f8619d424c80b50d2a106c204877914b23f1c25c8a9f057e3dc439b869309da12544a788ad14c24bc47434a61835206940d584dd14c22aac057813b13cd2a7e7e184871f7e3f1c25c803d0cf22a7c26e8e87155a018c13382511f763e5404592fb11463f6c4a090ff25092ab67e184dd1d0e018c2438fbf1f8e12e401e8409034a10440d382eb155a11f4043810915a3149c0fd4aad9f8e3f0c2438fbf0bfa17d4301883110563f5c2be8fdb0b3e15642c68b52953f12e4378825104d23e54743806f05d6022a52cc7791f86121c7df86750d2a106c20484110bea105c26c8917123220a441a88591fb63eec39a82bf04a24fcc7ca83cd13bb0e8458044d78426126405a8695083610242fa82050cee0afc26b8fc70ef2136439a89cb9232216226bcec5040a3dc401d840908360afc33b8213093202d434a89cb0dda1cdc27684b7040a3dc42678fbf1f861a4c26b89450929272e1038f95040a3dc4204841b057e19dc34a81a9034a10442fa84170ef21cd437888591062208c3d987b51f760f347ed817707423ca41b58aea932b1ecc42c44d7840e3e5403786bf0352069c4a090ff0aaa12cc7a7858903360e649664499835206ac97a42eb898e2294451921121fe4b3c96f8fd710463f6a138c66b0e75084e1098fbf005e02d434a841b08120bac7e384d70ee21be44ca8e870092011c15f8f711e521cdc349855b09da12644a7889904e24f9c7dd499589ae1b0405a8695002e006437c867d05d63f1c1098fbf005e3b142638fc30016259e03184c7114a228c90890ff259e4aec7eb87891fb51ad67a791c91f29135e1098fbf05d63f1c35a8e87098e3f4c01780b50d2a3b1420d8409034a1de426b8053057e3dc4349800b114a484491092cf092a125c87c82191fae13b405b855706c21cdc33987c910463f6c42f86ef1a25135e1098fbf05d63f1c35a8e87098e00bc762841b08223ca402c800b114a484409e865304a20be426b8fc28d6b0bac7e382131f7e3b1420d84090bea180c0248047057e3ca42bf855b04ba3f4c20d81a508223e5417c8a591df60b746aa8d01012a02bc5f142eb84263efc0178ec50836104417586ab0d821b1417c8fc309ae223474344d789ae5012175c2131f7e11fc0178017003202d420b860305d6014c7b882010d261f347e984d90ef2245c48c8829106a1ba47eb8fdb1f761bcc3c286b50a32226432f42eb816a0bac3e6c4d90f990bae10980b505d6245e34a877909b21bc2175cfd31e523efc20485f5082e180c4178829106a3f5c2c28fdb1f760e442ae885f06de375a109c0b50836102402b804b00aa0afc10982eb09a51f3600b80190d2a105c30187a58ee21be437486f089a7134c20485f50ef2140c48c88590e710bae7948e87034e1aac36286c31f2a3f0c7ed80610f9a3d3c175858924f60e6496687839202256425a44d78356069c084810b020e3bea175c1a9034e064a109c04b1d0e00bc7e384cf04261b143618f951f863f6c2c6858a842701542fa86030ef2140c0cc82eb0e7204a63d98580816b02d40948fcf1d8a084c7df87a500ae012c01787831f963a1c26b889389863f0a26bcf7109ae3a1a3c1c0571ee23f3c762821711da250402a8f2900963a1c00b80190812106c16281a70f063f0c36286c31f2a3f6c96687cd073249ec7a7478389a61a647b88fcf042e23b4150868d04023ca420485f5082e3f0c3c18775123221747eb839506e221446b2478389023f3c30385fd0bea180c4e58fd30cfa1bd435b87828f4b012c7438fc70f4a13047e147a580963a1c02b8f71005e135e4d58216842704a47628fcf016a1a2c27782130542135c7b84749929e22b400544d780923a1c017831b092a253c45680491d0e00bc005431b897a3f0a109c5f50c0e123428881291d8a3f3c204841b058a2772094c0b5005e102420d82c50c0e17d418d8edf0426144480484d71d3e012402393d31f0e3cfc09484dd09b6410481a855b258504a681087491e22106c0d284110252296428d82f90f4a2f5c67c80b11ae51e9625d825d20811d26810810d0e92152e25c854a8e9304ec5eb454b911a40d226bc31b0812106c16280b5042640240178edf09ae410426481110a964504810454b8d62408226bd009093a402426b8f870a96228c87f902122fe09447d6454b82220224031902089af137c47a83d30016127625e902084273b7c0178057009601549e98f871d3e3cfc088849d0426135a272c4c32041135e01789952041127e02f808484273b7c452922121f2084c9fe889b0cfe1a441b090411fda415441884d7206a127c81044d7881215c425185bf0cc9127e2608c4a893b012c74f811100ae3e1c02a8f3f005e127c24e84d7114a228c91090ff21f2) (ReplayFast.packedGroup 6 0x6a420481ab000e0bbc24d910f057e02f224dc0b9077d0bbe00384b7042602d4177849b099613242618ed5093f044401886070bfa17d430193831ffa409480c829b0d0e4ff434f850309461d8c35688f111ea48842b8891b07a6264c814831d093e1b4440082cb05a63d6481682491f41126e1778007096e084c05a8e711d4639fc3b186ad0d0e4ff491089930da23a4c25f84bb1d2e3a3c34f8503094615c44088ea685df001c0d481ab221e0bbc1dfce8f09763a4a177c1ab0352443c05cc4c91345001e109849b000e0bbc01881110172502c01881ab0352443c8128ffd135a4d3a05cc49b0426001c1778111006206ac0d4910f016a1a841028aa3034a1be41df8ffd08fe1a1428d8f05013a01741e488a5242222c424b84950aae13b439b8297043a086c05c802d02ee3cd40ab815b13ae0bca1dfc49b0426001c17781111aa50bbe0d581a9221e084c76883bf05de3b8a1dfc1ab0352443c76882130d5a4d3c4c88ed521fe4b82177c037077d001e109849b000e1d8c1778ebb1dc600d41dfced5077e502a05ec69f01790efe28d8d0085df084c24d803102220efa003c2130936001c05a8d230062044417786b100c6344c0448f8107a6266436993590cfe1a0c7bc8f8d099a140c6aac5710945348e75d86871daa1ac4031936a877f502c177c6cf0c0e17f42fa860327060bbc9fc806100ba017c8128fa11e0a3d649de83bf04f9341e7fe8d131ef12a8e3ad849b000e084c05a87731a0e2a8c67d8d00954702d43b9875b0426181c2fe85f50c062a8c6918d5327064fe48124d538062502a691cebb1daa344e031938e954702d43b98213035206ac8878d131da23b8c76a8037269e018c5514d13835606a4887875b1a46403481286b11a25348e0d581a9221e1d6c3568d131ffa2fbc67d8f029a2700c49ac899907a60f24044806319f63c12683c1a903563b6481c90190062044435693f900c63e04044910f07a640044cc93589a03043c0888eb08937084c24d8ea3000e3a5c7388e9317de39cc67dc1a5034e33e6095876a997f01bc8a44bef813a043498448058b12064a24dc0b50df239c424d8e8f007a1a140038e970426106c20485f50eda1dcc74986b126b2264c9089221092e12549fe855709da39fc35087370e66216440288250f1247b43e448059d5620145f1c51b276201a4739449b9ce2084c05a841b035210240d5910f057e39fc34393fd27f2488475189930df2126c3ad86d30d623a4a24dc69f0a061cda003c213035206ac24d80071ce23a3c8878e7f27fa48844c9881b035606a48878e7f0d0e49cc74940078426206c0038ed1280600c44d64007842602d420d81a9081206ac88782bf000e3aec01a93c3035606a48878ebb0d0e49cc76a40078d3e001c0d581a9221e1a7c00583d31332076c7c580bd8a06023a005c0310015001e088803105364ff417793f911e2488400380631166264c05e86d709da1d6c39b86f92049126e109881b09352f7e5ef86c90d8e3eda5efd0650d963ec25edc063096524ae0d481a500a605c224dc6850352069449586d5137e264c4cc921124420f4c24d8e711cee00f426f8497253239fc2ab8ea700a60e2c0bb492b8d621db436b899907a63a4c24dc03700164e7a24cc6f922e9084e05a8ec504263f2c24c849b1f7620845ed8e870062132c00588a507a6484491089991256121c7df8fc30d6224a2495c82112563efc3429299017624a435a8fd71f2a1aac3568fdb0d3a1e2410393711fa524ae0d481ab221e24ac7b8802d0d0e081c36a86b31f292f76102820704e92f6e24d8409034a10440d3813b155b11f40fa449b893206a40d3849b032606441e086030b5617f42cf449b893206a40d5849b17b6121c556802d040e3e525edc5ab035217d430181ab1f7e2f64794857f0ab628a4512802c97b306a40d285f50c0605c49d2816e955b084c7e5822d016a126424d8aad1d8a106c0d48409034a06ac243910f005a0afc50e8a0913fe02bc13b809913b12ab625b84c514c33efc4d5c69f09ad126e24c82131d8a126c7e146b58d5e202c36a449b805e3d3c2d58fcb034a17f430186b1097e163c2aa806d0b42254c4ad9211115a1ad474391e51842021c270849b0e9302c465f46b58096011c7df89431e5112661098fcb1f8e126444688931d0d12667e3888d04263f2c3a487f90d6a00bc7e38e8713562ab453084991f752ab656f80888ff31a143438fbf00ae3dc224cc8a5244248440178bd91fb620b424c87f91f7e2ab40298f2903063f5c3c483870f912ab601781a51ee22ab402c47f9805e015c02a8f711e5208641b083710ff23f5a24cd221242200bc2ab84971f7e015c7b8849904312f661e989990d5e201436a4a6187a62664452922112563efc34293cf0d623f0a495c05700aa3dc44958f289357018c7e146b58e9200bc7e382131f963b1405a841b0812069c33f869f0d421a747df82bf1ee23f5c4d58e8700b213245308557092e253c45688990a323eec56f808900c2017c35a4adf834a069c084876a94c33f2c74384c914c12ab69dd821894c33a1c7b881a5034e09f413b91c902e63d3c1b083ed00be086447a83d3011204240fa49ab9fae3dc47df8409034a17d420b8603008e3ca42c283950aba0dc46838d5f012a02bc5f747499f8e06a40d58aad005a199c7e38fc30426)) (q (ReplayFast.packedGroup 6 0x1e003809509b602d426b8099012e106c20481a5082217d430181a703ea07dc29e853308fa09945ec83f307da0afc2bf80a2812b001c04a813b118d025605a84090836001c5f48049057e135c04a8047034a10442fa8603034e22340fa81f70afe11f41f983ed0a5a028e051873897cf34045f384bb098a4062680cffd200a12fc8004be797ce40725fcc46f16312fa69e5800689af1a7c02584d109ad2f9e25c903097c3181c2fe85f50c063b5414d938297af3db49a88f8297a72fe45e180b717ad29ee0d481ab15fe443c269449b881217d4378849b04e5270634a86f90ee21b044e58734914f0224452921113821252109c2511f4104a6044916b0a2903a63d38858800f001c0948e9b04263b6c08880e9208a02d420d81a9082206ac80e806314f60b2c17c820717ce121c34f910f0a0600b47c1805505363cec5e98be1206213049ab88a712361d9418e4be7a08a407435b8e9b022200c4a029004977f29547af4a7b800e04a474d80e9208a3b6c10981ab034e2efc1038be7200a12f45f78a7b1e192f9e35b82131db6044401880b5035206ac243869f221e140c016805517a62f8481884c122812f862668d5497a73cec7c18063022200c42579048977f03a40038129208a1adc74d806304263b6c0888031035206ac7d482d3046624041e98089097a40148878276825304a4074941495a33afc7d88fa117de3bda556ced11daa3b6496792bb1dce208c77544d3806200dc76841298356102420d8129057e03a420881a70256041c12882f8825304a426988c693af096c23e48c7834a069c29081f689a71494094c0b50ef210242fa8739025221620ccd02920c24db478b412981d2106c20481a50822069c0cc812909a60be412d812b08fa2b42455c6b7228114fe7658fe31fbe3dd4031869306f5134e0d581a70a56041a094c19909b217f405a8779035606a434a87370cea19dc016866b0ce604a42fa86030dde134c3f99323247216841e0827300a6088499e87c889a703a4208819909b212dc05a8779035606a434a87370cea19dc01681291156084c20481a5034e134c29f88c708fa07e2463c6030bfa167c680802f035206940d3825b04ce2ac40fc819308da01ac04488a5114e488448d83190d7a231c76c8aa31da9231e14d8f8b1dea4c9c7b646bd9dd6405426f8f9089a7066430184d90bfa167c37780e9042622ac680841b08220bf40d284d304b62ac45f28be717d22f4c5df8be10fa202dc77544d38812069420881a71559066605a87790e7206ac0d486950e6e19d433b802d005e19ac09481a50de2246441187b50f6620c40cc825102e601620ccc0b5025222ac3bc80e90426106c20881ab034e0be453d8d011562134c8328fb11e261af40cc44d39a02134c35c819900c23bfc3b29318833301744c78199120202741e98ed91da2131c04444d39f4a3e7426387651b65066602e927c82531de434a85f50c06140c26788c709461cdc39c866b09a604a40cc48ab81d239c405a82131d46106c20888ab04a20be4133877904a23a0c1698e8b0812104423e876508de36a24a6c3e5072122ae7518779129a1de473f829b04b63a2c204841108fa1d94455494d9cfe0a6c751841b08223a0c17c82d30eca356a24dc83110b103a610980b50df21dcc07480bd09361a5404784ed135a09444eb8e711cfe3a3c14d84df007625324ebc0b50df21dcc34a87350d8202f44eb84b71396348e69184c1097a4002691cffd098e40624e5c4090bea272a57fc03500623aea4ebc0b50d2a023c37c8773135a096c28f80b50df21dcc34a8735135a081c3608213081217d437888590e6a102420887a708fa19f45558b1906262cda4d6c6c11359126e05a80e9017a001c1098edb1d364014018811109363e0c349880513ae0dea402c4bd2039126e74d87730df21a8424d880513af018c80e48058d42023c27680bd200a02244529211092a194c8a0901c8dd3014c99c40e9816a001c109841b08120afc37489d71db60a5c37c87730d42126c40281ab0352443c802847f022200c457f901d00c603a404482cb1146146c45a937f1e192bfe818904d203a2a8e031913725bd20160d581a9221e401480e811100622a8c82686bb00c606a40d38089114643fc4be8bdb100a3d7a551d01d08fe2a8c03181110062022407488a70596246c18c4aa3834a069c23689dd8ca207e2074c03100c6022445188b521fe229428d8f0d2282169c8bf809d01d219747d482f3049205fc7af49d78812106c15f80b50d821dcc37c8251135b106c20887591163146c17b46e98426001c05a86f90ee6102420d82bf0d42126c0d581a9040a3a6c45886e9043a00b2374c6e91d2e102420882670dde3a2c23e89a3903e11bc59448b1840a106c0d484110356094410e8e830a3600b473982f705a22b32374c6c1040a1be420884170c06245c26c8829106a09447558e8b079a1ba44ee8e82893706ac0d4910f040a102420884170c0612dc24d8e931d1e3a6c25c86c10de2094474b826710521ba47418e8b079a11f41778eaa893712dc10284090822105c301849b097a131c80e90190d821bc4128826710521ba47d08fe3079a11f4177902c893712dc10284090822105c3018ffd200a130436086f104a2400413388290dd23e747ef83cd08fa4054177c3a108de2bfa003c0b50836) (q (ReplayFast.packedGroup 6 0x7ec82088bb0a0a402425d88bb0a0a402427681fb208222e49818e9e91731a1435880371172125245dc41b081206940d580cf01a6013c16048b980c62514457d0ff27c90eee09f80b483f722bc0fd923d201200dc45c8fcf11763cfc4638f870d26240c7d6825b1fda4f9c47688f521fe0f4c1dd8f110a364084828806327d5240e20d81fb1172102446382c11f0e3f3c0308903128a250428a940f20a1240e91e9009006e069481084bd0d7e45049f7810909da034a463d23d201200dc1288fad00c2231a45dc8b9083606a420481a5009a22ec160821b02dd231e81084bd256122ee0d281ab019a149406a48b9a47a402401b813704ae098c1368fad1f0e3fb403087a511ea0f4c01b849d01151e9634981a5035643e49f382971e7e013406641fba04202d476f81ab034e095c7d6806f0d7e07ec8bf895b027e240c45682330596041c78883c9115d07ee05a82571f5a01bc76f87a51d3e29ec26084bd206a40244dc826d0d3207ea457c7a51d3d07ee0d581a9221e06940d388930212042c78881070ca20cac0fd48939f0e102420b8fed071a021445288a32442250428c919320aa416c41287890ae21f223d2c41b081206940d5826904de001c1608131008a03323a4c6930086453487c465ba5123fb2117c0610111021e25b808681cf080c45a8941046608bc073865b02fa003a36cc63d03a513ee34086d2893740947b28fb115be40e21dfc8931f950c76484893e81e306940d381fa814706a40d292ae8133001c04c8e7300f23a0c03b8e7b01460c741338e8b073e39c474380f11d3e0a7c204841b058a105c20883cb012a04ac5ea431d800e3a1c04c8e7300f203c402d8e9f1ce23a0c73f821711da25043a442ad8ebe0ab2078ce8701e20c743b28ea2863b1be405186c101e21d6c34a8007013239cc03b8e7b00f23a0c749801f0042106c20485f5063a099c15f8735093612dc4bf83bd1d550c7603b8e7b00f23a0c7498e8b073e25ec48089590d7e016c9a684b5096e163c11b8e9681e3028c00380991ce63a4c03c8e830d7e01dc73d8e711d0e025402d85fd0822105c30180f1053639fc1338e8b07960e7c1df8771063a3a5c2d0858f1be10efe7418e871d460b4c98c40f18146001c04c8e7300ee39ec03c8e831d263a1c04a805b0bfa180c1568ea30ee20c7474b85a10b1e03c4600431d8146001c26c8236855b0b4c9648514846f1a5400f8021082e180c36087a48147001c04c8e7300f23a0c74380951ce208dc16980a2846f39cc03c8e871d3609ec0958e7300f23a0c02d8e930d7e08cc47e891b046e3a7c47d922127fa39fc3508011034a069c156829725fe08aa156ce7300f23a0c02d8e930d7e08cc47e891b0eda0c7204cc0991d2508de14f87690639026611b8e87055a0b5475180991d2e1204738809d000e004420d8409082e13ec12682511d163a6c1df86a714b2133498792b5058a15cc1c8822a877f3a3c1df881d17c513ee364800700f639ec7388e8700b60044303841b081217d420b82bf1cfe0a6c01d84fb1cee1b64745827d13721dd426c8e8f12322704753838f1d3e14441b684ef1ab91b660d481a504b605c474d85570ae60efc9018e8e89f700ec14d82010286003c47693fd11363a6c12d8e8a863306940d381f6855b026474b865101b2181c0d285fd034e2f640fc846d0a3a001c02d80951ce2027407588bb123a08dc04c8e970022106c20482ad14b214ac18c8e9b04a20afc4e043198d620efc98542ad812a3a1c7388e9f053e0c6211bce71013a03647438095000e016c0d38e8300fa0b4435f823701d60e6445c819512aa4f7a04cc00701323a0c03d8e7b0b1e16ac2fe86030b4239c4743841b081213ec16a8ea3115e001c03d8e711d0e016c20d8409055a3a6c12882bf1cfe0a6c36c42ad8df201ec73d858f00b6008425f86b10b4e254c4ac922113324ff44e18e7f1d4e1a8412691751d161e244108eab055a1b5227dc00701323a0c11d84fa915f0b1474f829f18a11b6605e8e8f097239ec2c785ab0bfa180c2d08d770db24c8427046d989da140c747803d09721bdc45788b321fe252436c84b289f7001c03d8e7b0b1e16ac2fe86030b4202545f284fb1d3612fc2958dae89f706942d585fd0c06001c03d85a11cf6163c681809517ca39c420d84090a4a09446da82bf016e355a04cc0071d0e1afc738809d012a016c93e4095812a026427d810d021e39c227dc0990212001c00888c71ce23ac403c80771daa3afc75c84fb1d962f6476c84c123a52f660d281a70ed513ee0d281a709f62b7c3b58ed895bf163c2c544fb835206940198aff09f63aca463c099012a0424003805b034a069c0888e7300f201dc7498e831cf607dc3288e970b1e231c4ad89030e91231e74186bf09691d2628a80a38a363a8a04cc095000e01cc03880a3111a026476a810d1e09028e75c810d1de5026604a800700e2028c0d28109034e07d420884090b1e11f400380730bfa180c2d0809881473b640868f08813310440038071083601d417b80950812319c183914f18a102560848007083606942fe84110c06069c76280951df6042c743807300ea22347a782f71f863f1c2d0858f03ee026467a80b10a4234d204cc0e118cd025603880771d0e3d3c7e18109034a17f430181a703ee2b7c7e385a10b1e479461085330e91) (ReplayFast.packedGroup 6 0x3e1c3498043096e10242fa88a51146484487f92cf092e4b7c82a855720b61a5c3c48823014500f6810803d00923a7c01d90090072018c073903509b2410435880b5115e228a05ac03901ce40d426c9041016a00f40248e9f00c600bc04340b5807a012474f8011009e02d476f803b2012042408582e91e21039e01e80490022013c05a803b007216ac13184e0807b00ec8048039096e00f482084dd1d3e408401b806304a2022c9e68fac8147484c3e14083901e4542025c0cf012900f601d80390bea180c01e8e9f09b6012c2be892b007200f474f84db206a012c82a88170076402481086b10105012e01c803d1d3e408435884db206a00ec80482651fda20840258083937e3cfa025c1a9034a0e2c0b7403da04200e403f86cf007613843589009006e12dc09c8bd8807700ec76f8135118d00ee01c84d11d3e00c48108063099e410435884b7256500e601e80110096402409d80391e2201c403b90211d3e3d8c26184c1208240d491e869913724ad476f930f1e7e415401d80310aae050c7c3869106e2058201cc1551f5a04ec0259009007a016c008841b0812104420b80d900723d8c0398e9f2042130c2609041206a48f434c89b9256a3b7c79f90550062042c01d8f87058e0e54449837104da3f3c17b82d127a6353a01dc9b9247a106c204841704c6099c162839124e100e60259009007a004407380391d3e00d40188f871dbe1a9c4e24039807a024401e902101ce00ec0bd804b201200442fe8603118e3b7c01c8f3f014605fa01dc13b009640240848083118e3a7c76f8095007609847c340e78276012c80480e70212231c76f809502163a7c446826f204240d425f904081cf039c0bd85fd0c06055c446902102ff40d42d093a282af05ec06c815500fa00f2073c1551f5a012c804803d00b600440488e9f02ae3b7c04e813f1f9e0b44073933682af48f44e281370d4e09da0aac13b0096402401e805b00f201d478890211d3e130c2609041206a48f44dc92b51dbe3cfc82a8031021609442578f86827700f40d3813b1d3e055403c807b1e2240847b18157021204d476f80310792027445288a321fe30c4240805b02fe0bcc32e914082ff05fc2d34157807a0554810848100f63d8c03c8f1102763a7c025900900b6069c4638edf0062042c1e4809d17a22794452823f05e605f45fa415582763a7c0259009007a3eb40ab8f11025601dc46390211ec63b7c0188adf04aa055481a41579f5a04ec74f804b2012408435f8157118e3b7c018810b2281055e09f81351f9e3b7c4ef898e8277069c01e805b0bfa180c038807500e604ec4468f111f5a40847b190350b421afc2c785551a662ff44ad80e12545012e01e81fb00ea3a7c01b81571f9e01e4788810f2042012c02d8011083610240d281ab0112229490892210402194c3588495208213b41288f87058243e406a93d2840300f40fd902100f23c4402581571f9e01d44a88e9e83f7055c7e7804b007a016c7d681fb1d3e00dc81086bf040209567e78fad1d3e408412a903502f633ec03e425580b61afc56f82019ec601dc93b8f1083f73eb40ab8fcf009600f420d85fd0822180c0388073111a3c4417b90211ec640d42d082d10b1e36ba0abc04b007a17f430181571d3e01cc44690211ec640d42d0928682af069c09f81a50cb600f40ab8fad204201e47888037009604fc246805b002206942fa81ab01162294451922121fe4db4828877703f640d43288545254a03343d282b51f0d07ee01e807b1ec640842aa86b104ae41020abc037009600f402d8155206a055c7f6808b114a228c1e99211128243fc4cc9021259e464c05d905520b64104361878910464a120abc1a7027e06949444155834e04fc0d2876a8097012c24e8e9e8097152c810403d83f6410402590090402095476f81fb208202d41dd804b2012055c1748f11013a1a1401e847f0bea181c288841b081206942508e9f02162f4c5e189e5058e014c1138f3f17da056c0aa849700ba4df2250c157009640242fa860704aa144476f841b08120694301888d008e012481a857f1e7e0b1c2ad8d111c6202dc6ba42e98356069c1744157809640241dd8255016a07ec82081ab034e055c174c10720420ba435884bb1f5a01bc45c4157809640240fd90411e22055c100c4bb2041055e1dd82551dbe06a40d589e70216026c74f404b82ae3a7c1dd804b0135055e0fd9041035606a4243804b005a081c7d686b30776095405a806102ae3c4481084c31171055e0d581a900960eec12a8edf03f6410408584e513cd012e0d581a9221e3e1c02580551d3e3cfc48184a1204207ec82082551dbe00ec10083bb016a069424086b10986018c45c8f11013a042c1e48bc317f622940ab82f2917306ac0d388b8920706ac0d4910f03f641040258e9f0836095420482c7077602d476f81a5034e408435884c300c62f4c0858f111173041c16582e909624b047d643bb8776095609a8255204122664c490f884ab07ec82088c720121a140d281ab1172240c48e84ed04aa033414b82b51f0e010c9f7894f113243e212ac903118e40240d281a7008a013474f8f3f00c609544a4c76b2069247635888c720121a140d281ab019e034c0178045009e0a5c74f8f8700c643e445788ec918f01444634903898612ec74f9009008a231e28289749173)))) (q (q (ReplayFast.packedGroup 6 0x81c016901d00b601e403d80891e1a3d7c45288a3244243fc87c936d12fa1a44822904d17be05fa0aac0350212018404488a5114648844a090f90ca6263c0918f0c82531d247b840bd9dea4f7478440b59e52043c777403b83063e2c7c88f8d0df21e2434e9174800701f401c80030df200ec05e802f006e00d401980b5025104e694f9390816b00e40d281ab0a16055406a82bd1ef23c8434f84ab14b215ec7c080b51f1a2f5c8a389c2817b00e405e8139033b04240434139817a502c01c81a50356142c043812301aa3c1414b82bd00ba3df404488ef038902f601c86f90272142c05e4139809e004430385fd0bea180c14b80c5027248840e293832816043c28d8ef4827303ac45289530112043c9ad89a481d706ac0d3806300c201747d08f0505ea041a05ec04f009a01440d281a701a6042405e88a50112018c030805f1ffa3cd47be8fa11eb21a141c18a551fc502f601c9221017a3cc46838f790eb61a1c10c873706e21a7480840bda442484401c8685092e155ca058f351efa0e0c0c1894304323f8c814901906c220cc34e808d0f921cdc1e987890eb6266481686af26b100ee01c81a503563f0c03186b1017a03ac04488a507a648844cc81390a1603543fc86d30eb600ea09cc039052e0af40e28f7081d706940d580ea817b018c01c81a50356042405e802f006e033c2878fbe817b042401c808702121ac40d2804f1ee204e40288fbf0ff21ac4956400380fa00e40018109017a3f0c0318087005e1ac401c81a5009e3dc4285813981a60a5c0ce40bd821200e40d280bd00c61ac409c850b010e034c017804f052e3e2c0ced259038904e63588039034a1d8c09c850b12ea034c0178051009e0a5c7bc8687280104e63588063253e4d3a05ec039034a40942858087118e034c017804f1ffa0a5c7be934f244e0712001c07d017a081c09c8003281640943568763033a07ee8b3934e833b00e40d481ab1ffa121c028802d0252016c9b14161852e03520aac50b034a06ac0aa8123019d000e1038039035206940d5802f000600dc01a81610ec604a4984815500f200b42438d07013b0af404e41298c0e06942fe85f50c0606ac9c181291ff905860d281ab201a04a47c54155834a06ac78181291de904e603e8039034a06ac0aa80eb805e04e205ec07d007206940d580bd0d6603ac7e18133228204e601b80351f7e3dc4094c50f057a0352075c0bd0d6601f40759025025204ce0179140825303ac7368061015600e40ce81a50356142c04380d502460af47898f8b006a0b5c04440eb8d6601841698763134e145205ec07d007206940d58f951f423ec43b18d131eda0af4027809d8a16035203ec039000e0254008805b00fa01e403b80eb017a04a404e8f951d7e3e847a580310d62022445183d321fe26642aa813914b23e9204ec00700fa01e40758039017a04a403b805b012a1acc0b084d3006200cc7628ed51d7202747718eb3197e45cc3418ecb02663b9a0b0c6b3000e016c04a8089114625049b7816105a645047e14161800e016c35980950112228c4a09361073243fc03c8077204a3d9424d897f096645cc83285891fe220b43fa4129800e016c04a8fcb1db63ea48228031025102f60038011017a07ec0b0901c83f7130c13640eb8a3601f204ecedb1d723afc77584c312fd01f6003805b0042025401c81fb0d4201f480e8fc31e0a3b5404e826d0792228c4a088b526a23e8407582cb05aa409437c91750ee6472a136c4b70992039c7fe407d800e016c04a807d0d62130c8ca42018d0a125203ec00700b6004404a80391f963b6c786803102c20224451894100fa3d7c03d8fa90d7e263a03ec0391f963c3476d8007002205845f79045012a01fc0bd807d0d92080416587730df21d62100c0390022058402d80310112228c45a937e83f7001c02d809500722bfc05e8089114a48840fd820084ab08ec17b4201a03a3f0c5f081c51ef907ee04a8aff007202f4a05800700fe09dc121807b012a016c57f8039017a022445190ff114a488400f8fcb1f063b6c7868f5f09be0dec5f7897d200a1a44822904d02ff263482440bda2ee001c00883bf02c212dc80e8ed50992132c7fe80bd093d058626184c1097a40c452c900482af3bd49b68f8a82ab0efc7e18fcb1fa61ab48a0413b8d72145411982dd1df504e67d48fb1269e3e72073c50311ed030e5688f94816b1a7c2438f810996081c30381a90bfa17d430181ab00aa00b49c1807b0d623d242c7855512ae489405a8503095502d62ab857b0b7a205c7c640a3825e001a043c50b12e900f63bd86950e6d00ee20485f50e721cdc34e8858807300e40438e9f2042137482086b109b640d401d9009007a3e1c34984b70352069c0518945242243fc4c985550d6a49cc7b1905b104201cc7f683c10321028e01c80871d3e136c81a803b201200f47c38693008612dc0d481a5092e4f5c2ab8f3f008e05c2043c03b201200f47c38043007212dc81080a30212021c26c940b2081021e01d9009007a3e1c3498043007212dc04388a52422125c2ab88a321fe4884810807f206a138496792df20aa416c34b88230f12030c3e440878146042481080630076402401e8f870086021c01c40a3834a069c4a4902100c600ec804803d1f0e010c01c84b7011600e403f803b0b5613848109009007a) (ReplayFast.packedGroup 6 0x6a420485fd0c0606ac34a8251247a4c843998e7f1d1e3a4c14b80430972480c2ab85590ab63a9c73b825b009a071c745847d005a1ed44d14091810e505404880390df21b243b987588123000c02580871ce603ac74b8e871d06019c74980911d3612fc97940918006012c0758e97010e39cc74180671d263a1c04c923d1d1e12e4979408f8096000c04c8039002204ca043c08f01d6000c0258e97013200e40d2850b010e231c069802f009a013c7498e8f052e39dc73f84b927b9023e001804b023e0262025c04b0122028a025c0c30072012c04780068097024c0758131012a012c01c8bad09ae2f9a025c131000e00e405c804a8263030c047803881d7000c4468099026a2f62061c011008a001a05ec06f04d902d60379234813b1a1401c850b034a021c069804f052e39fc02d922113264dd2047c131010d016e021869321f1012e30385fd00e2147201dc72b019d000e01c803b0096000c04e808f0812104412d805a811f00e4001803b0096027425b869500fe023c3b886c10172270437880b5000d023e01c803b0096000c047809d817a348a047c1a5034e33e4a0a405b88fa06940d389dc809700e4001803b013a02f4061804b1ffa023c003809500b60224451894101d601e47d085150a364092075c5fd018617d430386030072000c01d80bd1ffa023c76a804b013a0254003805b0112229491084df2706228c4a080eb204a04ec109408f807206940d5850b010e048c06a81091e0a0af402e8f7d006a02244529211034a06ac3a4808f27dd03ae05c8006818700e4001803b0186027601a8037034a06ac05e84d3013a3de2061c0630076000c01c81a50356030c07580bd0a16021c09180d502120a5c15e8089114643fc0ab87491e064db480640eb818600e400186950df21dc407581298a161cca075c03b018600e409a81a50356033c39880cc818b00848c240c38072000c07580c30a361b0437c87710836104406282f70eb1031612891770a3e4c82061c063012a022445190ff1282012c00180c50186450432986b71dc60dec128815681d700e400180070172018c04a808911462504025803b0d2a1de405e80c501861b140318089114643fc1288157114a488490886f104b614fc28c81991232208c55686bd09be2a8c80040c381862ac41bf40c5812a001c03c92d322821adc7d840b98836104437c87710d821d6428d8254809700e401d8fc30172018c00181a5035602f47df804b09b20314285808701aa042414b82bd025103167e380371f86018c2fe8603000e02540448aa311460bac4b38fdb128243fc36192851f2a08fc03d85a10fed012e01c8003007602f47df80371f8602e4031804b09da142c04a88a6809700e401d8fc30172000c05e8fbf0ef21a540d281ab018a3f1c0758109009503ae01b806301122a8c17591f51fb503163bc86070bfa19442a281350256001c11b851c817b133c4d540b9896e12f453040b5906a0af4139408f89da058201dc011000e014401d8fbf063600ec7e18011000e013401d8f29009e3dc40288fbf005e00e4001806301723eec12d8f95011e1b040bf82cb04d9023e7ca8fd3033a48d477d403b8022001c027804d00a200bc0018039038a00ec04780bd04b60314031826f016a03ac04580b9114643fc0ab40eba01a03ac78140b58022001c026802f1e8202d4455426f9fe23bfc075c6b727d902e605c927f11e903167fe8f351efa3c147f18693021e0e0a05ec003038a00440038409034a10440d3811f13ae07d2047c6c50022001c02884b71a461de428589cb0e72031432885448077000c0e286c50022001c02880390f9a348c01c8003038a004400386950a16023c06280eb052e096c027804d00a200bc16b88a5244200ec7988f7911363f7a01dc039000607143628011000e05fc17a80190d2a1f34285808f018a03ac14b873f009e0134028802f0076043c05e80b4807700ec3a48f7c807700e40449141114a194c35d9211244243e47bc803b1e4107160e28039000609bc008800700a23e747d084bd005e3ec40ce86b727da3bda0e2c011000e01440018039045a01840e28d2304de067455882d71146250428a82330d7e409216bc02f011509be3bc86f9135907161168039038a000a136c6bf261907160088007009e01fc30385fd04e620d448b86c10a3a067620d841105f2001c0d581a70246041a0bfc6f902ab1dc43ac40b98d264f9a03ecba702b62e7a001c03900fa000c25b92ed0172000c03e8039096e4bb44029004826704d40434003883610440d581a700063f2c0e28fa9203a055400881330212043c786851b05f2041a099c6bf0265055600181c51f52018403e8fcb02aa401401b807f007206740bf80891f06229435082bd0456484413d8385070e3cec0c19048838b000c03e8fcb02aa401401b8039034a06ac80e8063038a3e0c15e804f01aa067427688a6838b018c0aa9005006e00e40d2869302fe013479d81c50212043c786850b0a36034c82282970d6e496487c41c58d26018c01b8039034e02241c188a511463fa4908922121fe125c0c193d70432155c824903106c21a7441987c90f1241344be8bbe82ff05548028693006e00e40d281ab033a02243a488a5052e484497b80d482ab00e40d481a50356121c028850f01aa25d414b82bd02123e0c01a81551f52)) (q (ReplayFast.packedGroup 6 0x18f46e0845f1b32165c6818dba9a0f11d486e4d038c8622bc6db8adb15ae139406c8d030e02272c9094d0389ea123c2948db094f71ed40c28d8514f6360c4358d868b2f1f542a485b10302165a53dc18519fa10d408488af01a6061421a88af1af602c43e08d7f0c2e3564692845901c21ed46c287af1b0e18f434888e311ce239447488d71182249c4ea814915a20fdc0a9834308fa103422f838d1ad64fec3e9886114f60b4c08b4a7b9b0e36146b587d301620ebc40e8d0314f605fc12890e894f702c453d90db0dda35e2681d0c521821b2c3f94d018ff20a8a4e6c8df139933ee22c845b1a8533e648a82de97eb067c46e49a585022372463c8db12120a920c2c9a519f20dfc4d281850f6a33ec5fa8917118d2fd648b8e60830b061467d8e1d134a1ed45fa8e1e99f726940e98cf9830a252267ac7d51963152411bc63b046d3006145832305812ff63da8bfb86fe07fa5fac86b1c452fbe230847c830b10f419b83ed021211f410d83ed066e10f4206840f08c606125f6c72917d3417c23e4379909210f41bc82c10bea0e1c42e437d909210f4317837f233e0e241be934303912f9e25593fb00a20afa5f2c461064a11f2113c43d044e25525f1cce717c333845efc86b19c52f663da837f03ed2f5e231847c97a72f4c6ff4bd5887a1efc397885697a737e44358dfa97a321ac6e04bc39a8634fc5dfc86b1a812dc6394878095ff21ac6df4ad1816206ca55ac46912cd2ac6219814894f702c424790d8934b269c4d2847314f52a8e6e288631b8129ee4d28a7b08c6103c206843d02122a8a556c6c504f91d2e2a887e50f561d2a1d2c71d074a19f2551c21b030929ee23a89a494c31b2c41f4a55821207da03dc07b04d926964a88ca3134a279e67289e587de277e67189dd90c6339a4e6c9cd10a500ee01d82be934b254465189a5087a11f24ebc5ed139717c428e49c589ce14724e0c013020d26fe0c08cd6935b21945bf49ab90c6387a4d3c9511945269619b833b100d268e36391cb0fe5263e1e687cf10c10b9607086910e860b944734185871a06148f6498da1be4244085910492fb09f413a807524a125d613e82750adf01d42b74967821207f2392c32905162472114c7250451255e0fe891d88d224724aac0c7057d25464a68ce48aef18a42bb494d90d2339a4a4c10903fd24ae48488e685c71d0c171491d8ea648a248cc441115d1c66692826f1a711c5e39481aa8cab1c6432a8716922f21bc4398e5a920721bc72f45e58f6a0dfa0ccc61503310c7616b831d248d074e394919e839b477407081cd0bca074a47ad1eb077923be6c1826f1c9d231e4428e5c917302c48ea48af8e4e16fa213c427029122ae3778840914f123c27a489b8dd61e02449c40d07191e56426828f084107360d091dd121e073449646918c7a1a42172c91305c91cc63ca8dbe8197032c398489199ee038468247f78fee35aa446c6eb0676086c13a488b869224b2423c45903a503f608180fc905b06a41aa91e28ed703fc3b540c982d20322402d2470ff3242446d47f78a7e342a3a4c7490cfa0a0456d46bd8d7a238a3f3c7c307211c5690787148f9b10fc92a47a58df20b023cac0e11a7d1e1e2e585a48ef70134992477199ae060461c476b81f200b23a6c4890a391d2e1ab87948e932acc55a867c8e7b2dc45b9867c874b13a437f41cd85be0e940e647318c5a072235ec8d70a7d03ae0bd822d01d51a5e10d82768d2b0d5c210469181c2074a343c1810399197668d81491c79196e6e080e11a81194e4d088f086f310f41bc460780a212aa2dec28b087a000c8f382be814b029414a437985820de4210457782da0722286c70f0a19156e43d8e608a97060431d81d08a7f187495c45198fce1fac33e450d81660a9a27ec07f023513ee15384f71272242a272c74b0e9e19f226fc21b04f908a621e832904520a2c16044d38e9a1d4433e44af88b21cf2250c057253504c625d8130893f1acc27d449d89822a8a24dc4bb2761120602a926885d71eec1754255865209520e3c633038d02663418098883f10f485f441789964f021e4c07726550efe03092ca834716ec658406780ce4b120a2c1a302890eee4238786876b10bc18d41ab888206aa0cec43303390ece02193ee830701040c1438180da25f2136c64704d904ee350813a81870e0406140a38d46028a1c1c43b23bd0dfe317929086f7015c938431b8c364e5217ac61b0aee4e520b5c16b03910bae1a9816d12990ba611c926685af1094188847084df185c95c41498c360522136c469020a077a12ac23d0ea247da11fc18f271108de44881d08233074c2e0811884270c548eb41c78b5a47a20e2c465111506ae3da8856833b18740db4199822e22f445f91dd12c241740e9417f80f249420b0c7310b7d055e32481fc829302c40db413b809e0af4115413389fa14343044131806e1a14358808b25062294451921121fe125c2d88bda823f047c94740eb876a0fec1d940c38292501a05cc06126dd028e02a93b2813b189427382c881331abc40086d48123097c1c8408f902e1b52043c5030e65012e03b819a8007000c0258e930006012c0438e9b007203ac74b8e87013212fc358813300a23a3c09a809c810f00e4043841b0822024417e87730df24da417b808f0006012c04c850b01d63a5c743841f0c0e) (q (ReplayFast.packedGroup 6 0x101420382e903ae07123c7cc531a9e003c218878f1b2634241838281015e14fc46d8909138e14346ed85231ba91e3e3c78d4f111e27342188d991a161fdc1838281015e236c48489c7054e0a8c6fc8701041a1bac1a189750f012736611834b1a9e2734634478f99220d2c6a7878f0b2e0a0456a84311086067c46e853e9aab248c496827f04da04140bd82f7045a0eb227ec20d09fa09f26a7c32b111e118c23e8407123a216a56ccce307b23242447c00f07e62b6444783f307ce314c3c7859705022b542188843033e14fc46a892d0696339c4318dfa911f0cac1f983e718a6003c4478ad99bbe218c6ee488f95aa339c447853f11aa067c218884310c637ec56c834b125a09fc48e43c387860bda69ac15b23b518ee215861702b606d22a5c4550a950ec60c0863b0762445c0e84bef801e31fa4f3c33317dd273614084310a7e114c4218bf4938b0a0462947bfa3fe0dd23dbc7b70cf910ce30e8433139a06721cac025002e033a123c48b090e15f20c2d2d1076902464398ce680f702441ca400f830a003c03d89e71a6a04240fe8247034a1104424846923e60dfc8cf862f0f5e1efc082864723d6062c4e28d410e6d091e1bf87bf0f5e1ed4220919f021222bc1238d4f163d091e19781a50882212423491f30c5e4be4269823d0dba091c17d81c9023a494c11082769aa710941534d4f96fe21bc5bb4d418df6147269ac94913cf279c69a83ef17c534d6007846100f611049044d1f8722014c1c74d078036004406849c58c8e27125e1c63d08ba074255ac4410f82189c42e46d988ba1b624f3c00f08c201ec2208333100f0fb423e4253a4f643da064c27f0e7e094a03dc0c900f6003c197880692af03440e447b981561ee2064c00f00f60ccc42d407b819201ec2ad4169820a05a203dc3f100f51ee60a981c88f5708b439f80d905f505a63a982fa8193279c03dc07b1786201a03dc07b082a2f0c007810912ad01ee6728bc30ab62ad45e18d07001e259c06487531a3e10fc1c78205072205940b4800f0ed64cb417d807b005903265e1800f0f721eac0648d331a3e134a699cb1d10d22df2064cd071786259c007843f156a069467e81850191091e68e8169048d03260648d1f963e21a45bf40c99a3a1eac3dc843f0cfa1b6c3c0873b0a16141c06481c9048f05943b5932d05f6091c0164ab597862ad40074d1d8412081c17c4d1b89d20b2268bd18122b60a8486e4d138d421cd2688c23d05f5341e0848bc303fd340e3ef886099fb21348a5418b8eaa1d5c33e41878316061c0164bc3801e2bfe21a8bee95b3398422b8dfa95ab347c4318d208d2b212c34a404d809a013c1c94aa39a3e342c3e98d20929b11048b2490393ca33f40588d7a8ab7156c481400f929a003c4efcca319c621bc673494d929a17944ef400f87da003a4f2c0af24bd0326316843f019126ae0f18ca29207398c4818e208ab7156c43489aa929b33944ef89e503c6253465149e599ca003c08489e503f9277e007810907da07fa49cc54d0b0a16042e292ec9227154c30448ed8c8627120ccc709033122d6377809a833302cc0cc47cd8f761f323c7caa31b85044e1c686a50721003e673800f0f1e044c1bf87b510de338a3c7cce7022619764348ce48227044c651455b8ab6388a0d8c4910d21044e08981b1001e0dfc3da8be28227003c21f81e318d206c48cf8185115e30e40f18c5319f61c040708281060e339c66086910166238c47389071182244c152811305be083403f822d068609ca171c0e105c61a420d8c1b110b5124647484008363197400781e3092206c232dc4e50a2e144c3c741b199ca31a46738c3908620a0467d869111c6241c28681b089230c1c634439b84ea09f403a92308427277c67241b18a463302007c00f184505f61538501121617a40a2c93909ed027e23e846303ed003e00781b108820e6c2ef885710b21c04315865a801f06146ac8aff1b7e0c54057842f15b22b540d8844107360d842ef885710b236e4380860b0c5609bc6db88d511b623044848965042613dc08d84f5054e0a942f3809f00ba00d424883ff041a0e4c1c7815306a6366410c88ed116a003c076817d02892bfe0d884410736177c42b88af0e0231a432dc65d085e02bc18382810cb629ee3fc82a691df08b41e641b1984604240d881fe8e3301dc0c841b198d210d41cd8a5508c611f4181871906a60e3c1c8820d02a6197421780af050234040d84719886a31a452a846308fa0c0c1cd8ce5033e210c219865d015e0a0429f88d511b62424151820d071e0d242cb892c8737252438c839b0f6a10d45f1889188c6340a38cc85b06862954231922e8cbb0614629459788a6116c6ff439b94f6165c3e087b5086a061467d839b17860e7407083070cba394c30b91d68cbb1a4447188d704de23bc4358e50873b348468e886b1a3d0e6e4578d0319f60c1c1cd8d2119ee224468b8691016617421cdc45f0212034c67d8281060e067c21780af1a0e0e7432d88d5121e0b7c0e68d431a5e21141cd892c839b47740e686911bfd196e217826f0cb90e760cf8cfb01c2196c6a18d2f0e3221143e988d5125a0d0c1cd839d21ae439412490d08b2f29ec3df87af0f821ed46dc8dc11b8a2bfc682826f11aa47746948dc508ba1b6446d896512e202bc21a85971a070d0c23e45979b8a) (ReplayFast.packedGroup 6 0x1f3c430873f0f021ee44be822b00220124928827a8f731984350839a85ff10e41a1890f139a0fcc375800f07f20bfc291873b0ce619ac3e5839b0c5204ec37481c88e930e9c3488c6885ff1bac1a18439121e27341f981e3001e0fe43a485ef0bda18a43e5866d0f124c541cd82ff0a5249ec2d485d28e930d0c21c890f139a0fcc37583f90f022f744e38413034a003c2cc866d07361ba417f804f03911666272851723d50fe633086a50735066642d89ab0332259a172c3eb05d10666075919f06fe1e5c223862f1092213c0078199066e1c8448782e507f20cdc34e81a508c20a2c8f9892108421e3433e823d031647da1fcc00f111e339c56c8bd306960e9c6708bd1177e0384171869107f2238c473891f11820dd43dc87f685cb03ac2238199066e243c4e68ce119ce0e9c61c863d18d20c3c3a1869105ca166447489d510c20e84648459987e631a43a180e12306146c880419997c6111c4e681990b311cc6321851c8b33339c2cc8c69138a30e22ccc00f1bb637e41a587308333111c13783f3139a467c1bf869d0c5e0694007845f073a0c0c3a48d8716fe39746e28d431ca633ec07081991c921c7c2cc4749888e117c1ce8303109206941bf826f07e627348cf87010d3a18bc3a487370dfa10841a4873112ea003c6b08d2b1546364a4f2c5cb23f925d6634884519f627944ba89c5938a0b8a4bacd2512ea34e24f2cd7b154634da4bac42905021854059817c8e6321140078d831b7e1cc46ed8d3f08520a0467d86d9034212423a4c84923e61e9c34e800f0e3e16643378a8d15b62dcc3a482e28b3321248f9826f0a3225d43708241107e0f444f2814b15aa139c2cc4ad58326174c008809305fe09e24d5c9ab01d52a8e14082e281d31114074492196f6248452ac445084127961f583cc9397087c13a46478856191c31d4995804a007c083492f88a64162491c42b0c7647fc69a47938f26154c1af435b86b60f3245ac8b504e5173e2e7809a86bb212c1ae8420924319e4015835e802b008c00a80ce9207008c06747f7861e045a171c30f05c51efe31c8d0281d703ac52a4161888a05821ffd1ef0c7503ae075894887f734cc5bc439d87d211f2137c627132903ae5f78c2301d610dc19b839d08c609bc4e38ad919ce0cdc21b83fb07fe0fcc5f08729239e215c3138797085632446608ccd06960524323c15b0f7d0ffe21b816087f7118c90e439d81d610dc19b890e863719843ac426f81d60cdc21b846308fa0fcc10940eb81d6314a136c2750fee09ea075c94904de11841ff843b001e04241368d090656273448781f7085211f468583d506960e744578d211546240c069884508ae03ac18d43ad8f121fca075c3d5020a05a40758eaf04b2043c737431b9a16348422b8845154634241a58ec301d72474075827f125d09b608481f7085e0ffc21d826f001e0eb419989e7115e0f54136843b13ce22bc19984611092069c8f9842f1a0a2364490831b07f60f5432381050ea605a43a6823d04b61e0497c89230f2e1eb43fc83749247272c42c431b86362114673431b887610bc4578d0511aa0ccc0cf891d04fe24b41a58ad484db37546ef89cd121e0c6c6ee8dcd11aa1f4c49180eb84da03ac0b445db8c4e21621d6cbd707fe09bc21d800f075a376c4e685da875b04241ff826f13ca034c21d832b015e3b1c48789cd085e2f4c1d6845719cd0eb60cf846106562734487847d07aa2f4c1368105069605ec1d688d51a0b052466043ad924624b41d6827f045a0bda5ebc31519c12b56195890f1921279621d85bf0e5a1c7c315885908c221240d391f3034e191c08284e723d61e2c33e818b047a0cac17d49cd88c20cac4e3c3f308f9263e21d885892eb18ac2df88590e3e1cb49dc490f88be24161f3847c85c71164171426f84de29521b2c7b310a909be137894885470dac1b293b5054513f621484fc8ff3056c6664363a37a1fe418d426f98a60ffc21d8463001e042413788af13ca034c1b18d091a0a34841a18429060e0a04422845b08fa3b0c1f983e71a162a8c1a590e50a021c048e788570c4e165e3c492d70fe50d8e08483ff087609bc45780d306c6165c634800f18fe279418382811d8e10bc0cf83e7074e324466088918696237418d459788f60d8e1ff843b112209be61183ff06c60e9c137859707e62f8a447cddb0bb7377c4358ddc8b2f10ec5eb43a78b2e366422b8dc484df0e9c23d826e874f0c0c21d800f1bb6377c6c98dcd0e86223c14080af085e067c15383a71216176c44f92b884df31a4181826f19cd0d8e1ff843b08c60f9c23e836319ce116c634436386060f9c057842f033e10ec231800f06c6376c6ef8d930e862114140888f054e1404482890b0692273c487889f05c24ae411685db131d223e38087090b7e37521b1cce707ce31a4137c845015e10bc0cf843b001e0424140836304de4ae4305885919c2333443587b319c50d8e21d88d511b624b44848363054e0a8c38083670b7e473c069862702e6432a3c7c1c5082a0ba21ffca5512920ffc672437391aa2364496892106e50a6614c892c89fb235446d892d12120d8a1ffc2130f1e223c27e83ff18451fde02482fe89fb118c3fb43ff98a614fc46d8909118202bc218888f10b60d0c37584fd18d10d8e1ff8363054513f6183828109fa0a8a3fbc32b08fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x341621a8d0508f934666618c55016e3092684cccf19c216dc65a4be9886e2fa25e6c40f08f92f2e85b885121752f26906864a978f10ec42b4bc58f6a34225e0c43b115d2dc63098bc5179a2dc45e58bc10e4e220c5e44bc1979a184c5e38bc1087616fc5e24bc78c262dc44438bca96e3184c3068bc7179a0d445e08875179d06d621581b495a3346426484c3230d245e19f8b70911b186c568474987e22232343c875122d04c60318130887f11143a4441b88aa1a1a175c43f05d5102620d80030e02102416248f980de23e2469c06f11a50bd621782f49a53115c6ca435d83520d72692c45508ba3682690c451089a112c6d04b538b764cca0dbc42f036d26362d985b716a5211e07088468fcf190c2d045f78bee1f9a086c98d021a41d408890c28c0f143c3034d19a31612f48c843a58cfa0a3c1d24d1597a62f5e84e8bd72169342e849908d0976423a086c10d021e41b2684c44110b9341e1838d709a0b1034201838e9a074c0428e4be1840a2f8267dc62f10b92f363088613179915de21f8576978b184c3078bc499ef184c8eb4ccb891619e433787f30b3d194e329871297df122c33c866f0fe616a25e9cbd3236a12f48df4be184120b025efcbd3213a2f5e25d90a897a7130c26491aa97a3183c3068e12809b01349294bbf8e02000a5b9cc9f0b5a328256dccd30b5a337256cc6130c1e183468a4ad588824ba442e4aa3840a4d4a4e0c20513812a3633486770e7509c63308270938b1844309860f1a3115b60098011020d159e2b685669383081c13949bf8d3e128a303c69f0c0d26ae47081d092ab25542da85b9199525d60eb815092ab336c2d68cd0924319b433087c2922300c40888abc92171844307860d1c812416294809a91eb315c2da8c508fcf17fc28e41a38346336c2d98cb682270e443c481130fcd231e31d87b7a5a2152a3d4c7a90f6d223e33c86670f910d9631383648f2302dc38488c707690d8e05b870906c50dce0cf815b06e618ea2f4c1a70f22077a27ec69d0e6d0b9631384f910b10b3667382cd19c20fcc5ef42cd911e0b9447a885b18fe339c0f381ed087611f42308ce1187224140b08c6909fa21ac648834b0c7a211421d847d08921d0c6118ce3198210ac137861b02e617a40da88d523ba273c49686d903a2218416683a3225524166488c6918a60b863a1863d03420d2c22b884506120fe414089d311c60b82172c88f121e10ec42d40f7847203dc17b42e19222218417282e091eb03ac5da488f81d60d045da485386960fe21dcc42107720bda3dfc1a50f7d1fe621c89048ee31dc464847bf8c5e23d23dcc6a50f890f9e1f383ed06bd03164ca80c50cf91eae03889c101351e460a584208097008c025471980461c621e2c21d12a9052e1e2814a8047008c00e8106818b031401381068e931cbc3d888568297052c3c8835e876311541d8472b8c4e484a27ec19f034233da151c6270af906e60cf84fd054606e2065c443019505ae3148443018e05aa348c73f0cb7115c3df411981c20462305c45b0d2117a63fc8c228bc31fb40c945cf88760e7622f839c874f0d2c3234351887609ba075c0eb19cd0bfe2348d5485cb0eac0e84213834a02720e6c35905c903ae075887319c106663f285510b3d051631482c881d70664651800f18fe03ac21c8343121e0bfc0f18213115e0dfc8cf869d0e021ca40a289e707aa21240d2846123e61c6c3cb862f1872068428b8c910696339c51a8ce318a621143e98429039a241c48f88c506ea09fc0a9842103921e3433e84d30dba08f48aa41cd8c7a274c471892510c21b643d583ae828b003c63f814506a207341a5884503420e9c3a48c6918a60fe447141cd874e361c6e281cd1c910d461d38d6b1b3237bc0e6c281060e10a405981cd06a105161d38d431a5234bc69b8d25108a0d2c0598281060e10a41538501121617a42f081448a2f115422e8dfe8427084c07543f9850210a4462421384260bfe21c8343121e003c08489cd07e61bac17f88af0c5e0dfc8cf87290a2e0724374827d04ea25f4023807507f1145e375813b1a0e09f44be804507f320fc1fbc4db01350bfe67382ff06860fcc3758bdd0872271c209840f03c6243c4e683a7001e0fdc41c88410f9e25f410f83f90e0204ec28b81c90c1618a461c863d0e92238c47489c913aa218439f85cf15e214a42e987e90fca0e922e7c853245a339228bc2ff021210e41a1890f139a1bac1f983f7107221044be821d0f9e21140f183a7001e30e431e874911c62394474892713aa21842e7801d02ea145c63f45cfa4a209ec2ccc4db262d145e2e3851700fe09ec1168c91069626fc1db451799221ee41a581a1118a31a407082cf02310fe60d282c50f02070c28b91eb0cb50fde17f834307e61bac5ee8439138e104c20781e3121e2734007879707f21664380872b18721d24471891f1392173c336839b02760fdc0e4860b18fe214e67287f7885a214a1fbc20d0f2e0fda2e7c109001e10e41a1890f139a0fcc37589c7081e1e5c380872b07f21f2c31485cf041a04ec0e483f782a631fc1fb83770f7310b467243f787ee0d2c6fe91a91bdd173e15f827d04ea25f406380750b9e20fa2ccc1a5058a1e040e185130b32145c3c542ff99ce0d0c1f9843903c6243c4e683a70dd6003c61c863d0e9223a44ea82ff1072) (ReplayFast.packedGroup 6 0x8c420c8413079612dc024841d109617ec3008d750b42250c3fa87fb0d4e129c3fe86c705f208cc2c88fc51f463d6c813901b073e1d8c1698d9b1b2e14e42d98d988b2312fc7d38fc9207635a441e87630d024a2a119cfe7097e3f92118c4b70092102c20c87e30d4e22c495091130ae60e4411582311fca3e8c4058f5a84631f8c2b991131aea106420983cb096e107420582310b221ff43fa858911a635ac380823291a720647da8f4511a23da22c8c6c71aea106420983cb0b221fd42c488d31f2e3ef479588d11ea1234e6ba899b081610641c889d1107a3c9c99a8fb48b23102c20c83910d8e35d420983cb0fd211f42c889911282234c7de89d19f363fcc6bf851491a720f47cb8f2727023ed241ec06f12f63d4428a8f668b2316446bc86d08fc735d420c841307961f8c25d8f571f3e3f847e093a7073e25044c8883d11a620944c4937891a73f047cf841d1096104c4d882f9201e0b4c6ce483d909621243fe88190fe61fd480986610b121f0c46885751e651f8e6ba841908260f2c42588491fca3f147d18f5b1ffe4e9c3428941132216442c488d11e6e1db436887fd10321fcc81586610aea1f0a2c8c7f504d31ff49bc414389ae02ec00084b704ca098412782690bf618046ba85a90b22050c41e87e31fca3f147d18f5b1ffe20349d3868513351f8e25b84bb1eae3e7c7f093a7073e164c406865111fe23442e989771e661f8c2ba8785202520f681784bb202d050e2fd86010b524a8488985570ae6050c7fd8fb91ed63d1c95b90688287102c20c83911aea104c1e587991f363d547f28f2f1fee050c40088d28f3335d43cc8f4d1f463c9c7da83a30b260dbc6e54799901a0e843cc8f691e3e3d6c341836f0f0a1e8c9664799901a4e9c47f89770f32164c405d02b256e3cda3ccc3a1109223446fa8dcb0fc61e647a245918bf618042d48d750832104c1e584b71286274480d92a11fca3e8c7ad902f10160e7c2c888d11be63cdc2bd883c9afb0b4c6cb4d798ec23f52405c80b10423fea26bc04909ae00024e8c4bf1f4e3f247f3903f1ad201bc40691930d021da49454943928612ec25f90029287406c2628ffe89af12dc039423393760b12118c6810d06262426b90568177000405d84b7009201ca05dc26904c23f341328feb08de09a41278fab04ca3fac7b0839f082610741308049000212dc20c83cb01760bdc7e68f0f05a2102c23e8d94817701c4994400184d2000480f800104d202ec127939b1f55000605d90ff128209940008233046113567ae92fb1eb508ce119917f1eb508ce35993d522fe3f92118c24f000202ec87f8f4d1aea3e8c03684b08003093c6ba824f04c202ec6bc8941000208c49a8823326c20b2c26a90ff128214549b0839904660b2c9a88605109617ec2f9860112861fec3638d7d2481250e2c484b31afa3c1a26ac39904ca13546be8f0089ab02ec4a091931afa3c6a118c001049e02ec87f84b11f4500066c18001049e098413280bb1af213544c99211128227440378d87128608c4169851b204d08c611883991af9250e20e884b08260b2c17c82310d8e0e6445887fb1ffe167434284972036155c4a192991e6e47ec81549d1849e098405d90ff083a104c4e882f91f4601a428d8ef893a33e8c0348ef9024a36144e84d83849e098413280bb1af243fc4a08d831b0e3e8c0348ef89b0f4d440378f069b0735fc6c182cb1b0e01bc11883a1205d361e20c8413079a3e8c0eb81951b0b16248814d838832104c1e68d7c9aff3f940378f9a9afb04948844d7b901a202c7f34d799f2e251687f917f1f8902ee1328261049e09a44248945132235e47e68f971f7a1acc9c88fd90d4a35ec7ee80bb1f92444c4128fc1242a1a142ab84970aea010479540bb8d6602ec4108fc10b36135c7e84d7b8d66203436a859b0d0a3f4426b8fc09af309a4127826104ca264426a8fab203e02f4134824f1f560b4c1688d77a08e359e28d8f0e916321344258205090e1a9c33e46b5a67e4e4482b44d5883a104c6b384d5116235d435a8fe51f36146c9898f009aeb1ac43598fa28d6b213435a86c7239a1d6235ac6b51aea405c3b693589aeb20341d08d590d0a4d347ff46b59f463e7c7dc880d1ab91356024884d1096081424386a70cfa1aac36384d5267e135c7d744d589aa1ad499f8d7525f6135c8114d7589ae00fa35acffb0d6a1a046b544d589aa3f9c7fd911301323fda26ad33f272235a426a9113094e140c82b4d679ace3f947d190270d72076c9a7939110423ffc81591132035359e3588d671fe64cfc8298d7309ae403a6b9c81d1ab9359e35881db0ec64d3c36986831ace4efc7cf4d67a77e359a6b5c4d71fdd35a626b90369acf3e6c7da882122263e9a65fcd671e0e3be465f8f149acf43fc4a093511f664db47d14d659f4e3f249a88f0a9ac7407c80384bd1d39262634286832025016e4c4805a9ac325a446f83b49abf0fbc4f34d5d8d0a12ec9394d5b8d821b2413b4d598d661b526abc06d0b2612d21e1c415078523f6220862122c922ce01b868b092d1bde01b86b125024d62039c0732795019e03386f7116623f2025c12b03ae012a6aac7ed0321353e018934a9a871afc8be4d3fa38221448e24d39a34e468c263909687ff0ffc2384d37a0fe12e48404d35897a4582697c33108f934ae2ff85f10af9)) (q (ReplayFast.packedGroup 6 0x3fdc089821b056e1ee47f787fd0b351e66359868313861b4c7f3875d14b23fba089c37b1fca102c42484190dd23cbc0198adf1fce20942b88112849f02ec13180051fd60004746824f07bb130c7f2424f8f9e093a1c0c75d1fe50a5e018868113d5001605d82630002001414b83811f56018496c890107a60f7432bd007006e358c04543dd84c63eac96c890107a61f3c42588490d4e22c41ee837b06c21ef43fe86559006203c82590330ae21f0a1eec2631f56018415a8edd006202140858f0f0a361b321c0c0bb000a106420983cb07020f741ef86551e9a3ebc1d1875d192519561ee83df0e7e203435782970f9e018496c890112820f4c4c883c70caa01ac805465584c6164636688b087bb203435782970eb60cec1ee86d70da2130c32b8fa307424b6447f897710be1f821eec80d1322265c4cc89410c460f4c96c8f4d00be0e8c1ee806b06c20dec7cf4381800a02ec14b841908260f2c1c085910eee3eca2c9c3610f790e061c083df0b261a042c88fae8b27203435786d11322250432a92d90b25195632a8061248919567a683a319250e0640686af0eb60f7c2c88faf1e9a1a042c986d5132243fc1c08fa28b27130c7d143df909a21241ef459180c2464c4a0899112020f4c40686af0f7a0d842c892450116002c2cd867f005e08ac15b82b51dc1164640687bd06c201848c9890107a601ac25b84cb0986406c3e785fb0c0216a47ff92a10aae15cc2b88798852f098c0008e9d1d0a39f43598e9512fe164c14b84bf1d3112ce42688490eb61d7475083df856e344a1cbcd5d1d2908c63fe89291d3101ae2649366800b02ec131841908260f2c000884b046222c400284d709aa358c0a187fb1aea16240358235898613247ff406b80020a5c74a400580d6212c1cb80051d3a3a147568e91073e1fcc34287fd046900161cb800507bd0e5e4258f611ed63d6c7ab8d750ff61fcc2c487fd09664a746ae4005873e00144bd93a7203d001642588ff12020e5c1e980050116162401b87fb202d0f7e4258fab1f463ee47cf87f30d0a00dc130c7fd250508c6000806b0176098c20c841307961aac1188fab1d0a3d347d18fb90986098445183d321fe26642598555272216247d38fb5104a1fd2130c4c30016022c760803700660ad47cf8f270dd23ed49c8899121fe049c2aa8fa684631aac000806b0176098c11886c7209e3ab47b5902f09864e9c480894107a62644005808b27223bb40199069056a1ba47a34231800201ac05d82630832104c1e586cd04620e7c73e8f611eb6130c13087f5268a0f7a2c7d0ff26b509867ad84c30cc21aac42585fb109218042c487e90b4212cc4a98959242226649c88f690f8615c42ab8f570d0a4b52118c6ab04c600042fd860126c223fc480839707a6256411885890b42163c80f8f5b1d2a234479b8005096e13241308ffe8b1f000425984b7052e130c7b08d6311a24a842b98f3c852f12dc0008e9d1cfa12ec4688e911cf209862b992a084631aac9b08941132223fc31188fb133e19841318001109a21243fa87fd04c208c41658323065e1cd414b87e31d3a3a9475083c78d021d7436842978d56000414b8e9d0b363a8214bc6610d5649e42c783dc84c31ff43308001203e409c1ee8361078e3a5425b84c909963ffc80d805706f629642538825052e408c276902b0eba214432a42318fea1ff435593611282264448083d311fe188c330826300020f7c130875b067616443f18e9d1aba12fc3688e9104621a0402b8a591d411f8e00084c307ba358c1b0837a8b23000436b8e9d07ba022c2c7c361005e08aa1efc7fd1cfa3d847b384c3078d098613084b7270909863fa87fd109209842c78ea5208e130c1ef8deb10d237b22c7c7f50ffa21242c78e0b1c0a21fc1ef458f90921d0c7018de91be2163c11888670ca237e2130c8491b36367c4328da0846340cc2618e988177106420983cb000210742fd88490c02081413d869b017608c435586e10dba1b0417c85a904c23fec7dc8fdd1ed6419c1cf82d31b3a367c4318da084c301ac2098419079609842c887d1883a104c17c8fc51f46409c1d082d305dd164620e841305f216447a68fb30746164c1778df70e8637c22c8d193074224044ac8d571ece0bbc1698f5085df36746cb87d11b41098620e841305f210641e58fbd1f363d547f28ff30756164c6be4233874221244048de71c0e21a47044231840a106420983cb000209ec34d80bb109a212c20585fb0c0222c433e85a90466098441786ef08fa08c426a84d70b223f941778fc48b23164425e8f571fc2404c2c989b48b233a3473e83a10b262c1a130c27b046617ec30085a90832104c1e584d90462135413084d79d5a40bc25e901684c309841d083ab1ea913567428fa3097a3e7a130cb17160e1f44587424f9f363d547f2897f1ff508ce20c84130796050c11886ef049e3a347cd8f551fce3f941198fe0849f17ec30085a9049e3d347d18fa71f7216341d18b06849f050c2fd86010b52093c26a8f6a849f0e7c58b8b07161e1f44756902f202e40fc119c03715bd08c62fd86010b52106420983cb16022ccc59e87df1ff63ee41cf8f6a8287050c74c901b097a400a0a1c1431d2213047ff41438972131c74a40bb909a212c2fd86c30ff61fcc33e882927190006127826104ca000405d84d70286) (q (ReplayFast.packedGroup 6 0xc40198f0f200e3b7479e8077056a0484240926e826f01340898fab000209ec05d841308320f3482783a1026e0d0c1194137901221247008e0910ca381a089c16301760004209841904c6044c37086dd0d861b8c36083cd026e102c209847d049e0a5c6f6886b1bd10a5e42483db1c1a21dc708424f909238e471d88651c6d04de20c8413079a17ec30081372542093c7d1902f0fa216242cf89b507b9093e20c8413079a102c260847d049e26e42b88391052e20241198f971e4e3ed4237836f1ba10a5e7ee8f4720d211bc1b788151ba1093e81f82331f4d04de20c8413079a102c26a84d708fa08ca089c2050d36098c0b180bb000a0004426884b0826212420c88b10cfa04dc7d1824f02860a5c1e6902f0742044a14bc84b077d093e424824f052e3f1209bc137097a212417786eb0dde2cdc59d886516790bbe424824f9486293c4318a4882734cbc6a1413790963e7c35f8137202e04e43f887f30b1216741cc8143259a4aa45ed41399f82102c20988290dde11f40a18bf8826f04dc7cf411396262c5c089813882c7013405d80050002081474e82630d363a5412788b102c5093e74286bf00de3a2420e841308321b8436186c1079a3ab417c8ea523260e84169890105de25649ef41639d2a3a14426884b0cfa093c756816302860efe414859d0fe1058e35f806f10960efc3f881630fe50efe74482978816104c377847d17f1093e7428137882610643e783a1079a04dc09cc809161d04de58b88491626044e37588651615013605d8001009a044c7428e911d2a35cc25d806f2689044e02680010d9e09ec09c811300c6126c26186b1044204dc36b42218986018c9a24113809a044c7ff41378b361d6c1ef900a822704e434284c9022648444c98d750da9044e09c84c90d0a044c1e989991ab23e8a089c0bb0272044c2648221026e3ed40c18f2684431a1401b84c9092a13b496a8557000a21344248053028e05d40b8822304361cec81181bb052e3b5a089c4c90d0a00dc426884b10921a9408986af0daa264c4c88999242225041e992d5092a4b642ab84ed0f96088410d873b1f5e0a5c045808d1d82017408492531df1044e35284c90d0a00dc42588491f4640bc6ac8993133248441e992d50226155c3b3901a8273207405d413780c201aa026c0010d9e09ec05d824f077e04e4250804d1042206481e404d81760004367827b049e0efc09c84a1026e130c02683c70062143c340868320ae14dc977450f80624a0a250c1370af612821e3c0010d9e09ec1e388b110921a043418ee920ae0ad42878270878f02ec00086cf04f6093c1df8139026e0134261939d1ab1013626188b11f4e0f1c0188ec1056a0dec3748fb5138626444cc90ff07a64b7c0468fb902121b1c7d9936d1df2141402643c7878e4a0c15b86830dd23ed209bc4c300c604dc7d38f27104200cc9ab83c70a6f0f4c1ef89990eb61b5a09bc4c31162015c3b280330e223ce409b82b50a0a4bec9298f471de21b1c05a8f428943130c03188b10d561a9c02b884b109212ac95087c30f9614d43fe836104360e2c28285030a6e1c441e3808b24f222a4165862326e60d1a1e3cfaf0d024a0a09cc24f077e130c03180bb078e04e42598fb4827322c43558138878f0efc12786a700021b3c13d884b10920f1c25085710ecf20943e144a188161064250807b06f60ad4388876589864b9a388c03100663ada250c57309410f1e12783bf098622c435580bb078e12cc834939d27210f1e26192be877f093c00086cf04f602ec74283bf078e12ce2b884a1899a4a821e3c06f1162000420584191d521a0c40c84cd2542155c2b98e7900f60dbc1bd833b056e3a841e38ead23261e143d143c790921b1c75284b310a237821dfc00111623a6425f882125f63ab43638ea509664e82127c0011d2a0004367827b049e408c1c0c77d07bd093e34080bb00021b3c13d824f11621aac0028fa300c20e0481786c7204e0f1c4c989911332267c4a083d326c20efc1cc8f0700ee1c4480d84cb082e002c0468f371dae042415a80a109411c4645886c7204e1bd42ce87f5104a40ac428871109da133447b43c791621aac3408381205e1b1c813849f078e12dc26588192542406c1eec57120550e06406928b25b1093e458875b07be3e8c81180610d021d7481386c7205e491425b84cb2542406c2b985711e6e26cc815411389964bba05dc0bb1fc902f642487fd100235ec7fb8571124102ee05d8fe11162000474680bd1fd6098c37086dd0d861b8c3608fbd1ff64a847f989d11202256496f8fe70ae23fdc3b2885f0ffe399205ec0bb1fc200047468f9b00c21b3c261827b017a4d1445886ab10921b4c36b86830ffa3fdc490857110363f9a05dcf9b00023f9405d827b1fd61a140008e8d097a1afc030936b017b1d6c1ef87671fdd02ee0008e8d1fca12f47cd820504c61a6c7de80bb0d8202f205dcfbd1f362134425867d017602f69df8ff28177212405d86ed0dd62cec59e8863167102ee4268759059602f2002c001082610641e580bb04c600147468f9b1fd63d5403086b3049e3fec1ee81131fc21e64342884b26b21b543ad87fd07be26c41c08fee8f7b01843ccc99907a601aa089c0011d1a098c7f583dd00c23f949a288b10d8e3fcc7f2805700023a341318feb07ba1acc42588490f32) (ReplayFast.packedGroup 6 0x15e0338005009a097c7cb80011d0a01dc02b8267109617cc424860100f60424088810f1d823be42829253023e4fec34b82bd0b023ebc3dc868104c101ee0338005009a097c7cb80011d0a01dc7d384c300c622c4133884b109212740448abd1f720f4c7d786c71332140c7d989c304e2076c7da8697021501de35384cd1376039c76089111f5d019e026800504be000403d806707e23a5403b8e91010a12fc0178e98810b01ec000804d010a264474a806f0b1d01de03d8001000a097c744804d010a26444a093511cea3a5403785151d4a02d405c86c71d5a4a3473e807721fe264c908868509764aec47c8e99028e026473c80dd1d5102e600088b109363a42033c04d000201ec00286b304be3a24042899112824d4473a80bb21fe02e4756928d1cfa3a5403793df00cd037625d818281774b3474a40b5810a26444a08001000a097c03d8e89009a1ff405a8ea910023ab405cc0b907320f0493a8e7c8173212c4d88e9527b63a92042c001000a01ec02680850ffa02d44088ea8816b212c42480ba811f2134424875b0ed2021c750408580f600040428e910d4e0134359884d1092023c2cd86d71d421d6c043408f80f600040428e91000a097c744804d0d6612dc05a86d10d02023a05ac769011f039c7504085800201ec02680851d5220441cb408580f6013435980050002212c42483870f720264118407b809a021403d84c300c24a5203dc0851282264448083d311f64844026800504be02e403d808f1312018405a806b2026205c80140b59ab2132c80d408f909621241c386a50f961ee42ab87fd015a023c7e040ad8d0a132496a408fa006132c92d407b9096212403d8681015a0e1c3dc81390ffa1db436b84b70996039c81b407b8d66212c424807b070e1ee4134813880f71acc047807b1f89023e073902b203612dc047407b80f612dc05a902280f71a9c20e840b0be6180495089bb0b020b1403d40b9810a25044c8804d0d660014133825f013202e402b88b1015a00bc52c83ed1f8a408c3b486d101ba1b1c8158801205d03763b4841d08260be43c0902705a637244378da88173001404c80851282264448083d311f64844030804d0d66097c4268849017212dc7e28fff1a9e02d401b82011dae408c27686a1057a1cea05cc9891ffe132496a86d50aae1ff454f4085809a001412f8085098601847e293510a2a044c813402f86f6015c20e840b005d02b6341902a8133212c424838710661ee2042c04d000a097c4258849010a02b404c83870f721ff406e80b924b5037601b81368133001412f804d010a02b404c87bd017302144c8939b1ffd02664c480610a2a4d44359936107321b4c36a87fd027a02640a0803701720c3c186822f114a484406e92d48283212c80b89b1201d04f6831851b1e310376424879f0f3621ac71783ed1bc502b603080b904063f0401b81371fb202b49a48fc4815b1a1401b847f1326266490883d304024b540c1808909da155c7958053070a05d40a082f301ba02b477e811f1d9104de342884b10920e1c35287cb0f72155c3fe849723f23562042c04d000a097c042813700c23f149a48fd926ba04e6353884b10920e1c3e5857b0ae23cac20b8fc8826f25144c8410b8ffa1ee205dc3870f7102160308515009a4d4404289910176042c089c51b1e0d042e0268061268a021205dd39b204d0216030851511621a9c02b804d000a099c12f8001109a212c42480b5010a1b1c829902714b2140c81d873b13861a5c83188270f71021605a93510d4e21344248591010a00fc3b98086816b1da424f4085813222c402b80611096212436690f10a36155c78c83870ae21ee46b28f070ffa454203dc38506f5019e1cc92ea809b013400282671f56097c7e6901f277e4c4c6bb404d800a099c0008d63096e001413380011d3a3eac030825f1f9a1a9c45892a111ee1aac276901f098240cc2b989bb01ce3b743889043053e04440338f0f055a146c823402f824e29641624005817601340898fab02c60014000827b005e01ec82792d912020f4c0308657022601340b180050176000413d8fab005e01ec82792d912020f4c03088b10d9a02d415a8edd006202140858d66816b413c3fe859306f501ee1278139200e407c2058849083202d425b84c1254240cc2b8857320963cf403d836f10a2321205ac139200e22c43639047026e08144268487203e1fa428c8061027a02d47878077028e065a09ed31d1e7904e609b8001091a00dc6b18139104a40cc97788a524220a5c821868b046604f43748f3c852f213442482b70e761ba427693ad1e7904e6000848d1ac604e4127c381208504e6825868f026e102c20c8233049e0d841c881391dba0a5c9cc88b2852f1ff44a589b7257a155c3444139806e04e2127c7012096123430285f30c0208ac029804f1e7a161476e851106de15742778dd2846700dc15a8edd027313bc24a894f115a4bba09bc0610002212c33086a10d4a089435382232086412c8038037203e358c35f813726c20e643fd85890b3a162c819413791f648440c188b31e7a04862ab9256805f044c026802f11623eac000901f1ac604dc42587f10fe616241cc8138805f058c02681131f56000413d8005026e1b1c80f9047005e1fd41cc934d096e13049f49032805f16242ce90330982162c05a802f006e)))) (q (q (ReplayFast.packedGroup 6 0x64245835100f6160c2be87330a8a06fc850813502de41ac042829f141502f6333866f013219d433c80bb0e7a2c7c4398b7e817702d44448a3c816b2c8c4388b2e815b03ac4f74099890e050c05680b50972130474780988173426c26290aa816b121c0a180b51d26026205ac4870286348c04c40ad890e050c05680998912122c04c40ad890e348c74b40a18dea1c5204cc64f0c9a1822047c2d3011b4a4c28a408381062ac2045c0210032026a044c2d12109021e21a8d5e810b0ce410d82c280db01b45b74083816226f203dc625048d01de4f7800f15e101b69c68ccb031e2a6a035c6670cf21f140358b3b166a21e459c406b80fe121c2638d39238a34fc40a8b9280d320c43e240678cc219ac39b405f92824f6a026c68d133e48843898215109e0d843e2404b95a2342a018c6f906361cca017c621131d003614e90f880171fa42cf4009906a1762002c2351d2a12ec748400180120034002825100023a5480f84cb0992406c0178ffe80130034002824d04a200c47f2901f0012012c00586a5009a40aa005c04b0012002c0028251001a407c1258fc5049a00c402f81fb204d017e426884b22ea017c4f8852b166d017e7e28fe50816104c23e846f163215044f1404b80120034002824b1f8a094480f884d109621243ad87690ec6408c81386a10e661264292851f13d10026006800504963f14128901f0062213442481111dae00243ad876920461a840944009801a00141258fc50062044476b8251203e09347f2800b0002212c424805f0012137c03386d71326266490883d3015a012c2ab8f5b0f964af4815855d1e6d019e42588490ffa20643dc902a80130034018800504963f140888ed7009e043c78381090016094480f8685006e08ac937925306c206b40dd84ed1e6e12544a5894f119a22b40af800900d5017e0068031000a092c7e281111dae013c0878f070212002c128901f0d0a09347f280370d4a087c8159253103213b49e886d68097017c035400b801600347ff400b80620034002824d04960944426884b0bf6106430084870d4e22c48ba823d0482090c36590271fca407c7e2902f0ec600bc406859f0dae26641e9808d0016043c76b8f070a0a047c050804b02a2443a02bccb9195a1c3c625404d9032459c36b4031801a000474a400d800a09341258251000200c474e8e8d1d121ac4026800d1d32208402b899121fe019c74888b10d963ab42c6910280cf00140008031001a3a6402682511d3a093474688210be6180424684e100ce1a94754857d0ab2210471a4067800200c40028251001a093424684e1009a092c1028e8d1d3a3a644108e89109a212c205841308fa11bc58c8e0f14c219f202bd2731aba1b5c33f808f1d210036026800504a200040188e9d0d62092c744802f1d221a149bb8031000200141288e9d049a3a3440e8205109621340068001000a00c41288e9d009a00bc74880571cfa1a14033806d0cfa00ac9ad8069079239d2036c23d04821b24752936d009639d2033c5890959015e026800504a200040188e9d00da4d6a006c00504a200040188e9d005e3a4402686b104963a241268e8d0cc21a84352822504463aa435a8819132648440c18e7901721ac4036800d024239f2017c005049a092c2058419099a00ba026c00504a200040188e9d049a092c2058419096e12ec25f8e911d3200be01792a080630014126824b04a20004205841900ae00c425b84c11ac64a84819802f8ae215cc1c8802e806300141288057049a3fac031804d11621b2c827806712b622b404580311dba049c81980830aae06ba033c04d11621aac970404d809a0014125825100ae3f341268feb00c6401c01b808b114622a487f862300ce4b8c823406780c6212c36484b10b4e1aec2c4904f26aa1fea026c00504a2015c03187fd00ce1aac35d88b1209e401c02680370b124c7c04540678ffa0014128824d00ae3fac03180670d4a1a9c8259007100600dc03d40678ffa0014128824d00ae3fac0318067200e00dc03b904b100601ee827804d0b12159203bc037000a0944426884b10921ee43e1821b0aae022c45292111166124c82184ed0e75019e3fe800504a209347f5884b109222c43658655209d015e002824b109a212c35884c300ae121c35388b122ea1b2c0338221272201dc410880d207e12cc8344077909a21242cd86d70eb601dc0ed808720a501de4268849010e3f42033c00500ae22c4365884d10961a9c243917509861ac4031824d04963ef47f98ffb0ec602f49c3405780ae0014125806700ee3f6426180630eda1bda03bc685006e018c42588490d4a01ac94188a50ffa48443e185570159019e02b9013000a092c7e084c30d62018c258895b12b222b44cc808b00164cfc0198ed320163ccc1c5813a80af130c3588063253e4d22026c84b0d961fc2002c001000a01340338e8500ae3e7c2648fa302623e9c04c8fb500f6264c908807680f71a149a3407780ce01340008e8500ae3e7c264800504be3e5c7d181311f4e02647da80ad0aae26641e9803703063c9c029838502e605d40a38f4d00be06ec04481111d81015e0338fa300ce0014026825f1f2e000474280771f4e130c45886ab083a104c02b803100663b04793850501463ed434189c3132243fc5ed92df0aaa16247dc8f4d0d8e0f0417c804b197d) (ReplayFast.packedGroup 6 0x2f45cb83f3139a10dc21a808b045609f2111cb3b10ce2cf2110c68500864f8210cc871172d042e00082c0817302e4328810b146902362448487091615a42b3808c842f12dc0458005800a358a10ac42f06c5080e31a8637153502e6527805f017228d2100c3eb2435060e21a818283f72f2431d41db830232c20e7c965130906fe25b85d9001906be22281410e521cac447419791c2192a0c1c3ef08f9058e309860f14cd046622c8118824f224c23e407786860dfc8cf8729088e18bc0f6812703921ba40f18bc10cde058c4f3847d08be01dc376839a80ef01dc318802b0032060c00685750b0e17940ba418393d22aac5988a85095e2b320b1c37f088e18bc0f681270392199c33c8987001a14a450f415f8fa600fa0a8c727233d050e24790cc828311143948856827b111483d41398c7625bc2b041378c4e04c639491ce824f00640138bc103a60342088c447039102b61f193b6813318ac4a6408f8f6a11041c8408d8c4e1612042c6270afd01de42481a50c5e47aa037c35307c601ae22f83ca80c703640e74061864a480202fc527001a287a02dc7cb108100360108019096e4f2c006404d946a16ec5214035804200649e5400d809a121c02f807b010a1d6c3bc877f0eea0444006812704a200d425e806322de46dc8dc86bf011d00d63ad91712382470c03082d30d720232006c48700be01ec042877f02221bac3ba87790eb6013404c84b7006a016c12d80ad08de04c403784bd0d2647048e18219053a1bd4478800d1236213c190806b0242003a037c48700be01ec02d825b015a04c4042877f022211bc01a87750ef21d6c0268099236e46e4346829d0dea086447888f31342246c31187130642213c084807701ce0f8202dc05f006a121c03d80850efe04443ba8779009a016c25e806322de46dc03791b880b7121c8d591712382470c030829d00b61452098c361090e017c03d80850efe044437587750ef21d6c0268099096e0f54237836d06d604c425e806b2382470c42786f5001904c63338679090e46ec89791b70f9215e43e2829d239e484c2228aa8824f013402f84871a6a458a088c04d00be121c8c484bd231d0216042810b949e02e64388a3c815b013402f8487234e12f48d24085813228d2026c05f090e01ec25b86670cde01343788099146a16dc05d8a3d14520d44085404d80be131c260848700f61de43bf8775235e461c8d8804d1a72121c12d826722da457c030803500df1a3414e88990a2901360268099103e01bc08f8b7680df121c02f86eb00f50136243805f098201ec3bc8099009a34e440f86eb00dd013602f84c1098e121c03d877523621dfc8c387790eb60264245804d015a20ac41881110b3e17b442a404d890e130426391af0dea199c33c806f04b6099c409916d22be46cc030829d009a23ec28a407b97a6130426584c72359017e03d8099024e04c402f80b90ef201bc2dd8a3480df2ddc2db8b5d0c4e473c5948875172d017e093884f090e01ec3ad86670032009c84e90a9010a1de43bf8775233e42dc84890b90d6e1bd409b909908de003484182512486422445782d300de017c18f899d021226a4067906c801b1a2c021829d0ca6003209bc6f5090e427434590a904b6099c844908300be0a744ce8712826301ec09886eb010904c603d86eb0173121c05c8129897212fc84f40ad8f6602b2093c09901ba2dfc04c80dd024e2ddc5bd848700f604c409484b9097e427c3bc87752142428c428885f214a208c8534131813203740938b7716f601ec04287790eea2f2c85c882310be42f2094c4872136131485587790eea42b4857885110be42c441190b2824f026406e8b7b10c62dfa06ec0dd14910486073811f9726219c5cb40e790f221b45ce40dd90ce293a05eca491102286a042c48717ad01ee04c80b501ce121c5ef90b500f6199c33784b70de220c484c808501321ecc3da811f0242037424780bc8243199c015801902c208ac841817520f20dac57a887115f9047e03d86670cde12dc073848717be42d437887b50f6620c484c8085013200ac00c8b5715e2123c5a181610456420c1b5817520f1039e03d8085013212dc33786670972131485586f11046047c3d980e70221047e04c80b5816a28f4085c87110fa2e7205ac6750cde199c33c873d135a2dea056c48709160a8a03dc099010a01ec08580b50a4a02b205ac121171a21d443380b5023e2e1a090c88910e221f405a8b9d023f10ec089c62b10b1042e06e848f168602f65a3887116a101ee33380bd090e026433a848b00f615f431387331796042a05ec667010a12e485880990cea121c24580bd00f615f43138733215a2144085cb8716f621c45ce40bd810a156404c80dc810b02642438143096e19bc3338e8f2136427425f909f0de202f41f99095010a423412b82630682421469b854500de1afc085807b0222162432184b523d6254c28385092442428410b906a822326345b285af16ad042e25b848721361afc03786670cde12fc84f86f1104602b485385b30f06464a042c0bd0cce19bc25b8487213a426c25f909f0de202640428823214e16340738b65131a2d9c1a8887d16d9039e24587c6810b121c84e8099010a16dc51a40858132021406ecb5716b221c45b14085817a12dc333866f090e427484d84bf213e1bc404c86750056)) (q (ReplayFast.packedGroup 6 0xbbc0c8832108c647cc424831b0672022c18f8a4b148a0e8417980768673212419c8320863721241908029002e05bc18d833995f62be40f5886715dd0c6e1038f2707423d1c424831b01150bce41182f28643283c1eb8a1685df00a400b82e502de0ab4103820904160bbc1908421141e00a400b816f040e08141eb8a1706a6447488d83a106da448419c911e86a70f5c50b8207040a0e7c1d1912322520db48938339904611d45ee43219e4e0e7c78f431f840e0824105820507ae0dac50b8f6f08c61082177c2e5040e0814177839f074627fc507815b07ae0dbc1b58a25142e455c8ac83510637208c5258a4505e72f74432834314710bbe1728207040a0bbc89a836b141d0bbe10282ef07ae0dbc1b589ff142e44e489d815b104628945ee83510686292c522886514710bbe1728a0e855b005c01481a505ca05bc1778a0f0052007c0d382ad032217f43018207040a0bcc7cc8f751ea63cb41d583711ff23fd44128a050302168451542f3840e0814179836b1e920e7c7b642f39e4a0e7c78e42ef94260ab620881a7040e007c014820b05590b9600b8029041608141c7838d0f7605c2169c1a51092111c8f942bb95762a843ce8abe856b28fc507879d14890ac643a886916f10ab61e585e107990a8e51c870714890a6e14b8b2b10f22c9214bc881110e2e3a138c3d7074d09a617e81b105ed04a6094909a837f0bf468e81be819f006c00880ce84c706041ec87d508aa4782130c5b119e9097e31b884684b702bc53d82aa84af18bc8cf837f049613f2128c63f20f904e630b815b0271093e15882bb0841092e22280e9087e484c39080b8848f1b1c90986f9017508be31f92aa844b18dc4d5864a80a3014430384ab0d462172002c0050749088e0028ad4844300141724217800a1ea20c3c005030d062e002818a8407001427240fd800a03f20dfc0050ed506c60028498835f001438e4179800a134a0b3c0050a31058e0029364824f00149bd4121800a4be208fc00525d1039e0028166817f001405f40dd800a465a05ec00509f102ee00283bc8173001433e402d800a00b2046c435024d01de03b8ffa811700040458f771f1e0dbc791408ba22a0db41b88f2e809b00040268f731d920a847e8407780023e4c1b58f4680db0dc475b404d800201b40268f8880db0a7414d8ee080bf000420e840b057e4bb4085404d853e3af2020c54d0b8615f201bc1c90afe160402886a309fe129a002c22f00be28d400280bd023e02ec0ff8447045e22bc123403588d2251a015c7ed0401001600280b8804f0f8c925402188c20c948fb4019a3a245ec16991a0800b001419f84370cde008400c8027073a00ac91883f30dd600dc010866f000a10dc013833f073a00ac91883f30dd6150401a827a806f241413d402b800a10dc4e6402780be28d40908005067e017c00c80770e522f045e381af0a6210dc1468387013d00361a1890e800b0034501800d00be037405c822f087608d402f80b90056017c51a800d045e037405c8bc102c6001401b80270c96260c46b92b9141500de51a86310c6a18dc3198203044a01b40d3808d037d00ae51a804d006e06c2013c21713e90036006862f00be01dc0208439146a19d4333802b0032484c39b850b039205d42f2808a801b02e429180b90a52010405c80270cea199c39d81ed03c6017c51a843901ce00842448223001a174c321851d020e05e400489e68083010406ec05f01ba28d2020c0410c52017c33a866700ee1cdc8e7404180be28d4291804106a2022a020c5230c5219d43338735008108661a183f322f1085e43689fc836314a459c412d8876271a05ac1a1108a11740d840a191161082045c08b04322e0a045c88310da2e32021c4612411010602f91cf016900de4368a4e800b0014424805f016900162948005001a212402f822314690016424805f0496001412880b4800b093c42486750cce00142918734800b001412784ed049617cc24484870a22048c045821709da00040738487006e403c7e08f7b200e1d7414e8ab90a6a2aaa01bc00101ce010401b90271efe1d74356822080831a2c00090471f0a3f343af83b3053a028201bc68b0002039c01086b1006e3dcc7ea80430eba4f8201bc68b0ed208849f08001006e010474085991e45022e00080e7090e3f4481190531f12402c82187630d6e010c34984bb27c10016127884900be001429a80b4800b092c096808b090e212402f8a35000a088a127c05f049e0d0c02f824f01ce19d442486670e76092c3c08251883a102c2fd841300be039c26c877f08fa04ac41a85d7121e096c5f782f92211093e42480b4849717ec073874c8217107408540e781ce28d402fc65100bd091e0158019004e111c31785e503a609bc0ba8956846b0d0c1f9809e846718bc3d9823182ea0722056c435015908962948b3c81cf02e407380bd0ee6467c2988064823f047c597886d1651047e43a8887172d039e05c87770ee619240738077087614c404f91cf0c4e2f1c1f983ed111d039e05c85290172039c08f822307e6089429880b90eee1dd43378021090e022c4fc8753009609ec5729231060e243c21b8ac0844b02e43bb80e7023e0fcc11187750cde00842438867045e022c11289fd009609ec5749231060e243c21b8ac6845f14c405c42258cce0064427886710f2) (q (ReplayFast.packedGroup 6 0x2b74570870702bd006610380190fa62aec1848b8082ef0e64026406d809a213c01f800708be118c036806b020e05dc5be887d171105de03586770ce219a433d886710ca1cf2036c6710cd219ec3f987c500da4682083c3f305dd01b61039169003e00a41d58191228501360038463140a292c003806d009a041c099c3f306e1041e014800708be007c231819108c2009408386710cf61fcc509820713b203840998307141104ce87d9107075643ca026c007009a01b62308a0c809b001c22f8a1300da001c2248a0f148a28241a88a2503da0132036c1f3147e21b4518403f80da29145258867007e01ac51840d591ba25e2036c797007e0dfc00b8025000e100c42c862b01aa00a41a8817708c2117c2318449141201b457d8b1515322b9c5a78a7716c210a41a581a1050225e405b815b11aa3ad4496406d8052005c0bb8a0f108a10a40368a8715122a0453e8a5112f20d2c1408bf480db10a442281a100da29a45698b05167e0a04448406d834210a4422820500da2b245818a5d050225e405b815b11aa0da4863406d834210a442282050696013452b8acf0c76056c05b88d5218e0a64864404d869606842148845050224b446a863b13fd00fe3cb803f005e01345618abb10da2aca026c03f000e117c23084630892013457b8b9515222c345708429108a06841a5828107f224b447188d50c1627cc0f68a71076a0b845a48bc1170101363cb802f0806013442c862710da2bec3cf8b60809b1e5c577879f0bb62d5201fc797000e118422f846308920aec1cf803f151a01b45cc8b8f15f22a545888ae3108a0d2c0d083f9124a21b41318353009a2daa036c03f08be1184231806d0f3a0e52036c2a303420ad4421839f0cf619c43f987970892081c00f802915ee2e54570834b07f2238c1d08353009a066c5b481810fbe106c89f82d122890136312841308221534020863f026500fe33d845f0ce21fcc036838107221c1c01f804d10ca2e521c8cb9910d62e3a15acb0d0f3a2baa151ca910f3a29fa036c06d0a5a0d4a036c3a100d901363ce8afb0fa62baa003c04d056a0e94003429d90c62df2003c007056a0134424808b97322e3c4368b7880db2e644368b8e809b0a741518007056a005c012808b03e607c4066804d0e020e4403689fb10c627ca036c06d15ee0e564318afa80db08141ca80af086601b475e439594e2218c53b43919092291214ec00710920a7415ac3f3000e102c23e42a3800e102c40342a187da2f7214ecabf1576218c5614069957e2acc43e8ab6800f005c104801f04160094034843b05a6108400180070e0216fc06a4069853a01a4104801f041611dc150429d941201a414e8209003e082c150c421034a0e44003429d887210d4034839507220a745ee86eb05450a7e588870716110a76334867b040a1f1415a829f05420a741d190d285431c0410283a31a2d0a7e10282a1053e456c1d1c851102a2e3a15ac2b505420a7c8ae4391802e009409780cc856b435414e90e280d30e441ca8669040e082433d820b040a108423e83f304ee0fb403482b5040a3f5c7c6829d14110e7e1cf8b8f15f21e7c5af439f87462bb43cd8af6872b000c8f98395073d0e8e3ce87a116b50e7e21a8477073e29141d183a5874228c21d1c1f313b10e8643c886717290e7e5228bdd0dd60e660358a31072f21f451c4395800647cc1c880170212007c23b838b17b90e4623b89c08717137404d43858412082c21b8be1177e10821c0caf317021e745c2435396ea2bbc3ce8b788673118c21d91f2855b19dc3348209040a0e5439982c6807710dc00b8209040a009419f803b17c108be19c83851731064e5398a6d10ca29da092cb2b16422194596406b80d604940b7c87f0a5a28e2092c125148901ae03583f3142d01ae03583810117005c01481f102dd01ae1a98371070207ac0f88a0f024a19a400f80290cf611e423a82ad23e6022c3e5822f032601ac03b8a12870304941c08a44870b21cc5c243818286285a1bdc7df07610dc61038017003e081445a8bdc80d7081c105806a86df148458d422f8b9218fc00f802920fa3554117436d813609da1b1c34b12450d4e0f98125148a285c2a1833990fe28e20a1c869149504963288125252e111c3108017005205d40f781f10392050c50b831f947221cc5254143802e009487688af01a104965078017005205bc09289ff144a049429782f302b6276433480170a42149c2558a21143a02c40a1431b94a602cc5314125863619a400b87b3024a160c29e84a686370d943d985030b050bce00b8025019a05841ca42ef8dd62f72092c6770cd209bc1b284450e6d01de1728a0f055a049450b807723e621245258869148901de5258125142e27fc1a5807705de28342348869148a09bc51286470f2e44640fc42ef824a0b2c2358125142e112c4ff842b00ee21a4522826f05de28944ec830b07fd0bbe0928a1710ea07a4518412593fe10ac1a580770052005c172816f040e007c177844908c611840c88a0d14960bcc18d8a4506a228940ad912506822704895812505a243ba18dc86703e628c2179ca050c7a283410389d9132a02d442380e111d243f487a89d505b20eac43042ef855a47cc4248a451496005c4ff802510ca11f451c833f068a033450489d9015e3b3a03bc029002e0b940b782ad003e) (ReplayFast.packedGroup 6 0x8241058205003200f4097817708e609ca045c025009a07b40f88019803200f6083808a8033009400c803f13da00f44f940cd804a0134068803f063e0332068c17102de285a003c025041208149888006819b034459040c5818a0ad409240c58cee19c4334867b02222c745be88730e79009609f802480d302dc40283b4804b01a40128333037a14b401c4069837a04941958025804a01a40de8124804b0cdc01240698676009201cc19b07f500960de8369028600940f8834301d60e5c5cc8871170900960de814308f611e4172847506d219dc3388017004a033414e81930eb200e48f98069157e2e645c280af0e863b92034c29d06d20a6c1cb80ea807306f43348677053a1cd400b8025019a0da4338867b034e00e4062836f053601a4075870710ce2e2214ec3430285041e08383a105390a6e0a1847b08f20da40f5829b06e22aec17786bd14e10dc64318a4a85cb2b8c573886710c62b5c1728ae086df2b8c55f8a73152a02bc0708eb0828706f41a38143033614b45bc4143868e0da40de8303033634cc1b88143154e2cb4140836f03ca297c29f88db0a7224241198b1a86df0a04541860b11c6241c119836e86e32b2c4348ae686d306f44fb8369068e2784440852d13d90da60de89f708f611e44fd886710c627b44f982e583e20a6e172806a837b00644ec4171853605c458e419b837a066c59641cd843e3002081c54d0b8e190c00540ff8476040c17d40f981fe03e4016818703990126375832f04f6012413a4353870e04ea19cc61702b61582190c6270f660d94391871b10b220dc20286db0a9e02e218dc32923e10b6e2238cfa85a7131c16d42c790ea219c654424f8002093a099c45502650aee20683c281ef119407b42b1886e2f92013c45f004d010630f80408217102c08542a3885e0dca0dcc42f03710a8642487be852f11941dc40058406001207bc32d01ed098e0d2837c846710c4286422f88be1fe2109c343138d07062a685c50fcd06ce4248212807f111401f417790922952092c22f024903c61f8806a81a32cb44358b2480db1e5c138403f8e522f8200cc06d0212212400c8445007e47cc0788337070900fe00c844500da081401f82a308e611d45f682b101d602ac0688a3910e20c3c14f8a9881a31184573887115b900fe00c844500da0424104820502ee1ca4163919f05e500660848017004a006406880cd0382142c2df401980da006401f852302ef0444075403f80da042415182b108ea0b4c0fb403d910621b45c44019909219dc3348177003210ec23a91f30bea48dc8e74019803201b44b34019807e05dc33b8207040a06cc169844700ee119c01e827906fe0e2400c83f4836701b44a4411184662cb44388b20807b00f48cf403f82ee01b403f826b0222054c15d8a31060601b4084860f04c6046c45f88c111ae24fc0d9803f03fe0a84529403f80da042431782d3089211d40fe84670636285c16b8297129a00fa131c26301660b4c23a831b954e21d456142bb82ee01b45a0831b04c60b4c23a82ba863701b45a0817700fe0c0c33b866906421cdc5a2811b117e235c18d88830c5e111c5a4885d178a0062190c06d16820d0c15dcb1b10ea2d3a088c17704d601fc181811100ee098c08d826300da22fc46b831b05762bbc55082ab14b50c6e5a08a63155e184c0db42bb917e235c036814914a6252453582a188760a8c0218a5114ae057e31b84ae829310ac0a441118416081498d406d80da0444876919f056a1df40af4111854201b40f88a1680db01b415a82bb164a14b40888b20857714b408482f305620c6c15a86710cd2005c00f82bb0a661bc404d8aa2863711ec158426384c60c6a177cb9515c2182c548406d856a01b2150c2b505410b8645c8426857719dc3348383066e1cda15ac8fd00d50ac6104820508760afc00342a3834e212419c42a1854221bc4398b8085432e244428b94853f097c07085d08533082c102843d07190a5e51f83db1425098e05780b1155d05be0b78a448273152409c4261860a11c2099c18104c10136099806d000e285c02683f100d628c443a8a4a82ef001c0bb8a168337219c5954177821201340af800707e201ac0ff8017004a05dc0cd84470c5e072406888af01d608ce4448875171106f64408875173105de084804d02be001c1f8806b03fe06f491f81770032066a0bbc04d02be0fc4035817703370ac45be8881173105de084804d02be001c1f8806b17f505c614b8b7510f62de20afc06d0267001c50b406d80da28fa088c86b1659013602689c117ba137450e40778c5e0442026c04d138101b64378a4a809b005c00f84b7279500fe1908a128033005c0148232800f001c201845f003200fc02683ef026607b403b404d949600641f68019002e007c15089c1009a01b4376809b03e6041c436886316f1041e5c783a116e901b600c866913820a8433884dd0de101364e0801905420814003840304160e341c78017003e00a43e0817103da0e2a01fc00708be284a00cc04d109e001c230845f0cee19c43348019154a2c54564803f020e1d64584829f0e6a467201fc00708be006458a804d10c62c3200cca4b009a00640838863147d0066036804d109e00fc003846108be19dc33886690cf61d640bb87f30f8a00645618ae706122e2200cc6770cd2213c39a8019153a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba414fc43b139a0e32009c24b06e210ec00981f1139a007666b801b8036336a009c37306e2004c05581f1003a2eca061c47307da502200eccd7186e0a7c6334013849601dc1b8838706fe07c400e843b0026279c1c4833308c218bc09891cf06e60694424890f0186108413f8cd704960dc421d8333121e1c045e08bb305ce006c0d08dd91cb236046f98e45069610a4422845d01661402173cd3d10da34ea00ec24b06e20e1c21d801308c2084a00dc86d19bd004600e801102e9004e1b881f119ae092c1b8843b070e01dc1c5890f03e20dfc31781310dd20e341b991cf05ce1fd4061871b178206944248bb305e61de4176847308420a540528013003614a40d1809b02190e3621d890f06a20fcc375821912fa20fc26d85d287170dc41a1838786e22ecc0f880eb070b33644388cde87030e0472a88711cb10e06441886d1cad0df619b812c86e7078c1b8c3730a5a0dc21bac44504dd0dce66c8ca110e6337a0c3c729028210fc3d3818686e3335c1b7cca110ea337a0e7c60f0b6e123c32581cf09e90da6063801884231c0c10882a486ab041413443218e5e1c8400f42a18542222443a8e56863f095c16942fd8676272a179cdbd1b0234ec0af8e448497092c66e42ef8dd620e2172c84b2499020e041889685a7020c4ae42b58106262a156c0830cbd095e04188948497092c296825719bd0aa605881be840f10dc10340af8ca202ba119c307050208ca08ac6d90b820452114c5d10db1089e1f5878e837f038408b88bd117e47744b0905d108d0596194828b088611a40d382290d2a089c04582fd037e059441683550c0225d2150ce1b10e23862105c32504150a7666e886719bd0a6e19f81828497092c66f42998ea6008212bc86519b1023610d91ed03760232125ccd710ce3372123c77d233d08de317813080d31c0403440a38f2e1c041ba80a3248d088621d81ab0f6a1c041c7820d0551082e1f78afe840f0cfc1ce408381060884526886d1481039e21d80e68107020c1108a4d10ce291a041c20711be293404182210c26067c2428483108a18d42f54207846e0d445138a4d044221c451d80830442184c24184850c6a067c422893312be18ec11b847f1782288c27887010356284208fc3650b8e047c391871b040b1fa43f2801e818b0a4406241b38e5e2172051c0ab02a601da041c083014628ca0b3c645009a077a051ca01048e028c0d98a4d148e111c3178167140e078c1054167944e18341258635108a16ac0d0845d040a059c0bd88e30db2190c06c85a1040e17da125c24b144d081e08885a4836706cc0519297148d06ce0518a4d036621b45c841b3848e095c52682990c6a211423f8485090606cc5a5860f10ea467c593870103c613c4549820712bd0a664368a4c84af29042da8a2c849716b45164247949a08844338246841318a42a68208848f29341108a01046e291c0f1824704962a2c1a8886d1525092e31a847f090a18341bf87970abe25ac4c1864a848f091c5e088711475091e51181a10c6a211424284830c1e24cc4c0864a846f2934110820b90ea28620b6c54d0c52082c3e08ab502da15dc976858484471fbc0144221810628ca10bc0770c5e24e416d420b8c5e15343e0816d041317142c04207834224ca051c86714990156223862f00a201dc02a80a309561a7c16d4203906621620ced307262e01da041c217143207c404181f313b5020e11081eb040e13b41048203033a29e40418b9a833b13b4101847f090a120c4228a01033e02c4279895f12d224cc46f863d033a2a5a104c3830e0208244228223041614b453742238c7a14b4547420988fe120c53c8b8b0c3643b42788d611589081e526820907061c045008845033e081c31e8a06841313b423f84850906080c1118a7517362a5c0cf80b1108a18f4104422390ca29e4041c47f0906020a101c20314ea186c5a642218a42288a10bc2170a5a28ea10bc8731499082e0cf8206841323242794207890a120c30d80b1126908160d08485090617ac47581d08407187430c8a64837b1f5422a8181046d06be322907c815f0c54057861b0e120ed48eb90eb11b623044b2811b09ea017416990e683370cec10f86e504f9064e2ad81931102221c43a8e688327156c0c98e2b10da38ba0c9c86710f238b20c5c0b1108e038418785d0830f0ca4045889a82f30cec0b8c21b12f905be21b821282cf120c242893082c702fc07f414390621b0c1e083ac827f0c8c0e241278c36475a092c3ef06a205ca090c6f91a8103e634e86fb003d001e00380f8823f001c1904111800e091a083c007049503f60038256800b001c00240f1800e088a073c0070441034600382a0819b001c10b40c5800e061a05fc007031502f600382028177001c07e40b9800e06ba045c00702f101ae0038166809b001c0b1403f800e049a01ec007024100ee003811e8073001c073402d800e02fa014c0070179009600380ba803f001c05c4019800e00b200bd2dd10b1001e012804d0cee19a410382090052082c1028019000e0ad403580f1083e1d248ec829923da1eec3bd8732800f001c00c8025009a00e4012803f0189001e00c8025040e005c00f8205000e0fcc13a82730dde4c1200cc025009a0334003843717c2022c00c81f305e600ec28582ac80330094026843717c21c040018007040e) (ReplayFast.packedGroup 6 0xe642cf40478c9215140008005019e002c21b801d0326243c04f8643012a01d408580470676013c8e589b106be06440e085a907320bb2023c045051900160008193001619240238773086e0b14161840f043a0012026ccef10ce485a023c6490326002c21b8001013e011c3608267057e0a3c3ac4047801610dc0c9890f0c92000404f86430a8a011c0fb847303be01340c6821d0675011e21b8265012e0afc2078005809a07da000c0470e9e002c11b80750362031c00086ed0dca129c0e1800485fb18443078e4b10da39320e1c1e306fa190c0e181bb0aa20bf43c4858504c50bf61c5859e8003002c0c981e3008e08dc03a837d012a0bf40008513028a098a17ec00b0326011c03a81b1086e243c3a7809507360fb43b980c7086e243c3a782370c86042c16085290a26103c0a281c30cca129430486a905f906c60058193008e025403a877303610e2e2d582578136095a131c90b0352095e1fc83e0836310dc11b864902160b1416185290a26103c0a2847d0bb2099408681a9872e037e4338394808f011c36087590df2105a023d1cb24c6002c0c9809500ea192402382ed0c8621248cf862f057a06c40d48276808f10dc48791cb24c6078c32182570a26011c1bf919f059206c434b87c8808f472c4d892630c8600c41dc838b0216086c0a280df008d095e8e58437121e26c493181e30ade095c1bf807704c6086c3e48575008d098e03b837f057e09d42078263130e011a12bd263086e00c41dc82c504ca2f3206fc5ab12160fe420188791106371a06dc0df01b6095a0d4c5450a26024c0d48368883301d41fac3f5110621b46764417a33e0bb2023c5a50b3e49ec2a680468817100c441887919d5100e677887d19d10186192828b086e018204ac003012a0ffe38088ba8593212431382c887f7183c3068e3e87eb33c44388ce8810b1534042404da75e06240b384eb00990ece679887919e109ce9af817f04f61b0c1394179875a49b436e817881bb19140c480dd07650f260f183c900ed0ece2f483db0b3d09ce13d83b304e50cee13b8d5b24610a36132828c832349ec067819080c3018419d82c0874f10dc1f98337013d05c664c8c87074e335203ac00b086e064c1fa864900ea027a02dc6ef107e05c441f884100b61a944be41919206064203cc07900e209ea1b9c21d04e90d7e21b8463275e06241af83728773232c1614075801601d40ec89e500ea05840e9821e83270cdc005409b8c22183c663407580160bb419f852900ea0fbc14d840f011901d6176852300160cfc0f1843707ea279c23e840f082601d401bc1a50a9a171c3148103059213a401b80cd037615f447b82be80eb148c48586eb07720ffc04d807503260fea1ffc6eb03360fee02d85ab07c20e341fcc637032e097a02dd31500b50fd61f9800a87c7325c4338c9887c331c44338c6e82eb32ec4338cb88197172c1f989e511561bbc4be86a5040902762738643019618b40d2843707e611f42078413074602740d4817482430f7c16281210e650f7e16286a1057d0f6e300879308410bf62a887930f2a007a0c9c6e505f9002e0c9800b0e52467c032419387b619240c943db80160b6c1ed41fb8c2616dc0fd43db87b60f761638caa87b7002c16d83d391020f2e43a8cf2878f0f2c1e3400b801605841e3800b02c20f2e444837590ea2204733400b87960f141e5800b06ea0f1a1e5c887111221d4732888110ea222400583751ccd002e06b83c50016035c3248bfd078d0f26008922a878f0f1c43388711c4d0f1e714887d1c5d002e0ab80d700ca002c1e2c3c510da21c471243c59c52220c716400ba676002a1e1c7870a89002e324800b0b961512005ce2910fa38bc3178107043e002c1de40d790ea2224676408f8f6a023c68f80d687830c840d543bf8e9e0012078c62b01e10e6622285ef0aa221641cc921287671a6c378433b809e466a178c72906c90b6e394843f02821e9c00280bd0db60cec3c041a98352244a0d9c4450f6206ca03ec07d176108c6390866305b50826185831718d5076631787e9020d066699e926b0411016626d84cd00b102a622d8d28809b063402680dd0151030664c83d7190d011e2f785530461002e0eb80c1018e07640c4818f0c8a110c0d2852903320d7c3ca83bf008e07241d985ef0be6002c1784047a492011c27043bf8dbe1b9c00f43bd8fd216921dcc33b074503060c6818901ba03021d9c645088614744eb84eb0392031c02640c18312110c0268175018207242f880a88763011c03b43ab84861b321d2c1750032030403b43a388860f121d0c5f70fcd087e324854482c70a2c19182bf043e058a1cfc5510f8d0da6060836887331cbc3e4431b8e520c6a1cbccf10b7233521c8c60d07210d661ac8176872b21b4677432985160ca415f43918c1e390a1c6cc4110ce30fa1c5c38b1a92220c6a3438b90fa21e46a24389870e302c43c8c0c870f219c4368c0886fb0df46a588791a990df6433886d1a910dce06e842085e70bcc606887d180d0bce433887118090bb61738ced10fa33ca173c86710e233aa09dc01b04960dc43248013027607da14fc0bd122d04ee231837c803b0cdc1f6809e80270dc400981f10039004e1c3824b00260c0c1b885e50c5e473c0f882e700ee04ec14f42e7870e092c009830306e20dfc317813103e2)) (q (ReplayFast.packedGroup 6 0x192404980530c6a219c05483071b4a016c6d581ff252e467c6d387010a52073c6d140a980120224624409381120334655884510ce02a43248ca92752024a066c0091891024e64e8c8918be306430780b3050217948cf8c750e02024a044c0890173221c43a8cf0813b091c0ff4097910e3642044c00910ea220467986491992316c0598d2118e207fc2f2919f01821c0418e407981ae0f1400480d700f219241e3808d0c1e02244228871015235b46d48de501660a040ff919f06fe1c043da8dcf01270d2c214817c811321240048347012a190c7148dad1ae208540af8d0f1a62467c1bf84470c5e019c3da87a701fa03e437e86f90e620224304408d9c2a21c470b408983ba0f6a03cc0791b520c546a84079861e0c1c6b6405b9aa202cc6d240539a0e36b2027c22b00a6013c03b4045808a0ec200cc275272609ea004c05b00160024324872503ee08dc00c803680b70024005843700322734011402580060ffc204400980b6002c0048025026e00641c4405b8012002c19f8649004a017c02d81f680bf14a408186430b8e15340d2862902d6148c00e80cd0afa160402f92fd09521a642b585130f01016e00580090032009409b8389067e10dc23189c6804b016c0124075977a21b45dc405b801601663248004804b192401281f7003200240058237006f2eec4338bbc804b002c004833f086e243c00c8649001200941c481410a5217641cc86450b2e167a012c00b086e002419f839d08c611f41ea81e300320b6c0128867177500966068bf717fe2fcc1b18bce8013002c00c864900120e9c011c023110621c46054023980e21b460140098c8600240058437066e243c32481a503c61c6401180250a9a18a40e0801d0f5609cc05c919f06fe039c2d4872f0f5a1b0c83e817f130e09dc1a981c8804b008c004800b086e0cdc48781e30e321924002864300320bcc1cc82310c5e0dfc2d492d70049008e004800b086e0cdc48781e30e32192400283f3013a11f420784130046070401b402380160fcc004833703c6008c2b68649000a02e431783a5020e1b8403c4009801610dc19b86490012027c23986490016024c0028009066e10dc04f864300b6243c0fb831903be063402c854d0b8a167c12489a30e62275c302807501ba087404b827680b30024005864903ee190c0ef8189066e10dc18c8093000a027c02d890f003205cc17988490732022439889d709d6484c42c8167018608742cb82b300b21f1a044c64303be06240c68337086e472c1af83e7043a025c3ca8d5b0eb10026324800b000a024c321805b086e0cdc48781a503c6022423e840f011a15342e286290b3e00740688111019e1344004933c81a3153432185c50b3e18a428f819903760482044c00b08e6024c005833703c6069432480050c8610dc487808d0a9a171431481c10b3e00740a580b9233e04440bb824f01120acc00481c881730064179408d80160cdc0d28649000a024c02d8437121e00641798849073208c41bf92d7075a1d6404680d080b7024c0058437066e243c32483f313ca032c23e884d082213a41d385cb03b2051402d401d909a346a002c337086e001400e4093843e00640b082f2811b190c26d8d02810b1fa43664075899e050c2be4047976e21c45de4019801610dc00082b108c2192420c801903ee0a6412a828b049a08ec1948c0106d20d7405c401980021c9420c400180ea00040b0804c8013024c26d922b0fcd0006324800903ee011c0058437000200161f68bcd011900060028529000a002c21b8047121e192400481f700ea000438c864303820bb41bf83990b2e16a2000c005001610dc023890f0c9200240fb8095000201d439885ff0c0a13ac274840b06fe0344049809709a2136c00c83a10f8e051c042859681a3467c397837f086e243c06784d90b8a1f242cb878d258e0f2415982bd084211cc13e40cfa33e190c21b83a10f8e0224124814b01a2093c371847304f5022632183a10f8e092406886e304ed00160058437008e243c324800903ee01d410f823706fa001438c864304ae16ac83e81a8800b0024005800100ea19240fb821f046e0df421b8047121e00141298088800b01d400580010c9200240fb821f046e0df421b8047121e190c28e808924f60014131408987160e82002c2fd02f600141fc8d250449001632185ab1a0600140cd8179094e34aa026c0df0765002600581e30c9210dc00e8047121e01340eb841908c611f4322800100ea14a400281310282245c09b85ef0012165c2d1404d8832002c03a804703c610dc2948649003a0224026863510da309c6688c8303f632da044c419001601d4023843708c611f409b8004809b10dc231847d047e0f540e5846d000a05043cb8171240d012e438886d19d1011e005833f083100c637c86c102a9000628d8000800b013443c886d19e500060188775001610dc0c9890f0002001406780310e9e48c400a8649013e02542948773260e0cec15788f7021610dc48780c302820f840ba804b008e02240c882d120ee12ec8394191a10e12ec8454089821e132425e9110808f011c0449070808f043c88684c3221500c63248193001610dc000809f00621b041338759051e1e92018c0050a2619242a28001019e002c21b801d0326243c321809500ea011c15e833b09b6472c01889b10592) (q (ReplayFast.packedGroup 6 0x5c621d89cc82db315c1da8c2682cf31541da8c24823b48cc109404387da010a04bc32f0ea23442038c071012e35c2038c87510da35ba01cc16710da21c46c4402986661184014814b0ea21b7413b82fb05f201c408e8291007201da0b5d2330739018e11c921b079a05ec03182ba829708f4073412b866a00fc3a8824502560bea09ac649078a1a1c44388891cc903be09a80f4805b20b41bc87010e5e000c2de8695005a03bc13441439092190c3c58609017a17da005d20d012500060008c630002002c090cc7110e231aa005c00118e2002c090814306a200043248635029600245d28c4318ca02cc0b5919f007e1c043f481cf13ca31820b5c43b0469052e31a800b0242050c01e8351000214a40f68c61182631740fd8c64828700041f0412180020076636886d18e10006000860d0c1e002c00e812106a232f2090c0010c1e04844368cc88243183c662401d813600060008cc9003a000400581210296050c0af8ced042a487a0b3cd8d11063642090c121003a000400581430296057c90f8143060e0a0421d8649035a029438091cf0c4e08d41da88d71306236c4b280b3072e192c2f184f30a5204220a5c001003a2ef20a1c00918b504860008cc9003a0024000800b02420e346798c5b177a1c3c2188281060e032c9024121803a00240008c5b02be2ef200ec01d0002332200ec00100160074090413f929a17b42f783ef0e960d4421d833d0782060c3f4840d011e16a2090c1e71881007600580fb027e14c4000801d0bca30ac2f2863703960d440a181210c95050e3a585ab19da050c10a87e90782316a00ec13f01f60004005801d0c6e0d4466a8c8703f614ac65d413f8a620fd207dc53105d9032e1da80b714f50216218870f10860ed405b88d511b610cc496890917e100760f68c2a800321c40008cc301f60004005801d010a00f409f80cb0296078c619414b8016000407d801d010a00f409f814b0502116c4228baf191a31e460e834b0852042a0a5c0091899032e0048c4d03422ebc6468c790196182a09fc00b003a021421d845f0425049e4338cc68217067c46e92b881f7000443885311985032e04488e2810b0004025c86d198900764338cc70003116c43888450016000400e800905ce021423181e300960d440968303176e333c62a8c25050233dc05280d90e0208fc0d58c9300b63202042c001003a00244388bb71876057c62a401d8a56002c00e808506a2000422d863510e2049c32181e703da333c65a8c3b184a089432581fb02f6260c64088d70e9625341da85ef18aa042c1e0408580020b9a00ec04b0003002c000801d010a002407d919f06fe179401f871b0e46013c36d834307e608bc13680cb027e15bc10c414790ce316207dc085001600740f18867001231645dd815f0719021600581ed003b00040058649003a10ec2988234807b1ed43a581ab07de00f437587e910710076000845b0c6a219c422800b003a079c00480850a5230a462c8cd302ea0ed42db8bc8810b079c00484630a9a171c9c580fb190a30a462c8bbb192e02140a440fb886a084a00ec867071a14c40048bbb02be3162000c00b0002078c000886d0016162400e823703da03ec5dc8c3d02be051c1fc40fba33e1c0411b884902da03ec2718bb90296057c62b414b9a4e34b41408307016610a427d401d90ce21b400e816b03da0e1a044c45b108a214a00ec1ed01bd0006436863510ce002c044800102ce309c6778c57076a057c46b8c3d1306007432585290201007621d884908c6069c2ef86270592007490984e308421c0427b89611306192c2d581af029617e20b5cd4902be363a0b3c0b3016233fa044c86d0a622ee200ec627059200740444155938a0d4456c414798ae16e462741458e0a1c2462c41438f6a0fbc41d413f807e1fa436d82190756067209dccbb0b6e3352093c6491a110486321898311ae26048ee8c4119aa30ac31b8459076a18ec0e88c5b190e05ec3a5894d078217bc085c7e90b51042665d848f19a9040e183830f1b1904065a98cb70b7232ba07ec311024d03ee0d281448003042400040f5888a0c6a06fc0090275035e145813e819b0c9457f409582120252054c5cd04a1029e01f80fc814b10bc12d40938c26192a044c0a7052902160cf80928017021443a8c710016021443a888119e621d4620887501722224676811f0722335404485b7011b14a465d408987f214c45de4085801619246558871194a014e29881fc8017002c1e983dd0017002c324887501120234029818f0fda07fc3c3919f06fe1a743d38545017a00f436d82410109014e0298bbc811b222443a853119d9022605c800b98be212432281a7001602240468447233e0dfc34e80a90e360334233818f047e03ec08080a501ae0b9407a80bd007a081436d80dd84821b32066c053175502a6046919f06fe1a74223862f001602244248645034e19241e28737129a13a437c86fd0e6218240eb81dd07b61fb41e1408d80ca022600581e10a62023406680a9042a329203cc0791955002e00580891955035e317854d007200742d48223042d035662183b51825034615380cfa416192a066cd0d10e2343a054cd6d10e235c2049c42b06962692044c8710a62329202dc42f033e0d2c06a40538112014c02d807990da329a02dc0891955014e04480790012) (ReplayFast.packedGroup 6 0x21cc031831318b5018e4398c5b03d2070c43988fd089e018c21284710e1221cc61580c1019609fc07b4063927a235c1da8c2a80ab064447e8621109206940f2929706fe467c3cb87a70e02019c07c81ef003221cc0e181c118b62ef4643844f0c2a02cc32085270c1204242a384f512c625a44b688a1121a158c16b805186d60a9200cc313062e2e8a008c019015e111431088490022330c6528c6b089a01cc47e81b322661ecc6409213020e1e5c66784230e021c84370861500a230940d281ef03ca2edc61d830b19da182c47191dd12c224ec23883d507ae19042938c93196a01ac120848f107e0f4427885c909c60532028c63b04e22364649896d00d60fac41f85ab0b920ce42a48cd88033018c14580af0c420c8c0128011198632940638ce911fa44cc3d98c81020e1e5c6678051047a1b8405d8c2506460a2c1d18621020e1b8411e91330f66333c222921301d2015429380bf196a06c407f848f057a0064101816281770c8c1388c9307d606bc06b83730175031e4378cec80e701cc6764063815e111431092130e42216434e8797064e07a40f78011194a33b46128c3b0c7a01cc47e826f1902333c31d827111aa324c8ee806b08ca0fac03140118022327403bc873199101ce652886f19d101462228be700a20f7a02ac4450e5e0732008c0af033a149c222819104de0154310810711fa484c0d481c1091e01cc15c807700221b84328812880e7111413781c103520154310810703de031c0bf8651231216bc1b883bd230e1304846804500e5070e61788731881031e222826f00aa18840748107242606a40f7865102c6031c15e81b082c7111403b81630dc204a69e3812883631d5c370823d01fe0db20d7c28b08ca0d620cec0af088a188490988590d3a064413781af032202bc31081070a5e06c42228859242609bc0e185270c42041c370844504de23f442c87970ca2072c135883f02221fac3f4819d06e2070424781c88397041c370844504de06a40e0848f025107262d791b50ec246e2094cd1500f604a20e1c69d035e1944293817f0dc206a40e0848f2312462c25f91868383327c4398cd483771b8412c8a60836307d431080e9088a484c42c869d064611a41458354835f149c25141a9993621cc65d419d9916326c6578c1b04e231da0c8c191194e21ac655419190e62214678418f8c360aa20c6c615037d05fe0bf8c5f04122e920bfc30d061e2eaa057c0af10b505160c182cc821f07b461140af82fe05140c8817f031e1ce40a280af03e631543878bb7016607ac61d81f101a630940b3843311aa236c3cb91dd121208cc635846119da218c36c8ce901b20634181810f20de19444e683f31082101c12e82f6831b2edc1198c6b01661c3c0c640af8e0a21940f981f101a606645de8c5b185610cc3cb80ae8333066405980b11821066e10a8c2683332e7c05b8ba2831f05140c78190832707ac619419199862194664418f83e2063c0c881f3031e2edc0a28c25156223548ee843719da218c3058ce9139a31aa0c8c1eb1875063e0a281f310ca21dc0f8818f03d631020c7c7050c32063c0c48bbd016230aa0c7c705086e0c945de8cf118562ac4105839d0162235446d8c87193210cc8ee89650f42152c3cb84f519aa337c2468040831331c45de830f037d05166798ceb198e07cc5dd81eb187e063c63781f103e62eec675818918b20c5466380b3028a1ce4069818d865643820c4c1f3177633cc6758cc7031a31bc0c4818f8c7a062c0f88c28831b33ac67982b110d60fcc677418983d630fa0bfc17f195633b443f8cf282ff05fc4328873195105fe652886919d504b61a0812c8297052c5ec417d884a11341304049886e01241ce4179868a02b20b4c7b503560f94391871b00d60bba0a5c3510f6a0fbc37588410a82174a080c32f047a05a2062c8e913aa196a04ac341121d012619e81f6800f0fac19782390092001c0e280c50f1d000604a8001193a21d4664400180020254661887119910006000833308c20254664886710da331c0968cc4812b02540808125824a22244388caa824b33b443a8ca48203025400082ed087627341fa409798aa21c462d4095812a00043248531020a04040a181ff021a025c01f410d80f205e44438cf0820302540008529020a002423486490666078c48e816901a6101c149847d046a01340a581250bb20404086417990da21d4653410d84b204320a1c2c707a632aa092c3d506662e8c5de8b9f1762211443680b71772173c043812517522e9c03e845706960a8c864402b831e00aa04ac095028605de61788751881050e04a800108c20e34620843b10da21c461e821318750256000809502860bb41fa8ced111205c4655414382f219240fe817900021924230811d02f202545de800918b602cc31b8649009a07dc8cf870102863354046c1cf0119050e026919f0e360dfc34e817d00010256000887510e205dc0bc864903fa05e4000864908c20474000833310da05e400486370c1e19240268bb918ae10ec04a80b303ee279c1bf919f0c5e1a7438081430c9616ac0bf890f07da165c1cf87c882ff01348cf871b06fe1a740bec5df009e00a20a1c981130647744b086d909ee0364271814282f300040bc853105da0fd4676888919561184198812c82f3000443a88710a6205de17683f5194a)))) (q (q (ReplayFast.packedGroup 6 0xa041a88019199a32441a58ce7108a02d402d810f176900866298ce300422774672402199c6001c001802118d211640d0801919220f641a58ce70fa618f404489d311c6249443086d905ba0eba00cc43b0019004605b8d010769001e0018ca313be0064003818712a1001e0038c910032277c6518cc10006314c008802119ce19741eb844b004a2ed418882f51846040401f402586960f5c6738845084a112c19a81e11846067c1da82f511aa0a8c4e7892d199a09fc08f80350d22335a003c01913be000c003800313be00646738ca3004a061c32e402599ce328c4348ce518a630e400c89df1982000c0fe8ce702560cd461183b511aa47745e186d902f60364113401998d200644d3402198fe003c2988bb48033277c6518cc1000600bc648802119ce211400c83050502109422683d7069600940be8c23127a467c1bf8907123e028a017cca3005e074c29881fe805f339c422844d02d2314c63f8281060a0094611803f0cda198436d87eb017a0372012c61b016e06e417a402198a61c5c0e982f1028231fc611806d1999006663f85e5035601a4611401180a6000e05780031982004400c80eb176a0084634846106620512010c0eb176a079c0758bb519c230e416685e5184608546298049027e324466b8ce70a961d0c062401980062f8a008c00319c202446514003815e0044001801903e200846618c25004a31aa015c8c71875009667683830e0207ac0f98c3b176e182c05888e311ae25840a48c810bbe333c4538527196900860f88003003207cc01088fd06a200946318cc9183a2ebc63c8cbd0c7623548ee860b03250096010835103e223f40f98003003200bc3cb83830e0207ac0128527008200ac1878c2b031e3102015c3830e0200bc3cb8003003207c40f9802111fa0d440f58025137e0104028803100aa488c6168c35005630c202ac30f0c7a04640c58c1b0ca201ea028c74306a223f40b98051244630b461a8c3102b6123c8984051861e1d0c31e818b183e306c2478337231901066098c6118ba3194015c0b1091e233c0a44025973e2e9c03e8bb10c36149c0da8bad11b62364247896512da13c42f38562804300ac0f981f1000600641c1870103d600846158bbd1882186c05881888043000c00c81f103e607ac010802510d630f2012c63d10d6309c0c58c6c804321ac5dc4019805e0e0c34e843b0c4221240f98461064a0a2c0128017064202fc11e802080070e0c38080031986315400c8c6b050207c4612842f01960c1c0f98bb68033000c6768cc3070600bc34e87370dfa19cc23081f102ce23548ee81eb1876006436c4003870600bc34e87370dfa1be421d8849000623f41a8804103e205cc0288c4d18c6332460e8c79197a0c24140874308b621140cf842f0c76056c89688d51e8211d4050405191fa0d440b981f301a606640288c4318b630446228c4f0e86056c867405183320d4447e83830e02149c028821518ba31945f58c6080a30d441c187011826307c9118b9f06120632020c171000700ac00181f1008221ac6388c2b042a316a020cc57033631b2001c003005733244358cc48007000c62b886b18b5000e0f58003187a21ac62040039092188421d8383005e1a7439b86730df61bf40f881f308c21c043208003005630ac5de861b0032475a001c4610ce60c0c001847d19fa18240a783e680570e0c017869d0e6e19cc37e81f103e6066431e845d08c21a744358bb90cb2006606c832b04d100460578011003231546528cc319da2114228804111fa32040288c2502ce346430d88d511b6235c460893d005631ac1408305037205f2015c9cf23ba186c47e8c8108a221143108055176e0c4416b83d503720f5c13f8283050a324c11c8063187600ac66c86391876119418882cb08a228dc08283010e7e03f408d886100ba1f3c3eb87db01da0d6c45b80bf0cfe0ad2031c23908ca2f0c36c817b01b208041748301080a044202ac8fd1902114442281e918762f0c36c817b01b201541818063044e324a031c8fd1902152c1eb834b19b20a8c0548cce80ab186c17a81b907ae09fc649832d0389014647e8c8118aa330c3108849034a4a5c1bf919f199e1e5c3d3870100ce03e402881ef176d014630a8451084a02cc18886410a4e182465a8547091e13d44b1896912da2284486856300a211c2020c073003300640208c49193a317c10a8c19050232ac0f28c2f05c607bc5d5404180ee01044398c5a8083010400c887318e208546154041832200640f2929703de0c4c38488730382070c6388bbd0c2a02cc0df40198032327462487090a5e2eac059831500aa306430d83b511aa236c4b888c112ca227408d84f509ee12342f185e71956064447e852718ea326c5f584c9098e12f464f876f0f66217c020859506e1015600c8c490a5e2eac18a8c9d01661c2450a8621109206940f28c2f195608a4320819111fa4a5c1bf852718ea467c64f87970f621e9c64d80670c2a123c39b80f909ea1bcc304896312d225842a3896d118624344d7855f0ac6046c152821102ba05641b384cb01b61dbc3a0885f07760b4a00cc07703220154031887318b6109438488730032066447e8c2b177a0ed43c880cb05c2236c106827f07fa0364460896505ea046c27a83d5018201fc23282390a4e0c0413c810926420d92031c0550322) (ReplayFast.packedGroup 6 0x140368ca707ba01a648c87170bca05a464e8c4918320614034406d90da32aa031c3c7000a192403181f880d330bc2a58c8880c718bc4a68134802f060400b8c8d188e0854649402380d2018c0118005053a192401e801a80d3018c1c2406180c20bb2031c06300cf148c000406385da0004030c09907e9008e027802300c6019c650806100e6308403684410f6a1c5c42b806918a101ce2f2806d91023372030c06100c6328443a8e4680cf018c033888719b5019e6508063800201862918023826a008c66c800101320dd465240238542000404c888900450176292800080a71f7c0ed404f98ba0014324801d009e014c63583e1007b00f40a5405390e231c2027c01d18be222443a888118d600fc637400b8302454a002c00b000a0482020d20d0555002e002800b18ba01040008c6318e2183c31a81e310ce31bc2ef886d009e31b432580531306235c06a404197820f82005c0050082317a002c00b03ce00140208c748017002c002805b990621b4643400b800a002c024cc8710e23202005c041000a31d4231800b086e0cfc23e8049087e05043d38831053d002e020800518ea01241a88bc10002078c56c8c7d174e311460a8c7b0c664ae42d6800a8093001401ccc8510ce321a011c87d19510016002802308c610d40f18c2b10da21c461382131849008e0208005183232ac16385e500f1001600281e7002314c409240058082008c0088441000a2ef45d5886d10e2118c5dc8213176d001600884410072012431a886d000a1c5c0d5870100b6017c624405b835a192411a40058bbe000430981ad0c92329c4aa8cc50c96260c46b800502d901262ef80010c2619246648cdf195618cc028864b1306235c1da800518b500e62ef80010c260fd409287b50356118c1f7870103060c0c024805d0c6a21c46618cd918aa016c01c405d8002184c6648cdf18b618cc0288039856e192c1c9898302a6235c44640118002092c3198037009a0bb400086130072211422d8867058e331c231843500a60fbc058818318b206dc181842f0502042c46b80110692260c1068093071e1eec56d4039999232ac679846300a6060c62d83030e1e0122011c03910da21c402e84410c5605842df88af129a3624380802300bf0c1c024405d8a460bb201cc05d088218ac0b085bf115e253438080230072040c024405d835a192465582ed009a10d411a405b8b5a01564388cce80a7118c14d40518b5a3352027cc650b5a319a020c0410171012614080a480832204236812510ea0f2c643803f8bca1c5c04c81ab18e2316c6158069199100ce31e884508b20a0421483b511aa47744e7892d17861b641a4834f069a05ec1e787cf10c21d1c3a282d5006500ee19e844504360fb423e8d0517d2103c3d791ed064204bc556913c806b2f54193828b0e5203d40a0813d0f5e17c404586ff0f0200ec362812305f500ce14084290196004436c870d041e0394071831e8063117c096402f8a4a000a014c5ed03bd0096223862f238e013a010c41506ae09a200cc7b70769005e6078181182d00563ef8c94801f325c3ef8cdc800f0d2c1bd4003800e14b400140078006001c00b800f002a339421b8ce710c62734671401585160cfc21b8849046e04c439480f501de05044f385f500c2005414b80c2801f001c00b801919ca003c0f389dd19c6078c1d3400f998200646728619108631a40038003002e0cfc21b8a2f1872068422c8021176a003c0708c7f085a339c31e860b11c6239c47288e911ae247c4e488c1124e27545588c2310c6338c0b58c910696231413f82870512009402f8529199a32cc3d087f70e021c2c16282c10156083408b811506ee0b3c040803302b2218404187dd0fb20ab2012cc911872116466b87710fbe075416c83b6804314c40014019800e000c00b833f086e08dc09b8c23028233343cb801908c6079c23e8bb507aa003c63f8647069600346484019846e14c40fb4017800e000c010801718fe10d41f689e6802f000c00380210666314c660801719ca00640f38bb5004a338c0f1891d080e08d2012c0b30e1e1e74219802480333394230853113ba0474671401798a610a4001800700420ccc660843b13ce0f5400b81e319ce308c422819f076a23540068c910696115c17f40178042001c001843b08c2084c61c81a10042001c001843b1092314c214836108c2330400c8bb5063207dc059862f233e0dfc38087230e36013c0178c9108aa0d2c0148ce7199a1f24422801704fe24dc4b488a70a5232ca00ccce3034210ec4f3842908c207b461183b511aa227c8ee89cf0032324428b834b19ce211431e86d90fa6100406c80c910c100860038021187200c463f800f006900c60108c3918a631a41408007198210a40188ce50e1e078c61180cb060e00d60f38bb48063001c0108c3908c6000c21d821318a631a414080211872001c0f38bb5060e00bc648834b08a63304059842919c6078c1ec8c2301a6186c0858ec708f63b32017c0070032000a012c1e3184500866298c690502001c660800303421164010802518fe0fbc0078bb5068a07b40bc8183184632442068ce7016e0ed421788450c7a235446d91dd139e24b44848bc30db208841d48ce510c21c3c16a80ca804b068422c8281004a33940428c2303da339c5da860b125608ca012c42908b2)) (q (ReplayFast.packedGroup 6 0x1c3248333009a27342038439123a07da006c0070022037c006887500420504394813d0f2e467c3138c2b00963352006c0070022037c006802102821ca409e8797233e189c60c804b193d00762d683f88023007443a801118e10076008800d18bd004600680110027312443a8c5a80230074008800d00260c1c140802510ea008494b8151233e0e440008cc90e020dc401480b30c66033c6a940258502004c1838429003a00440068021252e05448cf8bd10002327438092db16e602cc0684021801a050a00ec00d002b001c0324011821a00360038021001a004409b82370282037c3cb8c1300963192008c00d0042148c0098011233e1c0400a8351188631c46318c65016618d40e7852918c1004600680210a46004c00a83510002304c6218c7118ca319c31a8010802b0074006c021001a04dc11b81410e521e5c00a843f0f4e0efc0184015800e010c06f400d80420d0c291801306c2001c00681e3233e009438d8015014e0fcc375821904ea011412183f703750056000802a801b10ec0068343000e19240698001013e0fcc00b802d033e10ac0cc814911aa005462b886d18b500563fa830705023b1c872892f002a323a015c02d00e6183c0af88f507f100861f085230026001c01581e3006a037c010838d07f216cc2948174806b078c01f838d02be0102015c523002627140158463007e000401e804d0292092c0b788d70082260c02f80350a52015a01ac6330b66192a009c0350026014400f8007006e0d440008bbd17622ecc31a85ad03c60d845b88b9f00fa2f240da4051806a001c3248151178207fa009c013003f001c5d588751779004e2918035000e10ec0158237174a2e840008bbd17461164009884508520a0400f800d175100de0038074806b001c01b40318686226a00fc1a1003d00ae00393aa802316b4011400780ba001a007cccf10e23352003c0070a620e12003c53107ea003c008833108c2060c0158871190e00ac007801103ce0cc42308531006a00c44388c2b05da10ec2e7847d07aa00ec0038c408057003c00884610662060c2988c81006a14c4007801103ce0cc4015803186a20bb2015cc250056173c176402b999e30ec463803a801f14c41fa800f0a62012400880fb0876025401a801101f600ac4388c2b06a214c401d8cd503ce231c620402b802203ec1a8843b0a6200d4015845f07d2173c0f3833d184a003c6358ced00aa333c61d813900621e5c089402b802203ec1a880350a623094008803b199e079c015404b8b5a04e2021c58912aa010c4368c2b02723352021cc2702723342003c8c7000e3352020c14718b500fe0938cc8807b30a44338c2a806b07b40084033a4c230ea018d23b034221c451b8c8100663152016c04b1991001600780051859009e21d89e68043026c001400f86c2003a00fc34b0922152a00cc361001e006400d801f024a00d40a1401f841601340668461064e10f414588490059006e00c801f00b2055a00cc021004e000400f8361001e006c04381430bca05a40bb836f00d221d46648c5b19320064615401b8042009c000801f06c2003c02680b90bbe002c01880788017006c32485d512aa01cc3fa819500f600540058c9480630ccc056402980a2337a013c02100520d840078087003e192401340298042246402640278a7607f2010c2ed07ea007c1b0800f0c92049422083ef08c234bc5ec401f8042177c00f8361001e009c0438142804f177c17640238082024a010c01f06c2003c234802701e6079c0148335028611040d5872300420fc4011402983ce0492013c01f06c2003c01480270bca078c0a140278c92009a014c01f06c2003c2348183005217940a14029803e0d84007846903060192013c32b03fd008e2f2808f0052253200fc01f0bbe013200fc361001e0fd405c8079066602b40f3801f06c2003c1fa80150b121fd402689550c921754011919906660272011c361001e0fd403a802302ca078c03c831100e1008e1b0800f0c92008c0ff4015a49e0054678401f8036019c00f80010701007e1c0840b06c2003c32281a7004e18ac42484e711da18243ab87550aa203c4396801e804f0d84082800e804710d40214017984e21b4615400f804618cc02780050c9200fc21a805300ee116400b803d001e081c1ce8179060607dc1758031045a01bc013817b0f9e07444728973038e334c4338cd4806311640308867177a00c462d406188b22eec62c803181c2097c1408cf8801f19240298017007a01dc00781ed006216cc2a0817480630f8c2a591dd130201b4319864a801f0d0c324803d07de10d42c48183013e10343e6800f15b6219c028400f87de10d4324809f030610343e68077007a0f8c0c0806323ba260422c8633001e1844325400f8b1233cc669800f1961005e029864905da2f64018805305da0d4400b80558b5a0154028401780a60bb403b8061002d00ee64988711931005e2f2864917b2055422c803b002e089203bc649071a310401e88711875014e2c4804d07ea177c4aa807308b201dc0bc807b19a232540298cf080f721b466a8133193101de03983f5009a177c5e08435001a16244aa863300c6065c2c489550bba183c1fd81bd191901ce61e886d188101b630886131851018e2a5825f175100fe031806d110e220443a8cf1007e33ca036c0630046) (q (ReplayFast.packedGroup 4 0x2402d400f803200345e08009001600046438c7918fa21b422e860f19060d4463d85ad07f2089402781810666173c639400d8032002401c400b8012001c5d34009801604940068017002600440058007002a003c00f860d001205840f18385004200cc00e85ad004a192c158898107d247742a5803a801b005400b80130876004400781e3139a0094006801d8c1a002c0008033003a0e12006c0150022004c21d89cd004a005c0f183f3001e18348cf837f0d3a0d44005871f001a21c462083f90a3e04ea006cced1876182c48a800c802f0044009843b139a192400383a7002a002c00b800f003e009402f8701178e16fc3cb800100960e12012c00b0241007e0058096801f004400983510016003a00bc00b184a21c461540158016001c023401380160bb2008c00b07e90036070845b08520c1c14080b506920d2c64982df08be01ac477400b801a00440058015021a061c00940158016004400a8151233e0004380801f021a008494b801710ea332466a80b30119005e64e8c9f0166073c2948c9a802b0054005c011001a009c1f98011002e078c8cf871b06fe1a745e08001001a0ccc117800b0fea1eb4073808b047a1b74366401780222f04016860f006e000401080170292235c4c1864b0a52068a010c6330c6a337a008c143001a) (ReplayFast.packedGroup 2 0x800b000e00140018523001100163ad8004801714840014001800200ba004c00119c1001e0008bb480070004001400581d6000600c800110ea00246434001801231d4003801b0002002402440018032003c0068bc1001200441a8800b185a00040028c7b004231f40c381e30b5a31140118c148023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36724 : (runProg 6 (evenMask 217) (s36724,get4 s36724 0) p36724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [12] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h99 h103 h104 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3054,Z6542,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4051 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1483 29),Z4890,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z5702,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z148,(R u64 Z3280 64),(R Z6797 u99 99),Z148⟩,⟨(R u29 Z1044 29),Z4206,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4987 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z5976,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3505,Z7107,(R u103 Z344 103)⟩,⟨Z1200,Z4476,Z1200,Z1200⟩,⟨(R u104 Z1961 104),Z5108,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2734,Z6128,Z2734,Z2734⟩⟩,⟨⟨Z531,Z3758,Z7638,Z531⟩,⟨Z1343,Z4710,Z1343,Z1343⟩,⟨Z2185,Z5496,Z2185,Z2185⟩,⟨(R Z2888 u128 128),Z6374,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3072,(R Z6582 u99 99),(R u65 Z27 65)⟩,⟨(R u84 Z923 84),(R (R Z4086 u12 12) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1499 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z5745,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3339,Z6843,(R u65 Z221 65)⟩,⟨Z1114,Z4318,Z1114,Z1114⟩,⟨Z1756,(R (R Z5006 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6012,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z382,Z3566,Z7186,Z382⟩,⟨(R Z1227 u20 20),Z4538,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5186 u127 127),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2769,Z6178,Z2769,Z2769⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3813,Z7685,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1369,(R (R Z4734 u12 12) u76 76),Z1369,Z1369⟩,⟨(R Z2237 u99 99),(R Z5531 u127 127),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2965,(R Z6414 u99 99),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3104 u128 128),Z6654,(R u1 Z44 1)⟩,⟨(R u84 Z971 84),(R (R Z4111 u12 12) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1533 93),(R (R (R Z4936 u12 12) u76 76) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5800,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z281,Z3395,Z6888,Z281⟩,⟨Z1143,Z4364,Z1143,Z1143⟩,⟨Z1827,(R (R Z5024 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2602 113),Z6052,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z3619,(R Z7334 u99 99),Z406⟩,⟨(R u84 Z1244 84),Z4602,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u104 Z2075 104),Z5304,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2792,Z6218,Z2792,Z2792⟩⟩,⟨⟨(R u80 Z711 80),Z3857,(R Z7777 u99 99),(R u80 Z711 80)⟩,⟨Z1396,Z4757,Z1396,Z1396⟩,⟨(R Z2268 u12 12),Z5578,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2991,Z6456,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3237,Z6690,(R u1 Z91 1)⟩,⟨(R u84 Z1027 84),Z4152,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u93 Z1581 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R Z5867 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z3460,Z6977,Z308⟩,⟨Z1170,Z4410,Z1170,Z1170⟩,⟨(R Z1868 u99 99),(R (R Z5047 u12 12) u76 76),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u84 Z2663 84),Z6084,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z483 u12 12),Z3672,Z7524,(R Z483 u12 12)⟩,⟨Z1307,(R Z4670 u127 127),Z1307,Z1307⟩,⟨Z2159,Z5438,Z2159,Z2159⟩,⟨(R u64 Z2845 64),Z6272,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z805 80),Z4006,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R (R Z1439 u12 12) u20 20),Z4817,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2301 45),Z5648,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3021,Z6496,Z3021,Z3021⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3059 64),Z6550,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4062 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1487 93),Z4901,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R Z5706 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z164 u20 20),(R u64 Z3284 64),Z6811,(R Z164 u20 20)⟩,⟨(R u29 Z1057 29),Z4226,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4991 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),Z5984,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z353,Z3531,(R Z7119 u99 99),Z353⟩,⟨Z1205,Z4498,Z1205,Z1205⟩,⟨(R u104 Z1965 104),Z5122,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2750,Z6142,Z2750,Z2750⟩⟩,⟨⟨Z551,Z3765,Z7645,Z551⟩,⟨Z1349,(R Z4718 u127 127),Z1349,Z1349⟩,⟨Z2189,Z5503,Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z6384,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3086,(R Z6590 u99 99),(R u65 Z31 65)⟩,⟨Z927,(R (R Z4096 u12 12) u76 76),Z927,Z927⟩,⟨(R u29 Z1505 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),(R Z5749 u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z244,Z3355,(R Z6849 u99 99),Z244⟩,⟨Z1120,Z4328,Z1120,Z1120⟩,⟨Z1762,(R (R Z5010 u12 12) u76 76),Z1762,Z1762⟩,⟨Z2574,Z6020,Z2574,Z2574⟩⟩,⟨⟨(R u104 Z386 104),Z3581,Z7225,(R u104 Z386 104)⟩,⟨Z1231,Z4544,Z1231,Z1231⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5230,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2775,Z6186,Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3823,Z7725,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1376,(R (R Z4739 u12 12) u76 76),Z1376,Z1376⟩,⟨(R Z2241 u99 99),Z5538,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2975,Z6426,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 (R u93 Z3141 93) 109),Z6662,(R u65 Z64 65)⟩,⟨Z988,(R (R Z4116 u12 12) u76 76),Z988,Z988⟩,⟨Z1553,(R (R Z4955 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2435,(R Z5810 u127 127),Z2435,Z2435⟩⟩,⟨⟨Z291,Z3412,Z6905,Z291⟩,⟨Z1147,Z4374,Z1147,Z1147⟩,⟨Z1834,(R (R (R Z5028 u12 12) u76 76) u127 127),Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6056,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3635,(R Z7353 u99 99),(R u65 Z440 65)⟩,⟨Z1254,Z4610,Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z5310,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2810 u39 39),Z6238,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z722,Z3874,Z7825,Z722⟩,⟨Z1406,Z4764,Z1406,Z1406⟩,⟨Z2274,(R Z5583 u127 127),Z2274,Z2274⟩,⟨Z2996,Z6468,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 Z3268 64),Z6704,(R u1 Z101 1)⟩,⟨(R u84 Z1031 84),Z4162,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u93 Z1593 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),(R Z5872 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3465,Z7025,(R Z322 u39 39)⟩,⟨Z1180,(R Z4420 u127 127),Z1180,Z1180⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5051 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u84 Z2669 84),Z6092,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z502,Z3679,Z7575,Z502⟩,⟨Z1316,Z4682,Z1316,Z1316⟩,⟨Z2166,Z5445,Z2166,Z2166⟩,⟨Z2853,Z6284,Z2853,Z2853⟩⟩,⟨⟨(R u80 Z812 80),Z4012,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1446,(R Z4825 u127 127),Z1446,Z1446⟩,⟨(R u45 Z2310 45),Z5668,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3033,Z6510,Z3033,Z3033⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3063 64),Z6558,(R u65 Z19 65)⟩,⟨Z901,(R (R Z4071 u12 12) u76 76),Z901,Z901⟩,⟨(R u93 Z1491 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z5715,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3320,Z6822,(R u84 Z173 84)⟩,⟨(R u93 Z1082 93),Z4242,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1729,(R (R Z4997 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u49 Z2531 49),Z5992,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z365,Z3538,(R Z7139 u99 99),Z365⟩,⟨Z1215,Z4506,Z1215,Z1215⟩,⟨Z1975,Z5150,Z1975,Z1975⟩,⟨Z2755,Z6150,Z2755,Z2755⟩⟩,⟨⟨(R Z559 u76 76),Z3793,(R Z7654 u99 99),(R Z559 u76 76)⟩,⟨Z1356,Z4723,Z1356,Z1356⟩,⟨Z2199,(R Z5507 u127 127),Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z6394,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3093,Z6630,(R u1 Z36 1)⟩,⟨(R Z958 u20 20),(R (R Z4102 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1509 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z5754,Z2382,Z2382⟩⟩,⟨⟨Z262,Z3373,(R Z6853 u99 99),Z262⟩,⟨Z1128,Z4336,Z1128,Z1128⟩,⟨(R Z1788 u39 39),(R (R Z5015 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),Z6030,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3593,Z7253,(R u104 Z392 104)⟩,⟨Z1235,Z4556,Z1235,Z1235⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5267 u127 127),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2780,Z6194,Z2780,Z2780⟩⟩,⟨⟨(R Z692 u16 16),Z3829,(R Z7737 u99 99),(R Z692 u16 16)⟩,⟨Z1383,(R (R Z4744 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2245,Z5546,Z2245,Z2245⟩,⟨Z2983,Z6434,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3169 64),Z6674,(R u65 Z68 65)⟩,⟨(R u84 Z1019 84),Z4122,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u29 Z1557 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5844,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩⟩,⟨⟨Z296,Z3427,Z6920,Z296⟩,⟨Z1154,Z4388,Z1154,Z1154⟩,⟨(R u104 Z1857 104),(R (R Z5039 u12 12) u76 76),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2650 u20 20),Z6062,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z455,Z3642,(R Z7368 u99 99),Z455⟩,⟨(R u29 Z1266 29),(R Z4620 u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),Z5420,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,Z6248,Z2820,Z2820⟩⟩,⟨⟨(R Z747 u16 16),Z3881,Z7849,(R Z747 u16 16)⟩,⟨Z1410,Z4774,Z1410,Z1410⟩,⟨Z2289,Z5605,Z2289,Z2289⟩,⟨Z3005,Z6476,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3272 64),Z6738,(R u65 Z115 65)⟩,⟨(R u84 Z1035 84),Z4178,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1627 u16 16),(R (R (R Z4978 u12 12) u76 76) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2514 113),Z5954,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3491,(R Z7044 u99 99),(R u103 Z333 103)⟩,⟨Z1186,Z4452,Z1186,Z1186⟩,⟨(R Z1945 u40 40),(R (R (R Z5055 u12 12) u76 76) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2675,Z6104,Z2675,Z2675⟩⟩,⟨⟨(R Z507 u76 76),Z3716,(R Z7598 u99 99),(R Z507 u76 76)⟩,⟨Z1327,Z4694,Z1327,Z1327⟩,⟨Z2176,(R Z5463 u127 127),Z2176,Z2176⟩,⟨Z2867,Z6354,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z819 80),Z4036,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u84 Z1454 84),Z4834,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2315 109),Z5694,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3046 u127 127),Z6518,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3067,(R Z6574 u99 99),(R u65 Z23 65)⟩,⟨(R Z907 u20 20),(R (R Z4079 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1495 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z5739,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3328,Z6832,(R u84 Z186 84)⟩,⟨Z1096,(R Z4250 u127 127),Z1096,Z1096⟩,⟨Z1737,(R (R (R Z5001 u12 12) u76 76) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z6004,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3546,Z7165,(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1222 u20 20),Z4516,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5163,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2760,Z6160,Z2760,Z2760⟩⟩,⟨⟨(R Z563 u76 76),Z3799,Z7671,(R Z563 u76 76)⟩,⟨Z1360,(R Z4730 u127 127),Z1360,Z1360⟩,⟨Z2219,Z5527,Z2219,Z2219⟩,⟨Z2953,Z6406,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3100 u128 128),Z6638,(R u1 Z40 1)⟩,⟨(R u84 Z967 84),(R (R Z4106 u12 12) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1529 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z5786,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z268,Z3385,Z6865,Z268⟩,⟨Z1137,Z4356,Z1137,Z1137⟩,⟨Z1820,(R (R Z5019 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2588 49),Z6038,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3613,Z7317,(R u80 Z396 80)⟩,⟨(R u84 Z1239 84),Z4580,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u104 Z2070 104),Z5293,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2784,Z6208,Z2784,Z2784⟩⟩,⟨⟨Z696,Z3849,Z7750,Z696⟩,⟨Z1388,(R (R Z4748 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2254,Z5567,Z2254,Z2254⟩,⟨Z2987,Z6444,Z2987,Z2987⟩⟩⟩,⟨⟨⟨Z87,(R Z3207 u128 128),Z6681,Z87⟩,⟨(R u84 Z1023 84),Z4136,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u29 Z1567 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),(R Z5861 u127 127),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z300,Z3454,Z6961,Z300⟩,⟨Z1161,Z4403,Z1161,Z1161⟩,⟨(R u104 Z1861 104),(R (R Z5043 u12 12) u76 76),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2654 u20 20),Z6074,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z469,Z3649,Z7499,Z469⟩,⟨(R u93 Z1292 93),Z4660,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,Z5426,Z2150,Z2150⟩,⟨(R Z2835 u127 127),(R Z6258 u99 99),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z3974 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1417,Z4804,Z1417,Z1417⟩,⟨(R Z2294 u76 76),Z5640,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3012,Z6484,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3276 64),Z6757,(R u65 Z126 65)⟩,⟨(R u84 Z1039 84),(R Z4187 u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u80 Z1646 80),(R (R Z4982 u12 12) u76 76),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2518 113),Z5964,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3498,(R Z7086 u99 99),Z340⟩,⟨Z1196,Z4462,Z1196,Z1196⟩,⟨(R Z1950 u40 40),Z5092,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2708 113),Z6120,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3735,Z7625,(R Z511 u76 76)⟩,⟨Z1335,Z4702,Z1335,Z1335⟩,⟨Z2181,Z5468,Z2181,Z2181⟩,⟨(R u104 Z2878 104),Z6362,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4044,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1470 29),Z4859,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z5698,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3050 u127 127),Z6526,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3056,Z6544,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4052 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1484 93),Z4898,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z5703,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z154,(R u64 Z3281 64),Z6799,Z154⟩,⟨(R u29 Z1050 29),Z4210,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4988 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z5978,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3506,(R Z7109 u99 99),(R u103 Z345 103)⟩,⟨Z1201,Z4478,Z1201,Z1201⟩,⟨(R u104 Z1962 104),Z5109,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2747,Z6130,Z2747,Z2747⟩⟩,⟨⟨(R Z533 u12 12),Z3759,Z7639,(R Z533 u12 12)⟩,⟨Z1345,Z4712,Z1345,Z1345⟩,⟨Z2186,Z5499,Z2186,Z2186⟩,⟨Z2893,Z6378,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3080,(R Z6584 u99 99),(R u65 Z28 65)⟩,⟨(R u84 Z924 84),(R (R Z4087 u12 12) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1501 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),(R Z5746 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3351,Z6844,(R u65 Z226 65)⟩,⟨Z1116,Z4319,Z1116,Z1116⟩,⟨Z1759,(R (R Z5007 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z6014,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3572,Z7202,(R u104 Z383 104)⟩,⟨(R u84 Z1228 84),Z4540,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5213,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2771,Z6180,Z2771,Z2771⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3816,(R Z7688 u99 99),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1370,(R (R Z4736 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2238,Z5532,Z2238,Z2238⟩,⟨Z2970,(R Z6416 u99 99),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 (R u29 Z3115 29) 45),Z6656,(R u1 Z45 1)⟩,⟨(R u84 Z972 84),(R (R Z4112 u12 12) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1534 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5801 u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z282,Z3399,Z6894,Z282⟩,⟨Z1144,(R Z4366 u127 127),Z1144,Z1144⟩,⟨Z1828,(R (R Z5025 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6053,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3620,Z7340,(R u1 Z408 1)⟩,⟨(R u84 Z1245 84),Z4604,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u104 Z2076 104),(R Z5306 u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2796,Z6220,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z712 80),Z3861,(R Z7778 u99 99),(R u80 Z712 80)⟩,⟨Z1400,Z4758,Z1400,Z1400⟩,⟨Z2269,Z5579,Z2269,Z2269⟩,⟨Z2993,(R Z6458 u99 99),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z3265 64),Z6692,(R u1 Z92 1)⟩,⟨(R u84 Z1028 84),Z4154,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u93 Z1582 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),(R Z5868 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z314,Z3462,Z6979,Z314⟩,⟨Z1172,Z4414,Z1172,Z1172⟩,⟨Z1871,(R (R Z5048 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u84 Z2664 84),Z6086,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z485 u12 12),Z3674,(R Z7532 u99 99),(R Z485 u12 12)⟩,⟨Z1309,(R Z4672 u127 127),Z1309,Z1309⟩,⟨Z2161,Z5439,Z2161,Z2161⟩,⟨Z2847,Z6274,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z806 80),Z4008,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1440,Z4819,Z1440,Z1440⟩,⟨(R u45 Z2303 45),(R Z5652 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3023,(R Z6498 u99 99),Z3023,Z3023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3060,Z6552,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4064 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1488 93),(R Z4902 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z5707 u127 127),Z2329,Z2329⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3317,Z6812,(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1070 93),Z4227,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4992 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z5986,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z354,Z3533,(R Z7128 u99 99),Z354⟩,⟨Z1209,Z4500,Z1209,Z1209⟩,⟨(R u104 Z1966 104),Z5133,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2751,Z6144,Z2751,Z2751⟩⟩,⟨⟨Z555,Z3767,Z7646,Z555⟩,⟨Z1353,(R Z4719 u127 127),Z1353,Z1353⟩,⟨Z2191,Z5504,Z2191,Z2191⟩,⟨(R u113 Z2927 113),Z6386,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3087,(R Z6592 u99 99),(R u65 Z32 65)⟩,⟨Z934,(R (R Z4098 u12 12) u76 76),Z934,Z934⟩,⟨(R u29 Z1506 29),(R (R (R Z4920 u12 12) u76 76) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z5750,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z247,Z3357,(R Z6850 u99 99),Z247⟩,⟨Z1121,Z4332,Z1121,Z1121⟩,⟨Z1763,(R (R (R Z5011 u12 12) u76 76) u127 127),Z1763,Z1763⟩,⟨Z2575,Z6022,Z2575,Z2575⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3585,Z7227,(R u104 (R u80 Z388 80) 104)⟩,⟨(R u84 Z1232 84),Z4546,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5242,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2776,Z6188,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3824,(R Z7734 u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1380,(R (R Z4740 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2242,Z5540,Z2242,Z2242⟩,⟨Z2976,Z6428,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 (R u93 Z3150 93) 109),Z6664,(R u65 Z65 65)⟩,⟨(R u84 Z1016 84),(R (R (R Z4118 u12 12) u76 76) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u29 Z1554 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5814,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z293,Z3413,Z6906,Z293⟩,⟨Z1148,Z4378,Z1148,Z1148⟩,⟨Z1838,(R (R Z5036 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6058,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3637,(R Z7364 u99 99),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),Z4611,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2090 45),(R Z5311 u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u103 Z2816 103),Z6242,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z724,Z3875,Z7835,Z724⟩,⟨Z1407,Z4765,Z1407,Z1407⟩,⟨Z2276,Z5592,Z2276,Z2276⟩,⟨Z2997,Z6470,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 Z3269 64),Z6721,(R u1 Z102 1)⟩,⟨(R u84 Z1032 84),Z4170,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1604 u127 127),(R (R Z4975 u12 12) u76 76),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2511 113),Z5875,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3467,Z7028,(R Z323 u39 39)⟩,⟨Z1181,Z4422,Z1181,Z1181⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5052 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u84 Z2672 84),Z6094,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z503,Z3708,(R Z7579 u99 99),Z503⟩,⟨Z1321,Z4686,Z1321,Z1321⟩,⟨Z2171,Z5449,Z2171,Z2171⟩,⟨(R u64 Z2855 64),Z6288,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4016,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u84 Z1448 84),Z4827,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2312 45),Z5670,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3034,Z6512,Z3034,Z3034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3064 64),Z6560,(R u65 Z20 65)⟩,⟨(R Z904 u20 20),(R (R Z4074 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1492 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z5718,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3324,Z6823,(R u84 Z177 84)⟩,⟨(R u93 Z1083 93),Z4243,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1734,(R (R Z4998 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u49 Z2532 49),(R Z5994 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3540,(R Z7140 u99 99),(R Z374 u16 16)⟩,⟨Z1216,Z4508,Z1216,Z1216⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5156 u127 127),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2756,Z6154,Z2756,Z2756⟩⟩,⟨⟨(R Z560 u76 76),Z3794,(R Z7656 u99 99),(R Z560 u76 76)⟩,⟨Z1357,Z4724,Z1357,Z1357⟩,⟨Z2209,Z5516,Z2209,Z2209⟩,⟨(R u113 Z2939 113),Z6396,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3094,Z6632,(R u1 Z37 1)⟩,⟨(R Z959 u20 20),(R (R Z4103 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1510 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z5770,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z263,Z3375,(R Z6854 u99 99),Z263⟩,⟨Z1131,Z4350,Z1131,Z1131⟩,⟨Z1789,(R (R Z5016 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6034,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u80 Z393 80),Z3594,Z7285,(R u80 Z393 80)⟩,⟨Z1236,Z4568,Z1236,Z1236⟩,⟨(R u104 Z2067 104),Z5271,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2781,Z6196,Z2781,Z2781⟩⟩,⟨⟨(R Z693 u16 16),Z3830,(R Z7738 u99 99),(R Z693 u16 16)⟩,⟨Z1384,(R (R Z4745 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2247,Z5547,Z2247,Z2247⟩,⟨Z2984,Z6436,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3183,Z6676,(R u65 Z69 65)⟩,⟨(R u84 Z1020 84),Z4130,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u29 Z1564 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z5846 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z297,Z3430,Z6948,Z297⟩,⟨Z1155,Z4394,Z1155,Z1155⟩,⟨Z1858,(R (R Z5040 u12 12) u76 76),Z1858,Z1858⟩,⟨(R Z2651 u20 20),Z6064,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z459,Z3644,Z7381,Z459⟩,⟨(R u93 Z1281 93),Z4652,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5422,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2823 103),Z6250,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z748 u16 16),Z3882,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1411,Z4799,Z1411,Z1411⟩,⟨(R Z2290 u76 76),Z5618,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3006,Z6478,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3273 64),(R Z6739 u99 99),(R u65 Z116 65)⟩,⟨(R u84 Z1036 84),Z4182,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u80 Z1638 80),(R (R Z4979 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2515 113),Z5958,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3493,Z7056,Z334⟩,⟨Z1191,Z4454,Z1191,Z1191⟩,⟨(R Z1946 u40 40),(R (R (R Z5056 u12 12) u76 76) u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2681,Z6106,Z2681,Z2681⟩⟩,⟨⟨(R Z508 u76 76),Z3719,(R Z7599 u99 99),(R Z508 u76 76)⟩,⟨Z1328,Z4696,Z1328,Z1328⟩,⟨Z2177,Z5464,Z2177,Z2177⟩,⟨(R u104 Z2869 104),Z6356,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u80 Z823 80),Z4038,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u84 Z1457 84),(R Z4837 u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2316 109),Z5695,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3047 u127 127),Z6520,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3069 64),(R Z6576 u99 99),(R u65 Z24 65)⟩,⟨(R u84 Z920 84),(R (R Z4080 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1496 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),(R Z5742 u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3333,(R Z6839 u99 99),(R Z189 u76 76)⟩,⟨Z1107,(R Z4252 u127 127),Z1107,Z1107⟩,⟨Z1751,(R (R Z5002 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u113 Z2552 113),Z6006,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3547,Z7174,(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1223 u20 20),Z4518,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5173,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2762,Z6164,Z2762,Z2762⟩⟩,⟨⟨Z564,Z3800,Z7676,Z564⟩,⟨Z1362,(R Z4731 u127 127),Z1362,Z1362⟩,⟨Z2222,Z5528,Z2222,Z2222⟩,⟨Z2958,Z6408,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3101 u128 128),Z6640,(R u1 Z41 1)⟩,⟨(R u84 Z968 84),(R (R Z4107 u12 12) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1530 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),(R Z5787 u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z269,Z3388,Z6866,Z269⟩,⟨Z1139,Z4358,Z1139,Z1139⟩,⟨Z1821,(R (R (R Z5020 u12 12) u76 76) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6046,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3614,Z7318,(R u104 (R u80 Z397 80) 104)⟩,⟨(R u84 Z1240 84),Z4584,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u104 Z2072 104),Z5300,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2785,Z6210,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z708 80),Z3854,Z7751,(R u80 Z708 80)⟩,⟨Z1389,(R (R Z4749 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2259,Z5572,Z2259,Z2259⟩,⟨Z2988,Z6450,Z2988,Z2988⟩⟩⟩,⟨⟨⟨Z88,(R Z3208 u128 128),Z6682,Z88⟩,⟨(R u84 Z1024 84),Z4138,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u29 Z1568 29),(R (R (R Z4965 u12 12) u76 76) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2497 49),Z5863,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z302,Z3455,Z6965,Z302⟩,⟨Z1165,Z4404,Z1165,Z1165⟩,⟨(R u104 Z1862 104),(R (R Z5044 u12 12) u76 76),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2659,Z6078,Z2659,Z2659⟩⟩,⟨⟨Z478,Z3651,Z7501,Z478⟩,⟨(R u93 Z1293 93),Z4662,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,Z5427,Z2151,Z2151⟩,⟨Z2840,(R Z6260 u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z3975 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1420,Z4806,Z1420,Z1420⟩,⟨(R u45 Z2297 45),Z5643,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3016,Z6486,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3277 64),Z6766,(R u65 Z128 65)⟩,⟨(R u84 Z1040 84),Z4194,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u80 Z1649 80),(R (R Z4984 u12 12) u76 76),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2519 113),Z5966,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3500,Z7095,(R u103 Z341 103)⟩,⟨Z1197,(R Z4466 u127 127),Z1197,Z1197⟩,⟨(R u104 Z1951 104),Z5093,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2713 113),Z6122,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z3738,Z7630,Z512⟩,⟨Z1336,Z4704,Z1336,Z1336⟩,⟨Z2182,Z5476,Z2182,Z2182⟩,⟨Z2879,Z6364,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z827 80),(R Z4046 u127 127),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1473 29),Z4861,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z5699,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3051 u127 127),Z6528,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3057 64),Z6546,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4054 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1485 93),Z4899,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R Z5704 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u64 Z3282 64),Z6808,(R (R Z162 u12 12) u20 20)⟩,⟨(R u29 Z1051 29),Z4216,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4989 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z5980,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3527,Z7111,(R u103 Z346 103)⟩,⟨Z1203,Z4486,Z1203,Z1203⟩,⟨(R u104 Z1963 104),Z5110,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2748,(R Z6134 u99 99),Z2748,Z2748⟩⟩,⟨⟨(R Z536 u12 12),Z3761,Z7641,(R Z536 u12 12)⟩,⟨Z1347,Z4714,Z1347,Z1347⟩,⟨Z2187,Z5500,Z2187,Z2187⟩,⟨(R u49 Z2895 49),Z6380,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3081,(R Z6586 u99 99),(R u65 Z29 65)⟩,⟨(R u84 Z925 84),(R (R Z4094 u12 12) u76 76),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1502 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z5747,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3352,Z6845,(R u65 Z232 65)⟩,⟨Z1118,Z4322,Z1118,Z1118⟩,⟨Z1760,(R (R Z5008 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6016,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3574,Z7216,(R u80 Z384 80)⟩,⟨Z1229,Z4542,Z1229,Z1229⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5217,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2773,Z6182,Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3818,Z7690,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1374,(R (R Z4737 u12 12) u76 76),Z1374,Z1374⟩,⟨(R Z2239 u99 99),Z5533,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2972,Z6422,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 (R u29 Z3121 29) 45),Z6658,(R u65 Z62 65)⟩,⟨Z980,(R (R Z4114 u12 12) u76 76),Z980,Z980⟩,⟨(R u93 Z1535 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z5804,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z285,Z3401,Z6899,Z285⟩,⟨Z1145,(R Z4367 u127 127),Z1145,Z1145⟩,⟨Z1832,(R (R Z5026 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2605 113),Z6054,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z429,Z3632,Z7341,Z429⟩,⟨Z1247,Z4606,Z1247,Z1247⟩,⟨(R u104 Z2082 104),Z5307,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2802,Z6224,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z713 80),Z3866,(R Z7779 u99 99),(R u80 Z713 80)⟩,⟨Z1402,Z4759,Z1402,Z1402⟩,⟨Z2270,(R Z5580 u127 127),Z2270,Z2270⟩,⟨Z2994,(R Z6460 u99 99),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z3266 64),Z6694,(R u1 Z99 1)⟩,⟨(R u84 Z1029 84),Z4155,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u93 Z1590 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z5870 u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z317,Z3463,Z6980,Z317⟩,⟨Z1173,Z4416,Z1173,Z1173⟩,⟨(R Z1894 u39 39),(R (R Z5049 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u84 Z2667 84),Z6088,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z491,Z3675,Z7559,Z491⟩,⟨Z1310,Z4676,Z1310,Z1310⟩,⟨Z2164,Z5441,Z2164,Z2164⟩,⟨(R u64 Z2849 64),Z6278,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4009,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1443,Z4820,Z1443,Z1443⟩,⟨(R u45 Z2304 45),Z5659,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3028,(R Z6500 u99 99),Z3028,Z3028⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3061,Z6554,(R u1 Z11 1)⟩,⟨Z883,(R (R Z4066 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1489 93),(R Z4903 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z5713,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3318,Z6819,(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1076 93),Z4236,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,(R (R Z4993 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z5988,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z356,Z3534,Z7131,Z356⟩,⟨Z1210,Z4502,Z1210,Z1210⟩,⟨Z1967,Z5144,Z1967,Z1967⟩,⟨Z2753,Z6146,Z2753,Z2753⟩⟩,⟨⟨Z556,Z3773,Z7648,Z556⟩,⟨Z1354,(R Z4720 u127 127),Z1354,Z1354⟩,⟨Z2197,(R Z5505 u127 127),Z2197,Z2197⟩,⟨(R u113 Z2928 113),Z6390,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3088,(R Z6594 u99 99),(R u65 Z34 65)⟩,⟨Z936,(R (R Z4099 u12 12) u76 76),Z936,Z936⟩,⟨(R u29 Z1507 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),(R Z5751 u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z251,Z3359,(R Z6851 u99 99),Z251⟩,⟨Z1124,Z4333,Z1124,Z1124⟩,⟨(R Z1786 u39 39),(R (R Z5012 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2576 49),Z6024,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u104 Z389 104),Z3589,Z7234,(R u104 Z389 104)⟩,⟨(R u84 Z1233 84),(R Z4550 u127 127),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5244,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2777,Z6190,Z2777,Z2777⟩⟩,⟨⟨Z671,Z3825,(R Z7735 u99 99),Z671⟩,⟨Z1381,(R (R Z4741 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2243,(R Z5541 u127 127),Z2243,Z2243⟩,⟨Z2978,Z6430,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 (R u93 Z3151 93) 109),Z6666,(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z4119 u12 12) u76 76) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u29 Z1555 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R Z5816 u127 127),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩⟩,⟨⟨Z294,Z3417,Z6907,Z294⟩,⟨Z1151,Z4384,Z1151,Z1151⟩,⟨(R u104 Z1855 104),(R (R Z5037 u12 12) u76 76),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2626 u99 99),Z6059,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u65 Z447 65),Z3639,(R Z7365 u99 99),(R u65 Z447 65)⟩,⟨(R u29 Z1260 29),Z4615,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2110 109),(R Z5312 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,Z6244,Z2817,Z2817⟩⟩,⟨⟨(R Z745 u16 16),Z3879,Z7844,(R Z745 u16 16)⟩,⟨Z1408,Z4766,Z1408,Z1408⟩,⟨Z2280,Z5593,Z2280,Z2280⟩,⟨Z2998,Z6472,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 Z3270 64),Z6724,(R u1 Z103 1)⟩,⟨(R u84 Z1033 84),Z4174,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1606,(R (R Z4976 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z5939,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3488,Z7029,(R Z326 u39 39)⟩,⟨Z1182,Z4442,Z1182,Z1182⟩,⟨Z1924,(R (R (R Z5053 u12 12) u76 76) u127 127),Z1924,Z1924⟩,⟨(R u84 Z2673 84),Z6096,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z504,Z3710,(R Z7588 u99 99),Z504⟩,⟨Z1322,Z4688,Z1322,Z1322⟩,⟨Z2174,Z5460,Z2174,Z2174⟩,⟨(R u64 Z2858 64),Z6350,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 Z817 80),Z4030,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u84 Z1450 84),Z4828,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2313 109),(R Z5671 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3035,Z6514,Z3035,Z3035⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3065 64),Z6562,(R u65 Z21 65)⟩,⟨(R Z905 u20 20),(R (R Z4077 u12 12) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1493 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z5721,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3325,Z6829,(R u84 Z179 84)⟩,⟨Z1091,Z4246,Z1091,Z1091⟩,⟨Z1735,(R (R Z4999 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R Z5996 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3542,(R Z7141 u99 99),(R (R Z375 u16 16) u40 40)⟩,⟨Z1217,(R Z4510 u127 127),Z1217,Z1217⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5158,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2757,Z6156,Z2757,Z2757⟩⟩,⟨⟨(R Z561 u76 76),Z3795,(R Z7658 u99 99),(R Z561 u76 76)⟩,⟨Z1358,(R Z4726 u127 127),Z1358,Z1358⟩,⟨Z2210,Z5521,Z2210,Z2210⟩,⟨Z2942,Z6402,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3098,Z6634,(R u1 Z38 1)⟩,⟨(R Z960 u20 20),(R (R Z4104 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1527 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z5771,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z265,Z3382,Z6863,Z265⟩,⟨Z1133,Z4352,Z1133,Z1133⟩,⟨(R Z1791 u39 39),(R (R Z5017 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),Z6035,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3595,Z7307,(R u104 (R u80 Z394 80) 104)⟩,⟨Z1237,Z4572,Z1237,Z1237⟩,⟨(R u104 Z2068 104),Z5279,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2782,(R Z6198 u99 99),Z2782,Z2782⟩⟩,⟨⟨(R Z694 u16 16),Z3837,Z7748,(R Z694 u16 16)⟩,⟨Z1385,(R (R Z4746 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2248,Z5553,Z2248,Z2248⟩,⟨Z2985,Z6440,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3205 u128 128),Z6678,(R u65 Z70 65)⟩,⟨(R u84 Z1021 84),Z4132,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u29 Z1565 29),(R (R Z4962 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),Z5857,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z298,Z3451,Z6956,Z298⟩,⟨Z1158,Z4401,Z1158,Z1158⟩,⟨Z1859,(R (R (R Z5041 u12 12) u76 76) u127 127),Z1859,Z1859⟩,⟨(R Z2652 u20 20),(R Z6066 u99 99),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z465,Z3645,Z7390,Z465⟩,⟨(R u93 Z1286 93),Z4654,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,Z5424,Z2133,Z2133⟩,⟨(R u103 Z2829 103),Z6252,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z750,Z3885,Z750,Z750⟩,⟨Z1413,Z4801,Z1413,Z1413⟩,⟨(R Z2291 u76 76),Z5620,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3009,Z6480,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3274 64),Z6741,(R u65 Z117 65)⟩,⟨(R u84 Z1037 84),Z4183,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u80 Z1640 80),(R (R Z4980 u12 12) u76 76),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2516 113),Z5960,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3495,Z7057,(R u103 Z335 103)⟩,⟨Z1193,Z4456,Z1193,Z1193⟩,⟨(R Z1947 u40 40),Z5067,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2682 49),Z6114,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3729,(R Z7601 u99 99),(R Z509 u76 76)⟩,⟨Z1330,Z4698,Z1330,Z1330⟩,⟨Z2178,Z5466,Z2178,Z2178⟩,⟨(R u104 Z2872 104),Z6358,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4040,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R Z1462 u76 76),Z4839,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2317 109),Z5696,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3048 u127 127),Z6522,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3070 64),(R Z6578 u99 99),(R u65 Z25 65)⟩,⟨(R u84 Z921 84),(R (R Z4082 u12 12) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1497 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z5743,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3335,Z6841,(R u1 Z195 1)⟩,⟨Z1108,Z4314,Z1108,Z1108⟩,⟨Z1753,(R (R Z5003 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u113 Z2553 113),Z6008,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,Z3550,Z7175,Z380⟩,⟨(R Z1224 u20 20),Z4534,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5183,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2764,Z6170,Z2764,Z2764⟩⟩,⟨⟨Z618,Z3810,Z7678,Z618⟩,⟨Z1363,(R Z4732 u127 127),Z1363,Z1363⟩,⟨Z2225,Z5529,Z2225,Z2225⟩,⟨Z2959,Z6410,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3102,Z6644,(R u1 Z42 1)⟩,⟨(R u84 Z969 84),(R (R Z4108 u12 12) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1531 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z5797,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z270,Z3392,Z6867,Z270⟩,⟨Z1140,Z4360,Z1140,Z1140⟩,⟨Z1822,(R (R Z5022 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6048,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u104 Z398 104),Z3615,(R Z7323 u99 99),(R u104 Z398 104)⟩,⟨Z1241,(R Z4588 u127 127),Z1241,Z1241⟩,⟨(R u104 Z2073 104),(R Z5302 u127 127),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2786,Z6212,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z709 80),Z3855,Z7761,(R u80 Z709 80)⟩,⟨Z1392,(R (R (R Z4750 u12 12) u76 76) u127 127),Z1392,Z1392⟩,⟨(R Z2266 u12 12),Z5574,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2989,Z6452,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3209,Z6683,(R u1 Z89 1)⟩,⟨(R u84 Z1025 84),Z4142,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u29 Z1569 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2498 49),(R Z5865 u127 127),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z303,Z3456,Z6971,Z303⟩,⟨Z1167,Z4406,Z1167,Z1167⟩,⟨(R u104 Z1863 104),(R (R Z5045 u12 12) u76 76),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u84 Z2661 84),Z6080,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z479,Z3661,Z7509,Z479⟩,⟨(R u93 Z1299 93),Z4664,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,Z5434,Z2156,Z2156⟩,⟨Z2841,Z6268,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z758 80),Z3990,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4809,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2298 45),Z5644,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3017,Z6488,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R u64 Z3278 64),(R Z6770 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z1041 84),Z4198,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1654 u128 128),(R (R Z4985 u12 12) u76 76),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2521 113),Z5968,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3501,Z7096,(R u103 Z342 103)⟩,⟨Z1198,(R Z4468 u127 127),Z1198,Z1198⟩,⟨Z1956,Z5097,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6124,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z524,Z3741,Z7636,Z524⟩,⟨Z1337,(R Z4706 u127 127),Z1337,Z1337⟩,⟨Z2183,Z5477,Z2183,Z2183⟩,⟨(R u104 Z2882 104),(R Z6366 u99 99),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R Z4048 u127 127),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1474 29),Z4862,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z5700,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3052,(R Z6534 u99 99),Z3052,Z3052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3058 64),Z6548,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4055 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1486 93),(R Z4900 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z5705,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z163 u12 12),(R u64 Z3283 64),(R Z6809 u99 99),(R Z163 u12 12)⟩,⟨(R u29 Z1056 29),Z4218,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z4990 u12 12) u76 76) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z5982,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z347,Z3528,Z7116,Z347⟩,⟨Z1204,Z4492,Z1204,Z1204⟩,⟨(R u104 Z1964 104),Z5120,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2749,(R Z6136 u99 99),Z2749,Z2749⟩⟩,⟨⟨Z550,Z3763,(R Z7643 u99 99),Z550⟩,⟨Z1348,Z4716,Z1348,Z1348⟩,⟨Z2188,(R Z5502 u127 127),Z2188,Z2188⟩,⟨Z2916,Z6382,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3082,(R Z6588 u99 99),(R u65 Z30 65)⟩,⟨Z926,(R (R Z4095 u12 12) u76 76),Z926,Z926⟩,⟨(R u29 Z1503 29),(R (R Z4918 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),Z5748,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3353,Z6846,(R u65 Z239 65)⟩,⟨Z1119,Z4326,Z1119,Z1119⟩,⟨Z1761,(R (R Z5009 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6018,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z385,Z3575,Z7224,Z385⟩,⟨Z1230,Z4543,Z1230,Z1230⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5219,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2774,Z6184,Z2774,Z2774⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3821,(R Z7698 u99 99),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1375,(R (R Z4738 u12 12) u76 76),Z1375,Z1375⟩,⟨(R Z2240 u99 99),Z5535,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2973,Z6424,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 (R u29 Z3124 29) 45),Z6660,(R u65 Z63 65)⟩,⟨Z981,(R (R Z4115 u12 12) u76 76),Z981,Z981⟩,⟨(R u93 Z1536 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5806 u127 127),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z290,Z3405,Z6903,Z290⟩,⟨Z1146,(R Z4368 u127 127),Z1146,Z1146⟩,⟨Z1833,(R (R Z5027 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z6055,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3633,(R Z7344 u99 99),(R u65 Z434 65)⟩,⟨Z1251,Z4608,Z1251,Z1251⟩,⟨Z2083,Z5308,Z2083,Z2083⟩,⟨Z2805,Z6228,Z2805,Z2805⟩⟩,⟨⟨Z715,Z3868,(R Z7789 u99 99),Z715⟩,⟨Z1403,Z4761,Z1403,Z1403⟩,⟨Z2271,Z5582,Z2271,Z2271⟩,⟨Z2995,Z6466,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3267 64),Z6696,(R u1 Z100 1)⟩,⟨(R u84 Z1030 84),Z4156,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u93 Z1591 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R Z5871 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z321,Z3464,Z7017,Z321⟩,⟨Z1177,(R Z4418 u127 127),Z1177,Z1177⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5050 u12 12) u76 76) u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2668,Z6090,Z2668,Z2668⟩⟩,⟨⟨Z492,Z3677,(R Z7569 u99 99),Z492⟩,⟨Z1315,Z4680,Z1315,Z1315⟩,⟨Z2165,(R Z5442 u127 127),Z2165,Z2165⟩,⟨(R u64 Z2851 64),Z6280,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z811 80),Z4010,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u84 Z1444 84),Z4823,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2306 45),Z5660,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3029,Z6508,Z3029,Z3029⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3062,Z6556,(R u1 Z18 1)⟩,⟨Z900,(R (R Z4070 u12 12) u76 76),Z900,Z900⟩,⟨(R u93 Z1490 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z5714,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3319,(R Z6820 u99 99),(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1077 93),Z4239,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1723,(R (R Z4996 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z5990,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z359,Z3536,(R Z7138 u99 99),Z359⟩,⟨Z1211,Z4504,Z1211,Z1211⟩,⟨Z1969,(R Z5147 u127 127),Z1969,Z1969⟩,⟨Z2754,Z6148,Z2754,Z2754⟩⟩,⟨⟨Z557,Z3774,(R Z7653 u99 99),Z557⟩,⟨Z1355,Z4722,Z1355,Z1355⟩,⟨Z2198,Z5506,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z6392,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z35,Z3092,(R Z6596 u99 99),Z35⟩,⟨(R Z957 u20 20),(R (R Z4101 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1508 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),(R Z5752 u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z261,Z3372,(R Z6852 u99 99),Z261⟩,⟨Z1127,Z4334,Z1127,Z1127⟩,⟨(R Z1787 u39 39),(R (R Z5014 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2577 49),Z6029,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3591,Z7250,(R u80 Z390 80)⟩,⟨(R u84 Z1234 84),(R Z4552 u127 127),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5253,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2778,Z6192,Z2778,Z2778⟩⟩,⟨⟨Z688,Z3827,(R Z7736 u99 99),Z688⟩,⟨Z1382,(R (R Z4742 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2244,Z5545,Z2244,Z2244⟩,⟨Z2979,Z6432,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3158,Z6668,(R u65 Z67 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z4120 u12 12) u76 76) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u29 Z1556 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5843,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩⟩,⟨⟨Z295,Z3422,Z6913,Z295⟩,⟨Z1152,Z4386,Z1152,Z1152⟩,⟨(R u104 Z1856 104),(R (R Z5038 u12 12) u76 76),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2628,Z6060,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z452 65),Z3641,(R Z7366 u99 99),(R u65 Z452 65)⟩,⟨(R u29 Z1261 29),(R Z4618 u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2115 109),Z5418,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2819 103),Z6246,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z746 u16 16),Z3880,Z7846,(R Z746 u16 16)⟩,⟨Z1409,(R Z4767 u127 127),Z1409,Z1409⟩,⟨Z2282,Z5604,Z2282,Z2282⟩,⟨Z2999,Z6474,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3271 64),Z6726,(R u1 Z104 1)⟩,⟨(R u84 Z1034 84),Z4175,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u64 Z1624 64),(R (R Z4977 u12 12) u76 76),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2513 113),Z5953,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z332,Z3489,Z7042,Z332⟩,⟨Z1183,Z4450,Z1183,Z1183⟩,⟨Z1943,(R (R Z5054 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u84 Z2674 84),Z6102,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3715,Z7590,(R Z506 u76 76)⟩,⟨Z1323,(R Z4692 u127 127),Z1323,Z1323⟩,⟨Z2175,Z5461,Z2175,Z2175⟩,⟨(R Z2863 u40 40),Z6352,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u80 Z818 80),Z4032,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1452,Z4831,Z1452,Z1452⟩,⟨(R u109 Z2314 109),Z5675,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3045,Z6516,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3066,Z6564,(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R (R Z4078 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1494 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R Z5724 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3327,(R Z6830 u99 99),(R u84 Z183 84)⟩,⟨Z1095,Z4247,Z1095,Z1095⟩,⟨Z1736,(R (R Z5000 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6002,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3545,(R Z7143 u99 99),(R (R Z377 u16 16) u40 40)⟩,⟨Z1221,(R Z4512 u127 127),Z1221,Z1221⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5160,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2758,Z6158,Z2758,Z2758⟩⟩,⟨⟨(R Z562 u76 76),Z3797,Z7667,(R Z562 u76 76)⟩,⟨Z1359,(R Z4728 u127 127),Z1359,Z1359⟩,⟨Z2212,Z5526,Z2212,Z2212⟩,⟨Z2946,Z6404,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3099 u128 128),Z6636,(R u1 Z39 1)⟩,⟨Z962,(R (R Z4105 u12 12) u76 76),Z962,Z962⟩,⟨(R u93 Z1528 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z5783,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z267,Z3384,Z6864,Z267⟩,⟨Z1134,Z4354,Z1134,Z1134⟩,⟨Z1818,(R (R Z5018 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6036,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u104 Z395 104),Z3596,(R Z7311 u99 99),(R u104 Z395 104)⟩,⟨(R u84 Z1238 84),Z4576,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 Z2069 104),Z5280,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2783,(R Z6200 u99 99),Z2783,Z2783⟩⟩,⟨⟨(R Z695 u16 16),Z3847,Z7749,(R Z695 u16 16)⟩,⟨Z1386,(R (R Z4747 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2253,Z5554,Z2253,Z2253⟩,⟨Z2986,Z6442,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3206 u128 128),Z6680,(R u65 Z71 65)⟩,⟨(R u84 Z1022 84),Z4134,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u29 Z1566 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),(R Z5859 u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z299,Z3452,Z6959,Z299⟩,⟨Z1160,Z4402,Z1160,Z1160⟩,⟨Z1860,(R (R Z5042 u12 12) u76 76),Z1860,Z1860⟩,⟨(R Z2653 u20 20),(R Z6068 u99 99),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z466,Z3647,Z7498,Z466⟩,⟨(R u93 Z1287 93),Z4656,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,Z5425,Z2136,Z2136⟩,⟨(R u103 Z2832 103),Z6256,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z755 80),Z3922,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1414,Z4803,Z1414,Z1414⟩,⟨(R Z2293 u76 76),(R Z5637 u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3011,Z6482,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3275 64),Z6742,(R u65 Z125 65)⟩,⟨(R u84 Z1038 84),(R Z4186 u127 127),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u80 Z1644 80),(R (R Z4981 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2517 113),Z5962,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3496,(R Z7059 u99 99),(R u103 Z336 103)⟩,⟨Z1195,Z4458,Z1195,Z1195⟩,⟨(R Z1948 u40 40),Z5068,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2687 49),Z6118,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z510,Z3733,(R Z7603 u99 99),Z510⟩,⟨Z1332,Z4700,Z1332,Z1332⟩,⟨Z2180,Z5467,Z2180,Z2180⟩,⟨(R u104 Z2876 104),Z6360,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4042,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1469 29),(R Z4848 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R Z5697 u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3049,Z6524,Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3071 64),(R Z6580 u99 99),(R u65 Z26 65)⟩,⟨(R u84 Z922 84),(R (R Z4084 u12 12) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1498 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z5744,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3337,Z6842,(R u1 Z207 1)⟩,⟨Z1111,Z4316,Z1111,Z1111⟩,⟨Z1754,(R (R Z5005 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z6010,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3564,Z7185,(R u80 Z381 80)⟩,⟨(R Z1226 u20 20),Z4536,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5184,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2768,Z6172,Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3811,Z7680,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1368,(R (R Z4733 u12 12) u76 76),Z1368,Z1368⟩,⟨(R Z2236 u99 99),Z5530,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2962,Z6412,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3103 u128 128),Z6648,(R u1 Z43 1)⟩,⟨(R u84 Z970 84),(R (R Z4110 u12 12) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1532 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z5799,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z276,Z3393,Z6876,Z276⟩,⟨Z1142,Z4362,Z1142,Z1142⟩,⟨Z1826,(R (R Z5023 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u49 Z2591 49),Z6050,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z3617,Z7330,(R u104 (R u80 Z399 80) 104)⟩,⟨Z1242,Z4594,Z1242,Z1242⟩,⟨(R u104 Z2074 104),Z5303,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2787,Z6214,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z710 80),Z3856,(R Z7776 u99 99),(R u80 Z710 80)⟩,⟨Z1394,Z4754,Z1394,Z1394⟩,⟨(R Z2267 u12 12),Z5577,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2990,Z6454,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3216 64),Z6684,(R u1 Z90 1)⟩,⟨(R u84 Z1026 84),Z4146,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u93 Z1580 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z5866,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z305,Z3458,Z6975,Z305⟩,⟨Z1169,Z4408,Z1169,Z1169⟩,⟨Z1864,(R (R (R Z5046 u12 12) u76 76) u127 127),Z1864,Z1864⟩,⟨Z2662,Z6082,Z2662,Z2662⟩⟩,⟨⟨(R Z480 u12 12),Z3671,(R Z7522 u99 99),(R Z480 u12 12)⟩,⟨Z1304,Z4666,Z1304,Z1304⟩,⟨Z2157,Z5436,Z2157,Z2157⟩,⟨Z2844,Z6270,Z2844,Z2844⟩⟩,⟨⟨Z776,Z3992,Z776,Z776⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z4812 u127 127),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2299 45),(R Z5646 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,Z6494,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z141,(R u64 Z3279 64),Z6796,Z141⟩,⟨Z1042,Z4202,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4986 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z5974,Z2522,Z2522⟩⟩,⟨⟨Z343,Z3503,(R Z7098 u99 99),Z343⟩,⟨Z1199,Z4472,Z1199,Z1199⟩,⟨Z1957,Z5099,Z1957,Z1957⟩,⟨Z2731,Z6126,Z2731,Z2731⟩⟩,⟨⟨Z525,Z3756,Z7637,Z525⟩,⟨Z1341,(R Z4708 u127 127),Z1341,Z1341⟩,⟨Z2184,Z5489,Z2184,Z2184⟩,⟨(R u104 Z2885 104),(R Z6368 u99 99),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4050 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1477 29),(R Z4888 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z5701 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3053 64),(R Z6536 u99 99),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36724 ok36724)
